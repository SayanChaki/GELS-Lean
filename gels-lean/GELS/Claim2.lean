import Mathlib

/-!
# Claim 2: the exact part (equivariance = augmentation, for the whole training run)

**What is proved here.**
1. `sampleLoss_smul`: for an `H`-invariant model, a training sample and any of its
   transforms have *identical* loss functions of the parameters.
2. `run_aug`: hence **any** iterative training rule driven by per-sample loss functions
   (SGD, Adam, momentum, … with any minibatching) produces *identical* parameter
   trajectories whether or not the minibatches are augmented. This holds pathwise, for
   every choice of transforms. Training an invariant model on `D` is the same as training
   it on `H · D`.
3. `empirical_risk_aug`: the full-batch empirical risk on `H · D` is `|H|` times the one
   on `D`, as a function of the parameters.
4. `gram_aug_eq_kronecker`: for an `H`-invariant kernel (e.g. the NTK of an invariant
   model), the Gram matrix on the augmented data is the Kronecker product of the Gram
   matrix on `D` with the all-ones `|H| × |H|` matrix. The augmented data adds **no new
   directions** for an invariant model: it memorises `n` orbits, not `n|H|` points.
   This is the structural fact behind the pilot finding that equivariance delays
   memorisation much less than augmentation of a plain model.

**What is NOT proved (and cannot be, yet).** The scaling `τ_mem ∝ n · |H| · κ` and the
"augmentation delays by ~|H|, equivariance by much less" law are empirical hypotheses
supported by the CPU pilot, not theorems. Item 4 is the starting point for a spectral
argument; the eigenvalue consequences (Gram spectrum scaled by `|H|`, no new eigenvectors)
are standard linear algebra but are not formalised here.
-/

namespace GELS

open Finset

variable {Θ X : Type*} {H : Type*} [Group H] [MulAction H X]

/-- An `H`-invariant parametric model. -/
def InvariantModel (H : Type*) [Group H] [MulAction H X] (F : Θ → X → ℝ) : Prop :=
  ∀ (θ : Θ) (h : H) (x : X), F θ (h • x) = F θ x

/-- The loss of one training sample, as a function of the parameters. -/
def sampleLoss (F : Θ → X → ℝ) (z : X × ℝ) : Θ → ℝ := fun θ => (F θ z.1 - z.2) ^ 2

theorem sampleLoss_smul {F : Θ → X → ℝ} (hF : InvariantModel H F) (h : H) (z : X × ℝ) :
    sampleLoss F (h • z.1, z.2) = sampleLoss F z := by
  funext θ
  simp only [sampleLoss, hF θ h z.1]

/-- `B'` is an augmented copy of the minibatch `B`: same length, each sample transformed by
some group element (chosen freely, e.g. at random). -/
def AugOf (H : Type*) [Group H] [MulAction H X] (B' B : List (X × ℝ)) : Prop :=
  List.Forall₂ (fun z' z => ∃ h : H, z' = (h • z.1, z.2)) B' B

theorem map_sampleLoss_of_aug {F : Θ → X → ℝ} (hF : InvariantModel H F)
    {B' B : List (X × ℝ)} (hB : AugOf H B' B) :
    B'.map (sampleLoss F) = B.map (sampleLoss F) := by
  induction hB with
  | nil => rfl
  | @cons a b l₁ l₂ hzz _ ih =>
    obtain ⟨h, rfl⟩ := hzz
    rw [List.map_cons, List.map_cons, sampleLoss_smul hF h b, ih]

/-- A generic training run: at step `k` the update sees the current parameters and the list
of per-sample loss functions of minibatch `B k` (it may differentiate them, rescale them,
keep state in `Θ`, ...). -/
def run (upd : Θ → List (Θ → ℝ) → Θ) (F : Θ → X → ℝ) (θ₀ : Θ) (B : ℕ → List (X × ℝ)) :
    ℕ → Θ
  | 0 => θ₀
  | k + 1 => upd (run upd F θ₀ B k) ((B k).map (sampleLoss F))

/-- **Exact lemma for Claim 2.** For an invariant model, training on augmented minibatches
gives exactly the same parameter trajectory as training on the plain ones. -/
theorem run_aug (upd : Θ → List (Θ → ℝ) → Θ) {F : Θ → X → ℝ} (hF : InvariantModel H F)
    (θ₀ : Θ) (B B' : ℕ → List (X × ℝ)) (hB : ∀ k, AugOf H (B' k) (B k)) :
    ∀ k, run upd F θ₀ B' k = run upd F θ₀ B k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [run, ih, map_sampleLoss_of_aug hF (hB k)]

/-- Full-batch version: the empirical risk on `H · D` is `|H|` times the one on `D`. -/
theorem empirical_risk_aug [Fintype H] {ι : Type*} [Fintype ι] {F : Θ → X → ℝ}
    (hF : InvariantModel H F) (D : ι → X × ℝ) (θ : Θ) :
    ∑ i, ∑ h : H, sampleLoss F (h • (D i).1, (D i).2) θ =
      (Fintype.card H : ℝ) * ∑ i, sampleLoss F (D i) θ := by
  simp only [sampleLoss_smul hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mul_sum]

/-- **Gram structure.** For a kernel invariant in each argument, the Gram matrix on the
augmented points `(i, h) ↦ h • xᵢ` is `Gram(D) ⊗ 𝟙𝟙ᵀ`. -/
theorem gram_aug_eq_kronecker {ι : Type*} (K : X → X → ℝ)
    (hK₁ : ∀ (h : H) a b, K (h • a) b = K a b) (hK₂ : ∀ (h : H) a b, K a (h • b) = K a b)
    (x : ι → X) :
    (Matrix.of fun (p q : ι × H) => K (p.2 • x p.1) (q.2 • x q.1)) =
      Matrix.kronecker (Matrix.of fun i j : ι => K (x i) (x j)) (Matrix.of fun _ _ : H => (1 : ℝ)) := by
  ext ⟨i, h⟩ ⟨j, h'⟩
  simp only [Matrix.of_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, mul_one, hK₁, hK₂]

end GELS
