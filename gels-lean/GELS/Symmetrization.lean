import Mathlib

/-!
# Claim 1, Steps 2–4: symmetrisation

Abstract setting. `X` is the space of (noisy) patches, labels are real, and a finite group
`H` acts on `X`. The data distribution is represented by an expectation functional
`E : (X × ℝ → ℝ) → ℝ` (for the paper: `E g = 𝔼[g(Π, Y)]` with `(Π, Y) ∼ μ`).

* `symE H E` is the expectation under the symmetrised law `μ̄ = |H|⁻¹ ∑ₕ (h × id)₊ μ`.
* `risk E F = E[(F Π − Y)²]`.

Results:
* `risk_symE_of_invariant` (Step 2): an `H`-invariant `F` has the same risk under `μ` and
  under `μ̄`.
* `minimizer_transfer` (Step 3): an `H`-invariant minimiser of the `μ̄`-risk over **all**
  functions minimises the `μ`-risk over `H`-invariant functions. This is the logical core
  of Theorem 1.
* `risk_symE_comp` and `minimizer_invariant_of_unique` (Step 4): `μ̄` is `H`-invariant, so a
  unique minimiser is automatically `H`-invariant.
* `reynolds_le` and `exists_invariant_minimizer` (Step 3, without uniqueness): for a
  linear, monotone expectation, group-averaging a function never increases the
  `μ̄`-risk, so an invariant minimiser exists whenever any minimiser does.

**Trust boundary.** `E` is abstract. For the paper, `E` is a Lebesgue integral, which is
linear and monotone on integrable functions. Integrability side conditions are not
tracked here.
-/

namespace GELS

open Finset

variable {X : Type*} (H : Type*) [Group H] [Fintype H] [MulAction H X]

/-- Expectation under the symmetrised law `μ̄`. -/
noncomputable def symE (E : (X × ℝ → ℝ) → ℝ) (g : X × ℝ → ℝ) : ℝ :=
  (∑ h : H, E (fun z => g (h • z.1, z.2))) / (Fintype.card H : ℝ)

/-- Square-loss risk of a patch function. -/
def risk (E : (X × ℝ → ℝ) → ℝ) (F : X → ℝ) : ℝ := E (fun z => (F z.1 - z.2) ^ 2)

/-- `H`-invariance of a patch function. -/
def Invariant (F : X → ℝ) : Prop := ∀ (h : H) (x : X), F (h • x) = F x

variable {H}

lemma card_ne_zero' : (Fintype.card H : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- **Step 2.** An invariant function has the same risk under `μ` and `μ̄`. -/
theorem risk_symE_of_invariant (E : (X × ℝ → ℝ) → ℝ) {F : X → ℝ} (hF : Invariant H F) :
    risk (symE H E) F = risk E F := by
  have hF' : ∀ (h : H) (x : X), F (h • x) = F x := hF
  simp only [risk, symE, hF', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (card_ne_zero' (H := H))

/-- **Step 3 (core of Theorem 1).** If `Fstar` is `H`-invariant and minimises the
`μ̄`-risk over all functions, it minimises the `μ`-risk over `H`-invariant functions. -/
theorem minimizer_transfer (E : (X × ℝ → ℝ) → ℝ) {Fstar : X → ℝ} (hinv : Invariant H Fstar)
    (hmin : ∀ F : X → ℝ, risk (symE H E) Fstar ≤ risk (symE H E) F) :
    ∀ F : X → ℝ, Invariant H F → risk E Fstar ≤ risk E F := by
  intro F hF
  rw [← risk_symE_of_invariant E hinv, ← risk_symE_of_invariant E hF]
  exact hmin F

/-- The symmetrised law is `H`-invariant: precomposing with `h₀` does not change the risk. -/
theorem risk_symE_comp (E : (X × ℝ → ℝ) → ℝ) (F : X → ℝ) (h₀ : H) :
    risk (symE H E) (fun x => F (h₀ • x)) = risk (symE H E) F := by
  unfold risk symE
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulLeft, smul_smul]

/-- **Step 4.** A unique minimiser of the `μ̄`-risk is `H`-invariant. -/
theorem minimizer_invariant_of_unique (E : (X × ℝ → ℝ) → ℝ) {Fstar : X → ℝ}
    (hmin : ∀ F : X → ℝ, risk (symE H E) Fstar ≤ risk (symE H E) F)
    (huniq : ∀ F : X → ℝ, (∀ G : X → ℝ, risk (symE H E) F ≤ risk (symE H E) G) → F = Fstar) :
    Invariant H Fstar := by
  intro h x
  have hG : (fun y => Fstar (h • y)) = Fstar := by
    apply huniq
    intro G
    rw [risk_symE_comp]
    exact hmin G
  exact congrFun hG x

/-- Group average (Reynolds operator) of a patch function. -/
noncomputable def reynolds (F : X → ℝ) : X → ℝ :=
  fun x => (∑ h : H, F (h • x)) / (Fintype.card H : ℝ)

/-- The group average is invariant. -/
theorem reynolds_invariant (F : X → ℝ) : Invariant H (reynolds (H := H) F) := by
  intro h₀ x
  simp only [reynolds]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h₀) _ _ (fun h => ?_)
  simp only [Equiv.coe_mulRight, smul_smul]

/-- Jensen for the square: `(avg aₕ − y)² ≤ avg (aₕ − y)²`. -/
lemma sq_avg_le (a : H → ℝ) (y : ℝ) :
    ((∑ h : H, a h) / (Fintype.card H : ℝ) - y) ^ 2 ≤
      (∑ h : H, (a h - y) ^ 2) / (Fintype.card H : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ h : H, a h) / (Fintype.card H : ℝ) - y =
      (∑ h : H, (a h - y)) / (Fintype.card H : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      eq_div_iff hc.ne', sub_mul, div_mul_cancel₀ _ hc.ne']
    ring
  rw [hsum, div_pow, div_le_div_iff₀ (pow_pos hc 2) hc]
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset H)) (f := fun h => a h - y)
  simp only [Finset.card_univ] at cs
  nlinarith [mul_le_mul_of_nonneg_right cs hc.le]

/-- **Reynolds step.** For a linear, monotone expectation, group-averaging a function never
increases its `μ̄`-risk. -/
theorem reynolds_le (E : (X × ℝ → ℝ) →ₗ[ℝ] ℝ) (hE : Monotone E) (F : X → ℝ) :
    risk (symE H E) (reynolds (H := H) F) ≤ risk (symE H E) F := by
  -- pointwise Jensen
  have key : (fun z : X × ℝ => ((∑ h : H, F (h • z.1)) / (Fintype.card H : ℝ) - z.2) ^ 2) ≤
      (Fintype.card H : ℝ)⁻¹ • ∑ h : H, (fun z : X × ℝ => (F (h • z.1) - z.2) ^ 2) := by
    intro z
    rw [Pi.smul_apply, Fintype.sum_apply, smul_eq_mul, inv_mul_eq_div]
    exact sq_avg_le (fun h => F (h • z.1)) z.2
  calc risk (symE H E) (reynolds (H := H) F)
      = E (fun z : X × ℝ => ((∑ h : H, F (h • z.1)) / (Fintype.card H : ℝ) - z.2) ^ 2) := by
        rw [risk_symE_of_invariant _ (reynolds_invariant F)]
        simp only [risk, reynolds]
    _ ≤ E ((Fintype.card H : ℝ)⁻¹ • ∑ h : H, (fun z : X × ℝ => (F (h • z.1) - z.2) ^ 2)) :=
        hE key
    _ = (Fintype.card H : ℝ)⁻¹ * ∑ h : H, E (fun z : X × ℝ => (F (h • z.1) - z.2) ^ 2) := by
        rw [map_smul, map_sum, smul_eq_mul]
    _ = risk (symE H E) F := by
        simp only [risk, symE, inv_mul_eq_div]

/-- **Existence of an invariant minimiser.** If some function minimises the `μ̄`-risk, its
group average is an `H`-invariant minimiser, which then (by `minimizer_transfer`) is optimal
among invariant functions for the original law. -/
theorem exists_invariant_minimizer (E : (X × ℝ → ℝ) →ₗ[ℝ] ℝ) (hE : Monotone E) {F₀ : X → ℝ}
    (hmin : ∀ F : X → ℝ, risk (symE H E) F₀ ≤ risk (symE H E) F) :
    ∃ Fstar : X → ℝ, Invariant H Fstar ∧ (∀ F, risk (symE H E) Fstar ≤ risk (symE H E) F) ∧
      ∀ F : X → ℝ, Invariant H F → risk E Fstar ≤ risk E F := by
  refine ⟨reynolds (H := H) F₀, reynolds_invariant F₀, fun F => ?_, ?_⟩
  · exact (reynolds_le E hE F₀).trans (hmin F)
  · exact minimizer_transfer (⇑E) (reynolds_invariant F₀)
      (fun F => (reynolds_le E hE F₀).trans (hmin F))

end GELS
