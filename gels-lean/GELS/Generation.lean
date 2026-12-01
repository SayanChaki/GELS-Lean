import Mathlib

/-!
# Claim 1, Corollary 2: G-ELS generation is G-equivariant

Images form a real vector space `M` on which `H` (for the paper, the whole group `G`)
acts linearly. Each deterministic DDIM step built from an equivariant denoiser `f`,
`x ↦ α f(x) + β (x − γ f(x))`, is equivariant. So is any composition of such steps,
in particular the whole sampler `x_T ↦ x_0`.

Consequence (not formalised: it needs the Gaussian law): since `x_T ∼ 𝒩(0, I)` is
`G`-invariant in law and the sampler `Φ` satisfies `Φ(g · x) = g · Φ(x)`, the law of the
samples is `G`-invariant.
-/

namespace GELS

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable (H : Type*) [Group H] [DistribMulAction H M] [SMulCommClass H ℝ M]

/-- `H`-equivariance of a map on images. -/
def Equivariant (f : M → M) : Prop := ∀ (h : H) (x : M), f (h • x) = h • f x

variable {H}

/-- One deterministic DDIM step with an `x₀`-predictor `f`. -/
def ddimStep (α β γ : ℝ) (f : M → M) (x : M) : M := α • f x + β • (x - γ • f x)

theorem ddimStep_equivariant {f : M → M} (hf : Equivariant H f) (α β γ : ℝ) :
    Equivariant H (ddimStep α β γ f) := by
  intro h x
  have hc : ∀ (r : ℝ) (y : M), h • r • y = r • h • y := fun r y => smul_comm h r y
  simp only [ddimStep, hf h x, smul_add, smul_sub, hc]

theorem comp_equivariant {f g : M → M} (hf : Equivariant H f) (hg : Equivariant H g) :
    Equivariant H (f ∘ g) := by
  intro h x
  simp only [Function.comp_apply, hg h x, hf h (g x)]

/-- **Corollary 2.** A sampler that composes equivariant steps is equivariant. -/
theorem sampler_equivariant (fs : List (M → M)) (hfs : ∀ f ∈ fs, Equivariant H f) :
    Equivariant H (fs.foldr (· ∘ ·) id) := by
  induction fs with
  | nil => intro h x; rfl
  | cons f fs ih =>
    simp only [List.foldr_cons]
    exact comp_equivariant (hfs f (by simp))
      (ih (fun g hg => hfs g (by simp [hg])))

/-- The DDIM sampler with equivariant denoisers `fₖ` (e.g. G-ELS at every step, with any
patch-size schedule) is equivariant. -/
theorem ddim_sampler_equivariant (steps : List (ℝ × ℝ × ℝ × (M → M)))
    (hfs : ∀ s ∈ steps, Equivariant H s.2.2.2) :
    Equivariant H ((steps.map fun s => ddimStep s.1 s.2.1 s.2.2.1 s.2.2.2).foldr (· ∘ ·) id) := by
  apply sampler_equivariant
  intro f hf
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
  exact ddimStep_equivariant (hfs s hs) _ _ _

end GELS
