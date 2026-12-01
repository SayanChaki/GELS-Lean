import Mathlib
import GELS.Characterization

/-!
# Claim 1, Corollary 1: G-ELS on `D` equals ELS on the augmented data `H · D`

The `G`-ELS posterior runs over the augmented patch multiset
`{(h · patch(xᵢ, q), xᵢ(q)) : i, q, h}`. The ELS posterior on the augmented dataset
`{h · xᵢ}` runs over `{(patch(h · xᵢ, q'), (h · xᵢ)(q')) : i, h, q'}`. The bijection
`q' = h • q` identifies the two, so any sum over the banks agrees (`bank_sum_eq`).
Hence the posterior means agree (`gels_eq_els_augmented`).
-/

namespace GELS

variable {Ω : Type*} [AddCommGroup Ω] [Fintype Ω]
variable {H : Type*} [Group H] [Fintype H] [DistribMulAction H Ω]
variable {ι : Type*} [Fintype ι]

/-- Any functional summed over the two patch banks gives the same value. -/
theorem bank_sum_eq (D : ι → Ω → ℝ) (Φ : (Ω → ℝ) → ℝ → ℝ) :
    ∑ i, ∑ q : Ω, ∑ h : H, Φ (hact h (patch (D i) q)) (D i q) =
      ∑ i, ∑ h : H, ∑ q : Ω, Φ (patch (hact h (D i)) q) (hact h (D i) q) := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  refine Fintype.sum_equiv (MulAction.toPerm h) _ _ (fun q => ?_)
  simp only [MulAction.toPerm_apply]
  congr 1
  · funext u
    simp only [hact, patch, smul_add, inv_smul_smul]
  · simp only [hact, inv_smul_smul]

/-- **Corollary 1.** For any patch weighting `w` (for the paper,
`w P = exp(-‖π − √ᾱ P‖² / 2σ²)` at a fixed noisy query `π`), the `G`-ELS posterior mean on
`D` equals the ELS posterior mean on the augmented dataset indexed by `ι × H`. -/
theorem gels_eq_els_augmented (D : ι → Ω → ℝ) (w : (Ω → ℝ) → ℝ) :
    (∑ i, ∑ q : Ω, ∑ h : H, w (hact h (patch (D i) q)) * D i q) /
        (∑ i, ∑ q : Ω, ∑ h : H, w (hact h (patch (D i) q))) =
      (∑ j : ι × H, ∑ q : Ω, w (patch (hact j.2 (D j.1)) q) * hact j.2 (D j.1) q) /
        (∑ j : ι × H, ∑ q : Ω, w (patch (hact j.2 (D j.1)) q)) := by
  have hnum : ∑ i, ∑ q : Ω, ∑ h : H, w (hact h (patch (D i) q)) * D i q =
      ∑ i, ∑ h : H, ∑ q : Ω, w (patch (hact h (D i)) q) * hact h (D i) q :=
    bank_sum_eq (H := H) D (fun P y => w P * y)
  have hden : ∑ i, ∑ q : Ω, ∑ h : H, w (hact h (patch (D i) q)) =
      ∑ i, ∑ h : H, ∑ q : Ω, w (patch (hact h (D i)) q) :=
    bank_sum_eq (H := H) D (fun P _ => w P)
  rw [hnum, hden, Fintype.sum_prod_type, Fintype.sum_prod_type]

end GELS
