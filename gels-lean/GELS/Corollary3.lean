import Mathlib

/-!
# Claim 1, Corollary 3: when symmetry is free, and when it costs

(a) If the plain bank is already `H`-closed, every sum over the augmented bank is `|H|`
    times the sum over the plain bank. The posterior means then agree
    (`posterior_eq_of_closed`).
(b) Nested classes with a unique optimum over the larger class: a different optimum
    over the smaller class has strictly larger risk (`strict_of_unique`). Applied with
    `B` = local translation-equivariant denoisers (unique optimum ELS) and `A ⊆ B` = local
    `G`-equivariant ones (optimum `G`-ELS): `ELS ≠ G-ELS → R(ELS) < R(G-ELS)`.
-/

namespace GELS

/-- (a) Scaling numerator and denominator by the same non-zero factor. -/
theorem posterior_eq_of_closed (num den numAug denAug c : ℝ) (hc : c ≠ 0)
    (hnum : numAug = c * num) (hden : denAug = c * den) :
    numAug / denAug = num / den := by
  rw [hnum, hden, mul_div_mul_left num den hc]

/-- (b) Strict risk gap between nested classes with a unique optimum over the larger one. -/
theorem strict_of_unique {S : Type*} (R : S → ℝ) (A B : Set S) (hAB : A ⊆ B)
    (xstar : S) (hmin : ∀ y ∈ B, R xstar ≤ R y)
    (huniq : ∀ y ∈ B, (∀ z ∈ B, R y ≤ R z) → y = xstar)
    (ystar : S) (hyA : ystar ∈ A) (hne : ystar ≠ xstar) :
    R xstar < R ystar := by
  have hyB : ystar ∈ B := hAB hyA
  refine lt_of_le_of_ne (hmin ystar hyB) (fun heq => hne (huniq ystar hyB ?_))
  intro z hz
  rw [← heq]
  exact hmin z hz

end GELS
