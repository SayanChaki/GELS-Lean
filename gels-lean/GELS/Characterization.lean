import Mathlib

/-!
# Claim 1, Lemma 1: local + G-equivariant ⇔ H-invariant patch function

Pixels form an additive commutative group `Ω` (e.g. `ZMod L × ZMod L`, the torus).
A point group `H` acts on `Ω` by additive automorphisms (`DistribMulAction`), e.g. the
eight symmetries `D4` of the square lattice fixing pixel `0`. The symmetry group of the
paper is `G = Ω ⋊ H`; we state equivariance separately for translations and for `H`,
which together are equivariance under `G`.

Images are functions `Ω → V`. A denoiser is a map `f : (Ω → V) → (Ω → V)`.
-/

namespace GELS

variable {Ω V : Type*} [AddCommGroup Ω]

/-- Translation of an image by `a`: `(transl a φ) u = φ (u - a)`. -/
def transl (a : Ω) (φ : Ω → V) : Ω → V := fun u => φ (u - a)

/-- Point-group action on images: `(hact h φ) u = φ (h⁻¹ • u)`. -/
def hact {H : Type*} [Group H] [DistribMulAction H Ω] (h : H) (φ : Ω → V) : Ω → V :=
  fun u => φ (h⁻¹ • u)

/-- The patch of `φ` at pixel `p`, as a function of the offset `u`. -/
def patch (φ : Ω → V) (p : Ω) : Ω → V := fun u => φ (p + u)

/-- `F` reads its argument only on the neighbourhood `N`. -/
def ReadsOnly (N : Set Ω) (F : (Ω → V) → V) : Prop :=
  ∀ π π' : Ω → V, (∀ u ∈ N, π u = π' u) → F π = F π'

/-- `f` is `N`-local: output pixel `p` only depends on the input on `p + N`. -/
def IsLocal (N : Set Ω) (f : (Ω → V) → (Ω → V)) : Prop :=
  ∀ (φ ψ : Ω → V) (p : Ω), (∀ u ∈ N, φ (p + u) = ψ (p + u)) → f φ p = f ψ p

/-- Translation equivariance. -/
def TranslEquivariant (f : (Ω → V) → (Ω → V)) : Prop :=
  ∀ (a : Ω) (φ : Ω → V), f (transl a φ) = transl a (f φ)

/-- Equivariance under the point group `H`. -/
def HEquivariant (H : Type*) [Group H] [DistribMulAction H Ω] (f : (Ω → V) → (Ω → V)) : Prop :=
  ∀ (h : H) (φ : Ω → V), f (hact h φ) = hact h (f φ)

/-- The patch at `p` is the image translated so that `p` sits at the origin. -/
lemma patch_eq_transl (φ : Ω → V) (p : Ω) : patch φ p = transl (-p) φ := by
  funext u
  simp only [patch, transl, sub_neg_eq_add, add_comm]

/-- The patch of an `h`-transformed image is the `h`-transform of a patch. -/
lemma patch_hact {H : Type*} [Group H] [DistribMulAction H Ω] (h : H) (φ : Ω → V) (p : Ω) :
    patch (hact h φ) p = hact h (patch φ (h⁻¹ • p)) := by
  funext u
  simp only [patch, hact, smul_add]

/-- **Lemma 1 (characterisation).** A denoiser is `N`-local, translation-equivariant and
`H`-equivariant if and only if it applies one `H`-invariant function `F`, which reads
only the neighbourhood `N`, to the patch at every pixel. -/
theorem local_equivariant_iff (H : Type*) [Group H] [DistribMulAction H Ω]
    (N : Set Ω) (f : (Ω → V) → (Ω → V)) :
    (IsLocal N f ∧ TranslEquivariant f ∧ HEquivariant H f) ↔
      ∃ F : (Ω → V) → V, ReadsOnly N F ∧ (∀ (h : H) (π : Ω → V), F (hact h π) = F π) ∧
        ∀ (φ : Ω → V) (p : Ω), f φ p = F (patch φ p) := by
  constructor
  · rintro ⟨hloc, htr, hH⟩
    refine ⟨fun π => f π 0, ?_, ?_, ?_⟩
    · -- reads only `N`: locality at the origin
      intro π π' hπ
      apply hloc π π' 0
      intro u hu
      simpa only [zero_add] using hπ u hu
    · -- invariance: `H` fixes the origin
      intro h π
      show f (hact h π) 0 = f π 0
      rw [hH h π]
      simp only [hact, smul_zero]
    · -- every output pixel is `F` of its patch
      intro φ p
      show f φ p = f (patch φ p) 0
      rw [patch_eq_transl, htr (-p) φ]
      simp only [transl, zero_sub, neg_neg]
  · rintro ⟨F, hread, hinv, hf⟩
    refine ⟨?_, ?_, ?_⟩
    · intro φ ψ p hφψ
      rw [hf φ p, hf ψ p]
      exact hread _ _ (fun u hu => hφψ u hu)
    · intro a φ
      funext p
      rw [hf (transl a φ) p]
      show F (patch (transl a φ) p) = f φ (p - a)
      rw [hf φ (p - a)]
      congr 1
      funext u
      simp only [patch, transl]
      congr 1
      abel
    · intro h φ
      funext p
      rw [hf (hact h φ) p, patch_hact, hinv]
      show F (patch φ (h⁻¹ • p)) = f φ (h⁻¹ • p)
      rw [hf φ (h⁻¹ • p)]

end GELS
