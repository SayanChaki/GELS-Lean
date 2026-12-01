import Mathlib

/-!
# Claim 1, Step 3: the posterior mean minimises a weighted square loss

For the Gaussian patch mixture of the paper, the risk of a patch function `F` can be
written as `E[ ∑ₖ aₖ(π) (F π - cₖ)² ]`, where `cₖ` are the centre values of the bank
patches and `aₖ(π) = wₖ · exp(-‖π - √ᾱ Pₖ‖² / 2σ²) > 0` their (unnormalised)
posterior weights. Here we prove the two facts the theorem needs:

1. `weighted_sq_identity` / `weighted_mean_minimizes`: pointwise, `t ↦ ∑ aₖ (t - cₖ)²`
   is minimised by the weighted mean `(∑ aₖ cₖ) / (∑ aₖ)` (the G-ELS / ELS formula).
2. `pointwise_minimizer_minimizes`: a pointwise minimiser minimises the expected loss
   for any monotone expectation `E` (e.g. a Lebesgue integral of integrable functions).

**Trust boundary.** That the actual Gaussian-mixture risk has this mixture form is Bayes'
rule plus Fubini; we take it as the modelling step and do not formalise the integral.
-/

namespace GELS

open Finset

/-- Decomposition of a weighted square loss around the weighted mean. -/
theorem weighted_sq_identity {ι : Type*} (s : Finset ι) (a c : ι → ℝ) (t : ℝ)
    (hA : ∑ i ∈ s, a i ≠ 0) :
    ∑ i ∈ s, a i * (t - c i) ^ 2 =
      ∑ i ∈ s, a i * ((∑ j ∈ s, a j * c j) / (∑ j ∈ s, a j) - c i) ^ 2 +
        (∑ i ∈ s, a i) * (t - (∑ j ∈ s, a j * c j) / (∑ j ∈ s, a j)) ^ 2 := by
  have expand : ∀ x : ℝ, ∑ i ∈ s, a i * (x - c i) ^ 2 =
      x ^ 2 * (∑ i ∈ s, a i) - 2 * x * (∑ i ∈ s, a i * c i) + ∑ i ∈ s, a i * c i ^ 2 := by
    intro x
    calc ∑ i ∈ s, a i * (x - c i) ^ 2
        = ∑ i ∈ s, (x ^ 2 * a i - 2 * x * (a i * c i) + a i * c i ^ 2) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = x ^ 2 * (∑ i ∈ s, a i) - 2 * x * (∑ i ∈ s, a i * c i) + ∑ i ∈ s, a i * c i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [expand t, expand ((∑ j ∈ s, a j * c j) / (∑ j ∈ s, a j))]
  field_simp
  ring

/-- **Pointwise optimum.** If the weights have positive (or just non-negative) total mass,
the weighted mean minimises `t ↦ ∑ aᵢ (t - cᵢ)²`. -/
theorem weighted_mean_minimizes {ι : Type*} (s : Finset ι) (a c : ι → ℝ)
    (hA : 0 < ∑ i ∈ s, a i) (t : ℝ) :
    ∑ i ∈ s, a i * ((∑ j ∈ s, a j * c j) / (∑ j ∈ s, a j) - c i) ^ 2 ≤
      ∑ i ∈ s, a i * (t - c i) ^ 2 := by
  rw [weighted_sq_identity s a c t hA.ne']
  have : 0 ≤ (∑ i ∈ s, a i) * (t - (∑ j ∈ s, a j * c j) / (∑ j ∈ s, a j)) ^ 2 :=
    mul_nonneg hA.le (sq_nonneg _)
  linarith

/-- A pointwise minimiser of the integrand minimises the expectation, for any monotone
expectation functional (no linearity needed). -/
theorem pointwise_minimizer_minimizes {P : Type*} (E : (P → ℝ) → ℝ) (hE : Monotone E)
    (r : P → ℝ → ℝ) (Fstar : P → ℝ) (hmin : ∀ π t, r π (Fstar π) ≤ r π t) (F : P → ℝ) :
    E (fun π => r π (Fstar π)) ≤ E (fun π => r π (F π)) :=
  hE (fun π => hmin π (F π))

/-- The (G-)ELS machine as a function of the noisy patch: the posterior-weighted mean of
the bank's centre values. `a k π > 0` are the unnormalised posterior weights. -/
noncomputable def posteriorMean {K P : Type*} (bank : Finset K) (a : K → P → ℝ) (c : K → ℝ)
    (π : P) : ℝ :=
  (∑ k ∈ bank, a k π * c k) / (∑ k ∈ bank, a k π)

/-- **Theorem 1, optimality part (mixture form).** If the risk of a patch function is the
expected mixture loss `E[∑ₖ aₖ(π) (F π - cₖ)²]` with positive total weight at every `π`,
the posterior mean (the G-ELS formula) has the smallest risk among *all* patch functions. -/
theorem posteriorMean_optimal {K P : Type*} (bank : Finset K) (a : K → P → ℝ) (c : K → ℝ)
    (hpos : ∀ π, 0 < ∑ k ∈ bank, a k π) (E : (P → ℝ) → ℝ) (hE : Monotone E) (F : P → ℝ) :
    E (fun π => ∑ k ∈ bank, a k π * (posteriorMean bank a c π - c k) ^ 2) ≤
      E (fun π => ∑ k ∈ bank, a k π * (F π - c k) ^ 2) :=
  pointwise_minimizer_minimizes E hE (fun π t => ∑ k ∈ bank, a k π * (t - c k) ^ 2)
    (posteriorMean bank a c) (fun π t => weighted_mean_minimizes bank (fun k => a k π) c (hpos π) t) F

/-- Gaussian weights are positive, so a non-empty bank with positive prior weights gives
positive total posterior mass at every query patch. -/
theorem gaussian_weights_pos {K P : Type*} (bank : Finset K) (hne : bank.Nonempty)
    (w : K → ℝ) (hw : ∀ k, 0 < w k) (d : K → P → ℝ) (π : P) :
    0 < ∑ k ∈ bank, w k * Real.exp (-(d k π)) :=
  Finset.sum_pos (fun k _ => mul_pos (hw k) (Real.exp_pos _)) hne

end GELS
