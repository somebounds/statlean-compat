/- Adapted for Lean 4.36. Sources at the pinned revision
https://github.com/statopia/statlean4/blob/dd2c4bbc72b7c643e62985d77c84755b31aec9f5/Statlean/LimitTheorems/LindebergFeller.lean
https://github.com/statopia/statlean4/blob/dd2c4bbc72b7c643e62985d77c84755b31aec9f5/Statlean/CharFun/Taylor.lean
-/
/-
Copyright (c) 2026 StatLean Contributors. All rights reserved.
Released under the Apache License, Version 2.0.

Adapted from statopia/statlean4 at dd2c4bbc72b7c643e62985d77c84755b31aec9f5,
Statlean/LimitTheorems/LindebergFeller.lean and Statlean/CharFun/Taylor.lean.
This port permits a different probability space for every row and uses Mathlib's
factorization of independent sums and its Lévy convergence theorem.
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.LinearCombination

/-! # Lindeberg–Feller theorem for independent rows on varying probability spaces -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
namespace IndependentArrayCLT

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## Definitions -/

/-- Lindeberg truncated variance sum:
    `L(ε) = (1/s²) ∑_j ∫_{|X_j| > εs} X_j² dμ`.
    The Lindeberg condition requires `L_n(ε) → 0` for every `ε > 0`. -/
def lindebergSum (μ : Measure Ω)
    {k : ℕ} (X : Fin k → Ω → ℝ) (s ε : ℝ) : ℝ :=
  (1 / s ^ 2) * ∑ j, ∫ ω in {ω | ε * s < |X j ω|}, (X j ω) ^ 2 ∂μ

/-! ## Charfun product factorization for independent sums -/

omit [IsProbabilityMeasure μ] in
private lemma charfun_indep_sum_eq_prod {k : ℕ}
    {X : Fin k → Ω → ℝ} {c : ℝ}
    (hm : ∀ j, AEMeasurable (X j) μ) (hindep : iIndepFun X μ) (t : ℝ) :
    charFun (μ.map (fun ω => (∑ j, X j ω) / c)) t =
      ∏ j, charFun (μ.map (X j)) (t / c) := by
  simp only [div_eq_inv_mul]
  rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i _ => hm i),
    hindep.charFun_map_fun_sum_eq_prod hm]
  simp

private lemma norm_ofReal_mul_I (θ : ℝ) : ‖(↑θ * Complex.I : ℂ)‖ = |θ| := by
  rw [Complex.norm_mul, Complex.norm_I, mul_one]
  exact Complex.norm_real θ

/-- Pointwise: `‖exp(iθ) - (1 + iθ - θ²/2)‖ ≤ 4|θ|³`. Uses `exp_bound` for `|θ| ≤ 1`
and the triangle inequality for `|θ| > 1`. -/
private lemma norm_cexp_sub_quadratic_le (θ : ℝ) :
    ‖Complex.exp (↑θ * Complex.I) -
      ((1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2)‖ ≤ 4 * |θ| ^ 3 := by
  by_cases hθ : |θ| ≤ 1
  · -- Case |θ| ≤ 1: use Complex.exp_bound
    have hx : ‖(↑θ * Complex.I : ℂ)‖ ≤ 1 := by rw [norm_ofReal_mul_I]; exact hθ
    have key := Complex.exp_bound hx (n := 3) (by norm_num)
    have sum_eq : ∑ m ∈ Finset.range 3, (↑θ * Complex.I) ^ m / ↑(Nat.factorial m) =
        (1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      have : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (θ : ℂ) ^ 2 * (1 / 2) * this
    rw [sum_eq] at key
    calc ‖Complex.exp (↑θ * Complex.I) -
        ((1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2)‖
        ≤ ‖(↑θ * Complex.I : ℂ)‖ ^ 3 *
          (↑(Nat.succ 3) * (↑(Nat.factorial 3) * ↑(3 : ℕ))⁻¹) := key
      _ = |θ| ^ 3 * (4 * (6 * 3)⁻¹) := by rw [norm_ofReal_mul_I]; norm_num
      _ ≤ 4 * |θ| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg θ) 3]
  · -- Case |θ| > 1: triangle inequality
    push Not at hθ
    have hθ3 : 1 < |θ| ^ 3 := by
      have : 0 ≤ (1 : ℝ) := by norm_num
      nlinarith [sq_abs θ, sq_nonneg (|θ| - 1)]
    calc ‖Complex.exp (↑θ * Complex.I) -
        ((1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2)‖
        ≤ ‖Complex.exp (↑θ * Complex.I)‖ +
          ‖(1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + |θ| + θ ^ 2 / 2) := by
          gcongr
          · rw [Complex.norm_exp_ofReal_mul_I]
          · calc ‖(1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2‖
                ≤ ‖(1 : ℂ) + ↑θ * Complex.I‖ + ‖(↑θ : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
              _ ≤ (‖(1 : ℂ)‖ + ‖↑θ * Complex.I‖) + ‖(↑θ : ℂ) ^ 2 / 2‖ := by
                  gcongr; exact norm_add_le _ _
              _ = 1 + |θ| + θ ^ 2 / 2 := by
                  rw [norm_ofReal_mul_I]
                  simp
      _ ≤ 4 * |θ| ^ 3 := by nlinarith [sq_abs θ, sq_nonneg θ, abs_nonneg θ]

private lemma norm_prod_sub_prod_le_sum :
    ∀ {n : ℕ} (z w : Fin n → ℂ),
      (∀ i, ‖z i‖ ≤ 1) → (∀ i, ‖w i‖ ≤ 1) →
      ‖∏ i, z i - ∏ i, w i‖ ≤ ∑ i, ‖z i - w i‖ := by
  intro n
  induction n with
  | zero =>
    intro z w _ _
    simp
  | succ n ih =>
    intro z w hz hw
    -- Split at last element
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    -- Use: a*b - c*d = (a - c)*b + c*(b - d)
    set a := ∏ i : Fin n, z (Fin.castSucc i)
    set b := z (Fin.last n)
    set c := ∏ i : Fin n, w (Fin.castSucc i)
    set d := w (Fin.last n)
    have key : a * b - c * d = (a - c) * b + c * (b - d) := by ring
    rw [key]
    calc ‖(a - c) * b + c * (b - d)‖
        ≤ ‖(a - c) * b‖ + ‖c * (b - d)‖ := norm_add_le _ _
      _ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
          gcongr <;> exact norm_mul_le _ _
      _ ≤ ‖a - c‖ * 1 + 1 * ‖b - d‖ := by
          gcongr
          · exact hz (Fin.last n)
          · calc ‖c‖ = ‖∏ i : Fin n, w (Fin.castSucc i)‖ := rfl
              _ ≤ ∏ i : Fin n, ‖w (Fin.castSucc i)‖ :=
                  Finset.norm_prod_le Finset.univ _
              _ ≤ 1 := Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
                  (fun i _ => hw (Fin.castSucc i))
      _ = ‖a - c‖ + ‖b - d‖ := by ring
      _ ≤ (∑ i : Fin n, ‖z (Fin.castSucc i) - w (Fin.castSucc i)‖) +
            ‖z (Fin.last n) - w (Fin.last n)‖ := by
          gcongr
          exact ih _ _ (fun i => hz (Fin.castSucc i)) (fun i => hw (Fin.castSucc i))

/-- `|e^{iθ} - (1+iθ-θ²/2)| ≤ 4θ²` for all θ. Uses the cubic bound for |θ| ≤ 1
    and triangle inequality for |θ| > 1. -/
private lemma norm_cexp_sub_quadratic_le_sq (θ : ℝ) :
    ‖Complex.exp (↑θ * Complex.I) -
      ((1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2)‖ ≤ 4 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · -- |θ| ≤ 1: from cubic bound, 4|θ|³ ≤ 4θ² since |θ|³ ≤ θ²
    have h1 : |θ| ^ 3 ≤ θ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_of_le_one (abs_nonneg _) hθ (by norm_num)
    calc ‖_‖ ≤ 4 * |θ| ^ 3 := norm_cexp_sub_quadratic_le θ
      _ ≤ 4 * θ ^ 2 := by linarith
  · -- |θ| > 1: triangle inequality
    push Not at hθ
    have hθ_norm_I : ‖↑θ * Complex.I‖ = |θ| := by
      rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hθ_sq_norm : ‖(↑θ : ℂ) ^ 2 / 2‖ = θ ^ 2 / 2 := by
      simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ‖Complex.exp (↑θ * Complex.I) -
          ((1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2)‖
        ≤ ‖Complex.exp (↑θ * Complex.I)‖ +
          ‖(1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + |θ| + θ ^ 2 / 2) := by
          gcongr
          · simp [Complex.norm_exp_ofReal_mul_I]
          · calc ‖(1 : ℂ) + ↑θ * Complex.I - (↑θ : ℂ) ^ 2 / 2‖
                ≤ ‖(1 : ℂ) + ↑θ * Complex.I‖ + ‖(↑θ : ℂ) ^ 2 / 2‖ := norm_sub_le _ _
              _ ≤ (‖(1 : ℂ)‖ + ‖↑θ * Complex.I‖) + ‖(↑θ : ℂ) ^ 2 / 2‖ := by
                  gcongr; exact norm_add_le _ _
              _ = 1 + |θ| + θ ^ 2 / 2 := by
                  rw [norm_one, hθ_norm_I, hθ_sq_norm]
      _ ≤ 4 * θ ^ 2 := by nlinarith [sq_abs θ, sq_nonneg (|θ| - 1)]

/-- Per-term charfun error bound used in `sum_charfun_errors_le`. -/
private lemma charfun_error_le_j
    {X : Ω → ℝ} {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε)
    (hmean : ∫ ω, X ω ∂μ = 0)
    (hL2 : MemLp X 2 μ)
    (t : ℝ) :
    ‖charFun (μ.map X) (t / s) -
      ((1 : ℂ) - (((∫ ω, (X ω) ^ 2 ∂μ) * t ^ 2 / (2 * s ^ 2) : ℝ) : ℂ))‖ ≤
      4 * |t| ^ 3 * ε / s ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ +
      4 * t ^ 2 / s ^ 2 * ∫ ω in {ω | ε * s < |X ω|}, (X ω) ^ 2 ∂μ := by
  have hm := hL2.aemeasurable
  have hs_small : NullMeasurableSet {ω : Ω | |X ω| ≤ ε * s} μ :=
    hL2.aestronglyMeasurable.norm.nullMeasurableSet_le aestronglyMeasurable_const
  have hX2_int : Integrable (fun ω => (X ω) ^ 2) μ := hL2.integrable_sq
  have hX_int : Integrable X μ :=
    (hL2.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2)).integrable (by norm_num)
  -- charFun expressed as integral over Ω
  have char_eq : charFun (μ.map X) (t / s) =
      ∫ ω, Complex.exp (↑(t / s * X ω) * Complex.I) ∂μ := by
    rw [charFun_apply_real]
    have key : ∫ x : ℝ, Complex.exp (↑(t / s) * ↑x * Complex.I) ∂(μ.map X) =
        ∫ ω, Complex.exp (↑(t / s) * ↑(X ω) * Complex.I) ∂μ :=
      integral_map hm
        ((Complex.continuous_exp.comp (by fun_prop :
          Continuous (fun x : ℝ => (↑(t/s) : ℂ) * ↑x * Complex.I))).aestronglyMeasurable)
    rw [key]; congr 1; ext ω; push_cast; ring
  -- Integrability of complex terms
  have hI_tXI : Integrable (fun ω => (↑(t / s * X ω) * Complex.I : ℂ)) μ := by
    rw [show (fun ω => (↑(t / s * X ω) * Complex.I : ℂ)) =
        fun ω => ((↑(t / s) * Complex.I : ℂ) * ↑(X ω)) from by ext ω; push_cast; ring]
    exact hX_int.ofReal.const_mul _
  have hI_sq : Integrable (fun ω => ((↑(t / s * X ω) : ℂ) ^ 2 / 2 : ℂ)) μ := by
    rw [show (fun ω => ((↑(t / s * X ω) : ℂ) ^ 2 / 2 : ℂ)) =
        fun ω => ((↑(t / s) : ℂ) ^ 2 / 2 * ↑((X ω) ^ 2)) from by ext ω; push_cast; ring]
    exact hX2_int.ofReal.const_mul _
  have hI_quad : Integrable (fun ω =>
      (1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ) ^ 2 / 2) μ :=
    ((integrable_const _).add hI_tXI).sub hI_sq
  -- Quadratic approximation as integral
  have int_tXI : ∫ ω, (↑(t / s * X ω) * Complex.I : ℂ) ∂μ = 0 := by
    rw [show (fun ω => (↑(t / s * X ω) * Complex.I : ℂ)) =
        fun ω => ((↑(t / s) * Complex.I : ℂ) * ↑(X ω)) from by ext ω; push_cast; ring,
      integral_const_mul, integral_complex_ofReal, hmean]; simp
  have int_sq : ∫ ω, ((↑(t / s * X ω) : ℂ) ^ 2 / 2 : ℂ) ∂μ =
      ((↑(t / s) : ℂ) ^ 2 / 2 * ↑(∫ ω, (X ω) ^ 2 ∂μ) : ℂ) := by
    rw [show (fun ω => ((↑(t / s * X ω) : ℂ) ^ 2 / 2 : ℂ)) =
        fun ω => ((↑(t / s) : ℂ) ^ 2 / 2 * ↑((X ω) ^ 2)) from by ext ω; push_cast; ring,
      integral_const_mul, integral_complex_ofReal]
  have quad_eq : ((1 : ℂ) - (((∫ ω, (X ω) ^ 2 ∂μ) * t ^ 2 / (2 * s ^ 2) : ℝ) : ℂ)) =
      ∫ ω, ((1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ) ^ 2 / 2) ∂μ := by
    have h_split : ∫ ω, ((1 : ℂ) + ↑(t / s * X ω) * Complex.I -
        (↑(t / s * X ω) : ℂ) ^ 2 / 2) ∂μ =
        (∫ _ω : Ω, (1 : ℂ) ∂μ + ∫ ω, (↑(t / s * X ω) * Complex.I : ℂ) ∂μ) -
        ∫ ω, ((↑(t / s * X ω) : ℂ) ^ 2 / 2) ∂μ := by
      rw [← integral_add (integrable_const _) hI_tXI]
      exact integral_sub ((integrable_const _).add hI_tXI) hI_sq
    rw [h_split, int_tXI, int_sq, integral_const, probReal_univ, one_smul]
    push_cast; ring
  -- Both terms are integrable, so the norm of their difference is integrable.
  have hI_exp : Integrable (fun ω => Complex.exp (↑(t / s * X ω) * Complex.I)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (((Complex.measurable_ofReal.comp_aemeasurable (hm.const_mul (t/s))).mul_const
        Complex.I).cexp.aestronglyMeasurable)
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have hI_err_norm : Integrable (fun ω => ‖Complex.exp (↑(t / s * X ω) * Complex.I) -
      ((1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ)^2 / 2)‖) μ :=
    (hI_exp.sub hI_quad).norm
  -- Rewrite and split integral
  rw [char_eq, quad_eq]
  calc ‖∫ ω, Complex.exp (↑(t / s * X ω) * Complex.I) ∂μ -
        ∫ ω, ((1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ) ^ 2 / 2) ∂μ‖
      = ‖∫ ω, (Complex.exp (↑(t / s * X ω) * Complex.I) -
          ((1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ) ^ 2 / 2)) ∂μ‖ := by
        rw [integral_sub hI_exp hI_quad]
    _ ≤ ∫ ω, ‖Complex.exp (↑(t / s * X ω) * Complex.I) -
          ((1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ) ^ 2 / 2)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ ω in {ω | |X ω| ≤ ε * s}, ‖_‖ ∂μ +
          ∫ ω in {ω | ε * s < |X ω|}, ‖_‖ ∂μ := by
        rw [show {ω : Ω | ε * s < |X ω|} = {ω | |X ω| ≤ ε * s}ᶜ from by
          ext ω; simp [not_le], ← integral_add_compl₀ hs_small hI_err_norm]
    _ ≤ (4 * |t| ^ 3 * ε / s ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ) +
          (4 * t ^ 2 / s ^ 2 * ∫ ω in {ω | ε * s < |X ω|}, (X ω) ^ 2 ∂μ) := by
        gcongr
        · -- Small set: cubic bound, |X|³ ≤ εs·X² on {|X| ≤ εs}
          calc ∫ ω in {ω | |X ω| ≤ ε * s}, ‖_‖ ∂μ
              ≤ ∫ ω in {ω | |X ω| ≤ ε * s}, 4 * |t| ^ 3 * ε / s ^ 2 * (X ω) ^ 2 ∂μ := by
                apply setIntegral_mono_on₀ hI_err_norm.integrableOn
                  ((hX2_int.const_mul _).integrableOn) hs_small
                intro ω hω
                simp only [Set.mem_ofPred_eq] at hω
                change ‖Complex.exp (↑(t / s * X ω) * Complex.I) -
                    ((1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ) ^ 2 / 2)‖
                    ≤ 4 * |t| ^ 3 * ε / s ^ 2 * (X ω) ^ 2
                calc ‖_‖ ≤ 4 * |t / s * X ω| ^ 3 := norm_cexp_sub_quadratic_le _
                  _ = 4 * |t| ^ 3 / s ^ 3 * |X ω| ^ 3 := by
                      rw [abs_mul, abs_div]; simp only [abs_of_pos hs]; ring
                  _ ≤ 4 * |t| ^ 3 / s ^ 3 * (ε * s * (X ω) ^ 2) := by
                      gcongr
                      calc |X ω| ^ 3 = |X ω| ^ 2 * |X ω| := by ring
                        _ = (X ω) ^ 2 * |X ω| := by rw [sq_abs]
                        _ ≤ (X ω) ^ 2 * (ε * s) := by gcongr
                        _ = ε * s * (X ω) ^ 2 := by ring
                  _ = 4 * |t| ^ 3 * ε / s ^ 2 * (X ω) ^ 2 := by field_simp
            _ ≤ 4 * |t| ^ 3 * ε / s ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ := by
                rw [integral_const_mul]
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact setIntegral_le_integral hX2_int (ae_of_all _ fun ω => sq_nonneg _)
        · -- Large set: quadratic bound
          rw [← integral_const_mul]
          apply setIntegral_mono hI_err_norm.integrableOn
              ((hX2_int.const_mul (4 * t ^ 2 / s ^ 2)).integrableOn)
          intro ω
          change ‖Complex.exp (↑(t / s * X ω) * Complex.I) -
              ((1 : ℂ) + ↑(t / s * X ω) * Complex.I - (↑(t / s * X ω) : ℂ) ^ 2 / 2)‖
              ≤ 4 * t ^ 2 / s ^ 2 * (X ω) ^ 2
          calc ‖_‖ ≤ 4 * (t / s * X ω) ^ 2 := norm_cexp_sub_quadratic_le_sq _
            _ = 4 * t ^ 2 / s ^ 2 * (X ω) ^ 2 := by field_simp

/-- Sum of the two Taylor-remainder bounds over a row. -/
private lemma sum_charfun_errors_le
    {k : ℕ} {X : Fin k → Ω → ℝ} {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε)
    (hmean : ∀ j, ∫ ω, X j ω ∂μ = 0)
    (hL2 : ∀ j, MemLp (X j) 2 μ)
    (t : ℝ) :
    ∑ j : Fin k, ‖charFun (μ.map (X j)) (t / s) -
      ((1 : ℂ) - (((∫ ω, (X j ω) ^ 2 ∂μ) * t ^ 2 / (2 * s ^ 2) : ℝ) : ℂ))‖ ≤
      4 * |t| ^ 3 * ε * ((∑ j, ∫ ω, (X j ω) ^ 2 ∂μ) / s ^ 2) + 4 * t ^ 2 * lindebergSum μ X s ε := by
  -- Apply per-term bound and collect
  have per_j : ∀ j : Fin k, ‖charFun (μ.map (X j)) (t / s) -
      ((1 : ℂ) - (((∫ ω, (X j ω) ^ 2 ∂μ) * t ^ 2 / (2 * s ^ 2) : ℝ) : ℂ))‖ ≤
      4 * |t| ^ 3 * ε / s ^ 2 * ∫ ω, (X j ω) ^ 2 ∂μ +
      4 * t ^ 2 / s ^ 2 * ∫ ω in {ω | ε * s < |X j ω|}, (X j ω) ^ 2 ∂μ :=
    fun j => charfun_error_le_j hs hε (hmean j) (hL2 j) t
  calc ∑ j : Fin k, ‖_‖
      ≤ ∑ j : Fin k, (4 * |t| ^ 3 * ε / s ^ 2 * ∫ ω, (X j ω) ^ 2 ∂μ +
          4 * t ^ 2 / s ^ 2 * ∫ ω in {ω | ε * s < |X j ω|}, (X j ω) ^ 2 ∂μ) :=
        Finset.sum_le_sum (fun j _ => per_j j)
    _ = 4 * |t| ^ 3 * ε / s ^ 2 * ∑ j, ∫ ω, (X j ω) ^ 2 ∂μ +
          4 * t ^ 2 / s ^ 2 * ∑ j, ∫ ω in {ω | ε * s < |X j ω|}, (X j ω) ^ 2 ∂μ := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 4 * |t| ^ 3 * ε * ((∑ j, ∫ ω, (X j ω) ^ 2 ∂μ) / s ^ 2) + 4 * t ^ 2 * lindebergSum μ X s ε := by
        unfold lindebergSum
        ring

/-- Each per-index variance ratio is bounded by ε² + lindebergSum(ε).
    Key step: split σ_j² = ∫_small X_j² + ∫_large X_j²,
    bound small by ε²s² (since |X_j| ≤ εs on the small set),
    bound large by the full lindebergSum (positivity + Finset.single_le_sum). -/
private lemma var_ratio_le_lindeberg
    {k : ℕ} {X : Fin k → Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hL2 : ∀ j, MemLp (X j) 2 μ) (j : Fin k) (ε : ℝ) :
    (∫ ω, (X j ω) ^ 2 ∂μ) / s ^ 2 ≤ ε ^ 2 + lindebergSum μ X s ε := by
  unfold lindebergSum
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  have hs2pos : 0 < s ^ 2 := pow_pos hs 2
  -- Split σ_j² = ∫_small X_j² + ∫_large X_j²
  have hsplit : ∫ ω, (X j ω) ^ 2 ∂μ =
      ∫ ω in {ω | |X j ω| ≤ ε * s}, (X j ω) ^ 2 ∂μ +
      ∫ ω in {ω | ε * s < |X j ω|}, (X j ω) ^ 2 ∂μ := by
    have hcompl : {ω : Ω | |X j ω| ≤ ε * s}ᶜ = {ω | ε * s < |X j ω|} := by
      ext ω; simp [not_le]
    rw [← hcompl]
    exact (integral_add_compl₀
      ((hL2 j).aestronglyMeasurable.norm.nullMeasurableSet_le aestronglyMeasurable_const)
      (hL2 j).integrable_sq).symm
  -- Small set: ∫_{|X_j|≤εs} X_j² ≤ ε²s²  (since X_j² ≤ ε²s² on the set)
  have hsmall : ∫ ω in {ω | |X j ω| ≤ ε * s}, (X j ω) ^ 2 ∂μ ≤ ε ^ 2 * s ^ 2 := by
    have hbound : (fun ω => (X j ω) ^ 2) ≤ᶠ[ae (μ.restrict {ω | |X j ω| ≤ ε * s})]
        fun _ => ε ^ 2 * s ^ 2 := by
      filter_upwards [ae_restrict_mem₀ ((hL2 j).aestronglyMeasurable.norm.nullMeasurableSet_le
        aestronglyMeasurable_const)]
      intro ω hω
      calc (X j ω) ^ 2 = |X j ω| ^ 2 := (sq_abs _).symm
        _ ≤ (ε * s) ^ 2 := by
            apply sq_le_sq'; linarith [abs_nonneg (X j ω)]; exact hω
        _ = ε ^ 2 * s ^ 2 := by ring
    calc ∫ ω in {ω | |X j ω| ≤ ε * s}, (X j ω) ^ 2 ∂μ
        ≤ ∫ ω in {ω | |X j ω| ≤ ε * s}, ε ^ 2 * s ^ 2 ∂μ :=
          setIntegral_mono_ae_restrict (hL2 j).integrable_sq.integrableOn
            (integrable_const _).integrableOn hbound
      _ = μ.real {ω | |X j ω| ≤ ε * s} • (ε ^ 2 * s ^ 2) := setIntegral_const _
      _ ≤ ε ^ 2 * s ^ 2 := by
          rw [smul_eq_mul]
          nlinarith [measureReal_le_one (μ := μ) (s := {ω | |X j ω| ≤ ε * s}),
                     measureReal_nonneg (μ := μ) (s := {ω | |X j ω| ≤ ε * s}),
                     mul_nonneg (sq_nonneg ε) (sq_nonneg s)]
  -- Large set: ∫_{|X_j|>εs} X_j² ≤ ∑_i ∫_{|X_i|>εs} X_i²  (nonnegativity + single_le_sum)
  have hlarge : ∫ ω in {ω | ε * s < |X j ω|}, (X j ω) ^ 2 ∂μ ≤
      ∑ i, ∫ ω in {ω | ε * s < |X i ω|}, (X i ω) ^ 2 ∂μ :=
    Finset.single_le_sum
      (f := fun i => ∫ ω in {ω | ε * s < |X i ω|}, (X i ω) ^ 2 ∂μ)
      (fun i _ => integral_nonneg (fun ω => sq_nonneg _))
      (Finset.mem_univ j)
  -- Combine: σ_j²/s² ≤ ε² + (1/s²)·∑_i large_i = ε² + lindebergSum(ε)
  rw [div_le_iff₀ hs2pos]
  have hrhs : (ε ^ 2 + 1 / s ^ 2 * ∑ i, ∫ ω in {ω | ε * s < |X i ω|}, (X i ω) ^ 2 ∂μ) * s ^ 2 =
      ε ^ 2 * s ^ 2 + ∑ i, ∫ ω in {ω | ε * s < |X i ω|}, (X i ω) ^ 2 ∂μ := by
    rw [add_mul, one_div, inv_mul_eq_div, div_mul_cancel₀ _ hs2]
  linarith [hrhs, hsplit]


/-- Comparing a Gaussian factor with its linear approximation costs at most `a²`. -/
private lemma gaussian_factor_error {a : ℝ} (ha : 0 ≤ a) :
    ‖((1 : ℂ) - ↑a) - Complex.exp (-(a : ℂ))‖ ≤ a ^ 2 := by
  have hcast : (1 : ℂ) - ↑a - Complex.exp (-(↑a : ℂ)) =
      ↑(1 - a - Real.exp (-a)) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [Real.add_one_le_exp (-a)])]
  by_cases h : a ≤ 1
  · have hb := Real.abs_exp_sub_one_sub_id_le (x := -a) (by simpa [abs_of_nonneg ha] using h)
    linarith [le_abs_self (Real.exp (-a) - 1 - -a)]
  · nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha), mul_nonneg ha (by linarith : 0 ≤ a - 1)]

/-- Quantitative row estimate. The comparison law is Gaussian with exactly the
row's variance; only the two moments and truncation tail of this row enter. -/
theorem row_error {k : ℕ} {X : Fin k → Ω → ℝ} {s ε : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hind : iIndepFun X μ)
    (hL2 : ∀ j, MemLp (X j) 2 μ) (hmean : ∀ j, ∫ ω, X j ω ∂μ = 0) (t : ℝ) :
    let v := (∑ j, ∫ ω, (X j ω)^2 ∂μ) / s^2
    let c := t^2 / 2
    let L := lindebergSum μ X s ε
    ‖charFun (μ.map (fun ω => (∑ j, X j ω) / s)) t - Complex.exp (-(↑(c * v) : ℂ))‖ ≤
      4 * |t|^3 * ε * v + 4 * t^2 * L + c * (ε^2 + L) * (c * v) := by
  intro v c L
  let a (j : Fin k) := (∫ ω, (X j ω)^2 ∂μ) * t^2 / (2 * s^2)
  have ha j : a j = ((∫ ω, (X j ω)^2 ∂μ) / s^2) * c := by dsimp [a, c]; ring
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by norm_num)
  have ha0 j : 0 ≤ a j := by rw [ha]; positivity
  have hasum : ∑ j, a j = c * v := by
    simp_rw [ha]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    exact mul_comm _ _
  have hmax j : a j ≤ c * (ε^2 + L) := by
    rw [ha, mul_comm]
    exact mul_le_mul_of_nonneg_left (var_ratio_le_lindeberg hs hL2 j ε) hc
  let φ (j : Fin k) := charFun (μ.map (X j)) (t / s)
  let G (j : Fin k) := Complex.exp (-(↑(a j) : ℂ))
  have hG : ∏ j, G j = Complex.exp (-(↑(c * v) : ℂ)) := by
    rw [← hasum, ← Complex.exp_sum]
    simp
  rw [charfun_indep_sum_eq_prod (fun j => (hL2 j).aemeasurable) hind t, ← hG]
  calc
    ‖∏ j, φ j - ∏ j, G j‖ ≤ ∑ j, ‖φ j - G j‖ :=
      norm_prod_sub_prod_le_sum φ G (fun _ => norm_charFun_le_one _) (fun j => by
        simpa [G, Complex.norm_exp] using Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha0 j)))
    _ ≤ ∑ j, (‖φ j - ((1 : ℂ) - ↑(a j))‖ + c * (ε^2 + L) * a j) := by
      apply Finset.sum_le_sum
      intro j _
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((1 : ℂ) - ↑(a j)) _).trans ?_
      apply add_le_add_right
      exact (gaussian_factor_error (ha0 j)).trans (by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hmax j) (ha0 j))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hasum]
      exact add_le_add_left (sum_charfun_errors_le hs hε hmean hL2 t) _

variable {Ωr : ℕ → Type*} [∀ n, MeasurableSpace (Ωr n)]
  {P : (n : ℕ) → Measure (Ωr n)} [∀ n, IsProbabilityMeasure (P n)]

/-- The independent triangular-array Lindeberg–Feller CLT. The row laws may
vary, and the positive scales need only asymptotically normalize the total variance. -/
theorem tendstoInDistribution_sum_div {k : ℕ → ℕ} {X : (n : ℕ) → Fin (k n) → Ωr n → ℝ}
    {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n)
    (hind : ∀ n, iIndepFun (X n) (P n)) (hL2 : ∀ n j, MemLp (X n j) 2 (P n))
    (hmean : ∀ n j, ∫ ω, X n j ω ∂P n = 0)
    (hvar : Tendsto (fun n => (∑ j, variance (X n j) (P n)) / (s n)^2) atTop (𝓝 1))
    (hL : ∀ ε > 0, Tendsto (fun n => lindebergSum (P n) (X n) (s n) ε) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => (∑ j, X n j ω) / s n) atTop id P (gaussianReal 0 1) := by
  apply (tendstoInDistribution_iff_tendsto_charFun
    (fun n => ((Finset.aemeasurable_fun_sum _ fun j _ => (hL2 n j).aemeasurable).div_const _))
    aemeasurable_id).mpr
  intro t
  let v (n : ℕ) := (∑ j, ∫ ω, (X n j ω)^2 ∂P n) / (s n)^2
  have hv : Tendsto v atTop (𝓝 1) := by
    simpa only [v, variance_eq_integral (hL2 _ _).aemeasurable, hmean, sub_zero] using hvar
  let c := t^2 / 2
  let G (n : ℕ) := Complex.exp (-(↑(c * v n) : ℂ))
  have hG : Tendsto G atTop (𝓝 (charFun ((gaussianReal 0 1).map id) t)) := by
    have hc : Tendsto (fun n => c * v n) atTop (𝓝 c) := by simpa using hv.const_mul c
    have he := Complex.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hc).neg
    simpa [G, c, charFun_gaussianReal, Function.comp_def] using he
  refine (tendsto_iff_norm_sub_tendsto_zero).mpr ?_
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun n => norm_sub_le_norm_sub_add_norm_sub _ (G n) _)
  have herr : Tendsto (fun n => ‖charFun ((P n).map (fun ω => (∑ j, X n j ω) / s n)) t - G n‖)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    let B (ε : ℝ) := 4 * |t|^3 * ε + c * ε^2 * c
    have hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Continuous B := by dsimp [B]; fun_prop
      simpa [B] using (show Tendsto B (𝓝[>] 0) (𝓝 (B 0)) from h.continuousWithinAt)
    have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, hε, hBδ⟩ := (pos.and (hB.eventually_lt_const hδ)).exists
    let L (n : ℕ) := lindebergSum (P n) (X n) (s n) ε
    have hl : Tendsto L atTop (𝓝 0) := hL ε hε
    have hb : Tendsto (fun n => 4 * |t|^3 * ε * v n + 4 * t^2 * L n +
        c * (ε^2 + L n) * (c * v n)) atTop (𝓝 (B ε)) := by
      simpa [B] using (((hv.const_mul (4 * |t|^3 * ε)).add (hl.const_mul (4 * t^2))).add
        (((hl.const_add (ε^2)).const_mul c).mul (hv.const_mul c)))
    filter_upwards [hs, hb.eventually_lt_const hBδ] with n hn hnδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (row_error hn hε (hind n) (hL2 n) (hmean n) t).trans_lt hnδ
  simpa using herr.add (tendsto_iff_norm_sub_tendsto_zero.mp hG)

end IndependentArrayCLT
