import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Physical shell mass in log-radius coordinates -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace ThermalCrystals.Ground

private abbrev RadialSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private theorem lintegral_radial_density (d : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : RadialSpace d, f ‖x‖) =
      (volume : Measure (RadialSpace d)).toSphere univ *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d) * f r := by
  let μ := (volume : Measure (RadialSpace d))
  let e := homeomorphUnitSphereProd (RadialSpace d)
  let g : sphere (0 : RadialSpace d) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => f p.2
  have mp : MeasurePreserving e (μ.comap (↑)) (μ.toSphere.prod (Measure.volumeIoiPow d)) := by
    simpa [RadialSpace, finrank_euclideanSpace, μ, e] using μ.measurePreserving_homeomorphUnitSphereProd
  calc
    _ = ∫⁻ z : ({0}ᶜ : Set (RadialSpace d)), f ‖(z : RadialSpace d)‖ ∂μ.comap (↑) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ p, g p ∂μ.toSphere.prod (Measure.volumeIoiPow d) := by
      simpa only [g, e, homeomorphUnitSphereProd_apply_snd_coe, Function.comp_apply] using
        mp.lintegral_comp_emb e.measurableEmbedding g
    _ = μ.toSphere univ * ∫⁻ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow d := by
      rw [lintegral_prod g (hf.comp (measurable_subtype_coe.comp measurable_snd)).aemeasurable]
      simp only [g, lintegral_const, mul_comm]
    _ = _ := by
      congr 1
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ d)) (by fun_prop)
        (g := fun r : Ioi (0 : ℝ) => f r) (hf.comp measurable_subtype_coe)]
      exact lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ d) * f r)

/-- The Euclidean radial Jacobian on a closed annulus is exp((d+1)s) in log radius.
This formula applies also to infinite mass. -/
theorem lintegral_log_radial_shell (d : ℕ) (a b : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : EuclideanSpace ℝ (Fin (d+1)) in
      (fun x => ‖x‖) ⁻¹' Icc (Real.exp a) (Real.exp b), F (Real.log ‖x‖)) =
      (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere univ *
        ∫⁻ s in Icc a b, ENNReal.ofReal (Real.exp ((d+1 : ℕ)*s)) * F s := by
  let J := Icc (Real.exp a) (Real.exp b)
  let f := J.indicator (fun r => F (Real.log r))
  have hJ : MeasurableSet J := measurableSet_Icc
  have hpos : J ⊆ Ioi (0 : ℝ) := fun _ hr => (Real.exp_pos a).trans_le hr.1
  calc
    _ = ∫⁻ x : RadialSpace d, f ‖x‖ := by
      rw [← lintegral_indicator (hJ.preimage continuous_norm.measurable)]
      rfl
    _ = _ := by
      rw [lintegral_radial_density d f ((hF.comp Real.measurable_log).indicator hJ)]
      congr 1
      calc
        _ = ∫⁻ r in J, ENNReal.ofReal (r ^ d) * F (Real.log r) := by
          have eqn (r : ℝ) : ENNReal.ofReal (r ^ d) * f r =
              J.indicator (fun z => ENNReal.ofReal (z ^ d) * F (Real.log z)) r :=
            (indicator_mul_right J (fun z => ENNReal.ofReal (z ^ d)) (fun z => F (Real.log z))).symm
          simp_rw [eqn]
          rw [lintegral_indicator hJ, Measure.restrict_restrict hJ, inter_eq_left.mpr hpos]
        _ = _ := by
          rw [show J = Real.exp '' Icc a b from (Real.image_exp_Icc a b).symm,
            lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
              (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt) Real.exp_injective.injOn]
          apply lintegral_congr
          intro s
          simp only [abs_of_pos (Real.exp_pos s), Real.log_exp, Real.exp_nat_mul, pow_succ]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg s), mul_comm (Real.exp s)]

/-- On a fixed-width translated log interval the physical radial mass lies between
the endpoint Jacobians times the unweighted log-coordinate mass. -/
theorem log_radial_shell_bounds (d : ℕ) (a b : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere univ
    let m := ∫⁻ s in Icc a b, F s
    let P := ∫⁻ x : EuclideanSpace ℝ (Fin (d+1)) in
      (fun x => ‖x‖) ⁻¹' Icc (Real.exp a) (Real.exp b), F (Real.log ‖x‖)
    σ * (ENNReal.ofReal (Real.exp ((d+1 : ℕ)*a)) * m) ≤ P ∧
      P ≤ σ * (ENNReal.ofReal (Real.exp ((d+1 : ℕ)*b)) * m) := by
  dsimp only
  rw [lintegral_log_radial_shell d a b F hF]
  have endpoint (s t : ℝ) (hst : s ≤ t) :
      ENNReal.ofReal (Real.exp ((d+1 : ℕ)*s)) ≤ ENNReal.ofReal (Real.exp ((d+1 : ℕ)*t)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (by positivity)))
  constructor
  · gcongr
    rw [← lintegral_const_mul _ hF]
    exact setLIntegral_mono' measurableSet_Icc fun s hs =>
      mul_le_mul_of_nonneg_right (endpoint a s hs.1) zero_le
  · gcongr
    rw [← lintegral_const_mul _ hF]
    exact setLIntegral_mono' measurableSet_Icc fun s hs =>
      mul_le_mul_of_nonneg_right (endpoint s b hs.2) zero_le

/-- After division by exp((d+1)c), the comparison constants are independent of
the shell centre. Applied to F(s) = ‖u(s)‖², these are squared L² estimates. -/
theorem normalized_log_radial_shell_bounds (d : ℕ) (c w : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let n : ℝ := d + 1
    let σ := (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere univ
    let m := ∫⁻ s in Icc (c-w) (c+w), F s
    let P := ENNReal.ofReal (Real.exp (-(n*c))) *
      ∫⁻ x : EuclideanSpace ℝ (Fin (d+1)) in
        (fun x => ‖x‖) ⁻¹' Icc (Real.exp (c-w)) (Real.exp (c+w)), F (Real.log ‖x‖)
    σ * (ENNReal.ofReal (Real.exp (-(n*w))) * m) ≤ P ∧
      P ≤ σ * (ENNReal.ofReal (Real.exp (n*w)) * m) := by
  dsimp only
  obtain ⟨lo, hi⟩ := log_radial_shell_bounds d (c-w) (c+w) F hF
  let k := ENNReal.ofReal (Real.exp (-(((d : ℝ)+1)*c)))
  have factor (v : ℝ) (σ m : ℝ≥0∞) :
      k * (σ * (ENNReal.ofReal (Real.exp (((d+1 : ℕ):ℝ)*(c+v))) * m)) =
      σ * (ENNReal.ofReal (Real.exp (((d : ℝ)+1)*v)) * m) := by
    dsimp [k]
    rw [mul_left_comm _ σ, ← mul_assoc (ENNReal.ofReal (Real.exp (-(((d : ℝ)+1)*c)))),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add]
    push_cast
    ring_nf
  constructor
  · have h := mul_le_mul_of_nonneg_left lo (zero_le : 0 ≤ k)
    rw [sub_eq_add_neg, factor] at h
    simpa only [mul_neg, sub_eq_add_neg, k] using h
  · have h := mul_le_mul_of_nonneg_left hi (zero_le : 0 ≤ k)
    rw [factor] at h
    exact h

end ThermalCrystals.Ground
