module

public import ThermalCrystals.Ground.LocalTwistGeometry
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The scaled cutoff and the displacements of the local rotations -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation

open Transport

/-- The displacement of the twist is continuous if its angle profile is. -/
theorem twistDisplacement_continuous (ℓ t : ℝ) {f : Phys → ℝ} (hf : Continuous f) :
    Continuous (twistDisplacement ℓ t f) := by
  have hα : Continuous (fun z => (t / ℓ) * f z) := continuous_const.mul hf
  have hc := Real.continuous_cos.comp hα
  have hs := Real.continuous_sin.comp hα
  have hz (i : Fin 3) : Continuous (fun z : Phys => z i) := PiLp.continuous_apply 2 _ i
  have htw : Continuous (localTwist ℓ t f) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hc.mul (hz 0)).sub (hs.mul (hz 1))
    · exact (hs.mul (hz 0)).add (hc.mul (hz 1))
    · exact hz 2
  exact (htw.sub continuous_id).const_smul ℓ

/-- The shift of the centre and the rotated displacement are jointly measurable in the relative
position and the orientation. -/
theorem rotationHaar_rotated_maps_measurable (ℓ t : ℝ) {f : Phys → ℝ} (hf : Continuous f) :
    Measurable (fun p : Phys × RotationGroup => ℓ • rotationAction p.2 p.1) ∧
    Measurable (fun p : Phys × RotationGroup => rotationAction p.2 (twistDisplacement ℓ t f p.1)) := by
  have hAction := rotationHaar_orientationLaw.meas
  have hswap : Measurable (fun p : Phys × RotationGroup => (p.2, p.1)) :=
    measurable_snd.prodMk measurable_fst
  have hdisp : Measurable (fun p : Phys × RotationGroup => (p.2, twistDisplacement ℓ t f p.1)) :=
    measurable_snd.prodMk ((twistDisplacement_continuous ℓ t hf).measurable.comp measurable_fst)
  have hRot : Measurable (fun p : Phys × RotationGroup => rotationAction p.2 p.1) :=
    hAction.comp hswap
  exact ⟨hRot.const_smul ℓ, hAction.comp hdisp⟩

private theorem shifted_weight_support {ψ : Phys → ℝ} {c x s : Phys} {D : ℝ}
    (hD : 0 < D) (hShift : ‖s‖ ≤ D / 4)
    (hψ : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1)
    (h : ψ (D⁻¹ • ((x - s) - c)) ≠ 0) :
    D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2 := by
  have hsupp := scaledCutoff_annulus (ρv := fun _ => (1 : ℝ))
    (x := x - s) (c := c) hD hψ (by simpa using h)
  have hlower : ‖(x - s) - c‖ ≤ ‖x - c‖ + ‖s‖ := by
    rw [show (x - s) - c = (x - c) - s by abel]
    exact norm_sub_le _ _
  have hupper : ‖x - c‖ ≤ ‖(x - s) - c‖ + ‖s‖ := by
    rw [show x - c = ((x - s) - c) + s by abel]
    exact norm_add_le _ _
  constructor <;> linarith [hsupp.1, hsupp.2]

/-- For `D ≥ 1024` the scale `D ^ (4 / 5)` is at most `D / 4`. -/
theorem scaledCutoff_scale_le_quarter {D : ℝ} (hD : 1024 ≤ D) :
    D ^ (4 / 5 : ℝ) ≤ D / 4 := by
  have hD₀ : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 1024).trans hD
  have hfour : (4 : ℝ) ≤ D ^ (1 / 5 : ℝ) := by
    calc
      4 = ((4 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
          show (5 : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ D ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by norm_num [Real.rpow_ofNat]; exact hD) (by norm_num)
  have hProduct : D ^ (4 / 5 : ℝ) * D ^ (1 / 5 : ℝ) = D := by
    rw [← Real.rpow_add (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1024) hD),
      show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num, Real.rpow_one]
  have hle := mul_le_mul_of_nonneg_left hfour (Real.rpow_nonneg hD₀ (4 / 5 : ℝ))
  rw [hProduct] at hle
  linarith

/-- The scaled cutoff is supported in the annulus, and its shifts by at most `ℓ` change it by at
most a constant times `ℓ / D` and only inside the annulus. -/
theorem scaledCutoff_properties (c : Phys) {D : ℝ} (hD : 0 < D)
    (hScale : D ^ (4 / 5 : ℝ) ≤ D / 4)
    (ψ : Phys → ℝ) (hSmooth : ContDiff ℝ 1 ψ)
    (hRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hSupport : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1) :
    let ℓ := D ^ (4 / 5 : ℝ)
    let ψD := fun x : Phys => ψ (D⁻¹ • (x - c))
    let annulus := {x : Phys | D / 4 < ‖x - c‖ ∧ ‖x - c‖ < 3 * D / 2}
    Measurable ψD ∧ (∀ x, 0 ≤ ψD x ∧ ψD x ≤ 1) ∧ (∀ x ∉ annulus, ψD x = 0) ∧
    ∃ Ccut : ℝ, 0 ≤ Ccut ∧
      ∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ ω ∂rotationHaar, ∀ x,
        |ψD (x - ℓ • rotationAction ω z) - ψD x| ≤ Ccut * (ℓ / D) ∧
          (x ∉ annulus → ψD (x - ℓ • rotationAction ω z) = ψD x) := by
  intro ℓ ψD annulus
  have hCompact : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) 1) ?_
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using (hSupport x hx).2.le
  obtain ⟨K, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hCompact hSmooth (by simp)
  have hFrozenSupport (x : Phys) (hx : x ∉ annulus) : ψD x = 0 := by
    by_contra hne
    apply hx
    exact shifted_weight_support (s := 0) hD
      (by simpa using (div_nonneg hD.le (by norm_num : (0 : ℝ) ≤ 4))) hSupport (by simpa using hne)
  have hℓ : 0 ≤ ℓ := (Real.rpow_pos_of_pos hD _).le
  have hTranslate : Measurable (fun x : Phys => x - c) :=
    measurable_id.sub_const c
  have hScaled : Measurable (fun x : Phys => D⁻¹ • (x - c)) :=
    hTranslate.const_smul D⁻¹
  refine ⟨hSmooth.continuous.measurable.comp hScaled,
    (fun x => hRange _), hFrozenSupport, (K : ℝ), K.coe_nonneg, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  refine ae_of_all _ fun ω x => ?_
  let s := ℓ • rotationAction ω z
  have hzNorm : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hs : ‖s‖ ≤ ℓ := by
    rw [show s = ℓ • rotationAction ω z from rfl, norm_smul, Real.norm_of_nonneg hℓ,
      (rotationAction ω).norm_map]
    exact mul_le_of_le_one_right hℓ hzNorm
  constructor
  · change |ψ (D⁻¹ • ((x - s) - c)) - ψ (D⁻¹ • (x - c))| ≤ (K : ℝ) * (ℓ / D)
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ (K : ℝ) * ‖D⁻¹ • ((x - s) - c) - D⁻¹ • (x - c)‖ := hLip.norm_sub_le _ _
      _ = (K : ℝ) * (D⁻¹ * ‖s‖) := by
        rw [← smul_sub, show ((x - s) - c) - (x - c) = -s by abel,
          norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
      _ ≤ (K : ℝ) * (ℓ / D) := by
        rw [div_eq_mul_inv, mul_comm ℓ D⁻¹]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hD.le))
          K.coe_nonneg
  · intro hx
    change ψD (x - s) = ψD x
    rw [hFrozenSupport x hx]
    by_contra hne
    exact hx (shifted_weight_support hD (hs.trans hScale) hSupport hne)

end ThermalCrystals.Ground.AveragedRotation
