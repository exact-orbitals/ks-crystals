module

public import ThermalCrystals.Ground.AnnulusOrbitalKinetic
public import ThermalCrystals.Ground.ShellExcision

/-! # Normalized radial orbitals on annuli

An annulus of half-width `w` carries a normalized smooth radial orbital with kinetic energy at most
`C / w²`. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open Interacting Spectator ShellExcision

/-- The closed spherical shell of radius `s` and half-width `d` about the origin. -/
private def radialBand (s d : ℝ) : Set Phys := {x | |‖x‖ - s| ≤ d}

private theorem band_closed (s d : ℝ) : IsClosed (radialBand s d) :=
  isClosed_le (continuous_norm.sub continuous_const).abs continuous_const

private theorem band_volume {s d : ℝ} (hd : 0 ≤ d) (hs : d ≤ s) :
    volume.real (radialBand s d) =
      ((s+d)^3 - (s-d)^3) * (Real.pi * 4 / 3) := by
  have setEq : radialBand s d = closedBall 0 (s+d) \ ball 0 (s-d) := by
    ext x
    change |‖x‖-s| ≤ d ↔ x ∈ closedBall 0 (s+d) ∧ x ∉ ball 0 (s-d)
    rw [mem_closedBall_zero_iff, mem_ball_zero_iff, abs_le, not_lt]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have vo (r : ℝ) (hr : 0 ≤ r) : volume.real (ball (0 : Phys) r) =
      r^3 * (Real.pi * 4 / 3) := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  rw [setEq, measureReal_sdiff ((ball_subset_ball (by linarith : s-d ≤ s+d)).trans
    ball_subset_closedBall) measurableSet_ball ((isCompact_closedBall (0 : Phys) (s+d)).measure_lt_top.ne), Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
    vo _ (by linarith), vo _ (by linarith)]
  ring

private theorem band_ratio {s w : ℝ} (hw : 0 < w) (hs : 2*w ≤ s) :
    0 < volume.real (radialBand s (w/4)) ∧
      volume.real (radialBand s (w/2)) ≤ 8 * volume.real (radialBand s (w/4)) := by
  rw [band_volume (by positivity : 0 ≤ w/4) (by linarith),
      band_volume (by positivity : 0 ≤ w/2) (by linarith)]
  constructor
  · have diff : (s+w/4)^3 - (s-w/4)^3 = 6*s^2*(w/4) + 2*(w/4)^3 := by ring
    rw [diff]; positivity
  · calc
      _ ≤ (8*((s+w/4)^3-(s-w/4)^3)) * (Real.pi*4/3) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg (sq_nonneg s) hw.le]
      _ = _ := by ring

private theorem integrable_sq {u : Phys → ℝ} (hc : Continuous u) (cs : HasCompactSupport u) :
    Integrable (fun x => u x^2) volume :=
  (show Continuous (fun x => u x^2) from hc.pow 2).integrable_of_hasCompactSupport
    (show HasCompactSupport ((fun t : ℝ => t^2) ∘ u) from cs.comp_left (by norm_num))

/-- **A normalized radial orbital on an annulus.** The orbital and its kinetic operator vanish
outside the annulus of radius `s` and half-width `w / 2` about `z`, and its kinetic energy is at
most `C / w ^ 2`, with one constant for every annulus, supercell, centre and spin. -/
theorem exists_annulusOrbital :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s w b : ℝ}, 0 < w → 2*w ≤ s → s+w/2 < b →
      ∀ (S : Lattice), b < greenInjectivityRadius S → ∀ (z : Cell) (spin : Fin 2),
      ∃ (ρ : Phys → ℝ) (f : OneMode S) (H : sectorMemH2 S (oneElectron S f)),
        IsRadialOrbital S z b ρ f ∧ ‖f‖ = 1 ∧
        (∀ᵐ p ∂spaceSpinMeasure S, p ∉ annulusOrbitalCell S z spin {v | |‖v‖-s| ≤ w/2} → f p = 0) ∧
        (∀ᵐ p ∂spaceSpinMeasure S, p ∉ annulusOrbitalCell S z spin {v | |‖v‖-s| ≤ w/2} →
          kineticOrbital S f H p = 0) ∧ (inner ℂ f (kineticOrbital S f H)).re ≤ C / w^2 := by
  obtain ⟨B, hB, grad⟩ := annulusBump_gradient
  refine ⟨48*B^2, by positivity, ?_⟩
  intro s w b hw hs hb S fit z spin
  let u := annulusBump 0 s (w/2)
  let A := radialBand s (w/2)
  let P := radialBand s (w/4)
  have hw' := half_pos hw
  have sm : ContDiff ℝ ∞ u := annulusBump_smooth 0 hw' (by linarith)
  have inside : A ⊆ ball 0 b := by
    intro x hx
    change |‖x‖-s| ≤ w/2 at hx
    exact mem_ball_zero_iff.mpr (by linarith [(abs_le.mp hx).2])
  have us : Function.support u ⊆ A := by
    intro x h
    by_contra off
    exact h (annulusBump_zero 0 hw' (by
      simpa only [sub_zero] using (not_le.mp (show ¬ |‖x‖-s| ≤ w/2 from off)).le))
  have cp : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Phys) b) (us.trans (inside.trans ball_subset_closedBall))
  have sqi : Integrable (fun x => u x^2) volume :=
    integrable_sq sm.continuous cp
  let N := ∫ x, u x^2
  have low : volume.real P ≤ N := by
    have eq : ∫ x in P, u x^2 = volume.real P := by
      rw [show (∫ x in P, u x^2) = ∫ _ : Phys in P, (1 : ℝ) from ?_, setIntegral_const]
      · simp
      · apply setIntegral_congr_fun (band_closed _ _).measurableSet
        intro x hx
        have ux : u x = 1 := annulusBump_core 0 hw' (by
          rw [sub_zero]; linarith only [show |‖x‖-s| ≤ w/4 from hx])
        simp [ux]
    exact eq.ge.trans (integral_mono_measure Measure.restrict_le_self (.of_forall fun x => sq_nonneg _) sqi)
  obtain ⟨vp, ratio⟩ := band_ratio hw hs
  have pos : 0 < N := vp.trans_le low
  let k := (Real.sqrt N)⁻¹
  have kn : 0 ≤ k := by dsimp [k]; positivity
  have ku : k^2 * N = 1 := by
    rw [show k^2 = N⁻¹ by simp [k, inv_pow, Real.sq_sqrt pos.le], inv_mul_cancel₀ pos.ne']
  let ψ := fun x => k * u x
  have smooth : ContDiff ℝ ∞ ψ := contDiff_const.mul sm
  have radial : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ x = ψ y := by
    intro x y e
    simp [ψ, u, annulusBump, e]
  have supp : Function.support ψ ⊆ A := fun x hx => us fun h => hx (by simp [ψ,h])
  have unit : (∫ x, ψ x^2) = 1 := by
    simp only [ψ, mul_pow, integral_const_mul]; exact ku
  obtain ⟨f, H, radial', norm, fc, Kc, energy⟩ := annulusOrbital_of_profile (by linarith)
    (band_closed _ _) inside smooth radial supp unit S fit spin z
  refine ⟨_, f, H, radial', norm, fc, Kc, ?_⟩
  let D j := cutoffPartial ψ j
  have bound (j : Fin 3) : (∫ x, (D j x)^2) ≤ (32*B^2)/w^2 := by
    have cp' : HasCompactSupport ψ := cp.mul_left
    have sm' : Continuous (D j) := ((smooth.fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiff_const (c := EuclideanSpace.single j (1 : ℝ)))).continuous
    have ij : Integrable (fun x => (D j x)^2) volume := integrable_sq sm' (cp'.fderiv_apply ℝ (EuclideanSpace.single j 1))
    have ds : Function.support (D j) ⊆ A := (subset_tsupport _).trans
      ((tsupport_fderiv_apply_subset (f := ψ) ℝ _).trans (closure_minimal supp (band_closed _ _)))
    have finite : volume A ≠ ⊤ := measure_ne_top_of_subset (inside.trans ball_subset_closedBall)
      (isCompact_closedBall (0 : Phys) b).measure_lt_top.ne
    have bd (x : Phys) : |D j x| ≤ k * (2*B/w) := by
      have raw := grad 0 hw' (by linarith : w/2 < s) x j
      change |w/2 * cutoffPartial u j x| ≤ B at raw
      have scaled : |cutoffPartial u j x| ≤ 2*B/w := by
        rw [abs_mul, abs_of_pos hw'] at raw
        apply (le_div_iff₀ hw).mpr
        linarith
      have der : D j x = k * cutoffPartial u j x := by
        change fderiv ℝ ψ x _ = _
        rw [show ψ = fun q => k * u q from rfl, fderiv_const_mul (sm.differentiable (by simp) x) k]
        rfl
      rw [der, abs_mul, abs_of_nonneg kn]
      exact mul_le_mul_of_nonneg_left scaled kn
    calc
      _ = ∫ x in A, (D j x)^2 := (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x off => by
          have zero : D j x = 0 := by_contra fun ne => off (ds ne)
          simp [zero]).symm
      _ ≤ ∫ _ : Phys in A, (k*(2*B/w))^2 := setIntegral_mono_on ij.integrableOn
        (integrableOn_const finite) (band_closed _ _).measurableSet fun x _ =>
          (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (bd x) |>.trans_eq' (sq_abs _)
      _ = (k^2 * volume.real A) * (2*B/w)^2 := by rw [setIntegral_const, smul_eq_mul]; ring
      _ ≤ 8 * (2*B/w)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have h := mul_le_mul_of_nonneg_left (ratio.trans (mul_le_mul_of_nonneg_left low (by norm_num))) (sq_nonneg k)
        calc _ ≤ k^2 * (8*N) := h
             _ = 8 := by linear_combination 8 * ku
      _ = _ := by ring
  rw [energy]
  calc
    _ ≤ (1/2 : ℝ) * ∑ _j : Fin 3, 32*B^2/w^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => bound j) (by norm_num)
    _ = 48*B^2/w^2 := by simp; ring

end ThermalCrystals.Ground
