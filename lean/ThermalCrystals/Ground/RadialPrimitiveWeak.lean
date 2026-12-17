import ThermalCrystals.Ground.RadialHardy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # A continuous source restores the classical radial flux on the punctured ray -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem continuous_radial_cut {I : Set ℝ} (ho : IsOpen I) {f : ℝ → H}
    (hf : ContinuousOn f I) {χ : ℝ → ℝ} (hχ : Continuous χ) (hs : tsupport χ ⊆ I) :
    Continuous (fun x => χ x • f x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.continuousAt.smul (hf.continuousAt (ho.mem_nhds (hs hx)))
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hx
    have he : (fun t => χ t • f t) =ᶠ[𝓝 x] (fun _ => (0:H)) := by
      filter_upwards [hz] with t ht
      simp [ht]
    exact (continuousAt_congr he).mpr continuousAt_const

/-- The scalar distributional identity for a continuous flux with continuous right hand
side on an open subinterval of the physical ray gives the ordinary derivative there. -/
theorem radialPrimitive_hasDerivAt_of_weak {I : Set ℝ} (ho : IsOpen I) (hpos : I ⊆ Ioi 0)
    {u du : ℝ → H} (hu : ContinuousOn u I) (hdu : ContinuousOn du I)
    (weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
      (∫ t, deriv φ t • u t) = -∫ t, φ t • du t) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt u (du s) s := by
  obtain ⟨r,hr,hrI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hs)
  let χ : ContDiffBump s := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have supp : tsupport χ ⊆ I := by rw [χ.tsupport_eq]; exact hrI
  have hsupp : tsupport (deriv χ) ⊆ I := tsupport_deriv_subset.trans supp
  have smooth : ContDiff ℝ ∞ (⇑χ) := χ.contDiff
  have smd := (contDiff_infty_iff_deriv.mp smooth).2
  let U (t : ℝ) := χ t • u t
  let G (t : ℝ) := deriv χ t • u t + χ t • du t
  have uc : Continuous U := continuous_radial_cut ho hu χ.continuous supp
  have dc := continuous_radial_cut ho hu smd.continuous hsupp
  have sc := continuous_radial_cut ho hdu χ.continuous supp
  have gc : Continuous G := dc.add sc
  let P (t : ℝ) := ∫ x in (0:ℝ)..t, G x
  have pd (t : ℝ) : HasDerivAt P (G t) t := (gc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have pc : Continuous P := continuous_iff_continuousAt.mpr fun t => (pd t).continuousAt
  have dist (φ : ℝ → ℝ) (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      (∫ t, deriv φ t • U t) = -∫ t, φ t • G t := by
    have h := weak (fun t => φ t*χ t) (hf.mul smooth) hc.mul_right
      ((tsupport_mul_subset_right (f := φ) (g := χ)).trans supp)
    have dφ := (contDiff_infty_iff_deriv.mp hf).2
    have il : Integrable (fun t => deriv φ t • U t) :=
      (dφ.continuous.smul uc).integrable_of_hasCompactSupport hc.deriv.smul_right
    have im : Integrable (fun t => φ t • (deriv χ t • u t)) :=
      (hf.continuous.smul dc).integrable_of_hasCompactSupport hc.smul_right
    have ir : Integrable (fun t => φ t • (χ t • du t)) :=
      (hf.continuous.smul sc).integrable_of_hasCompactSupport hc.smul_right
    have eqn (t : ℝ) : deriv (fun x => φ x*χ x) t • u t =
        deriv φ t • U t + φ t • (deriv χ t • u t) := by
      simp only [deriv_fun_mul ((hf.differentiable (by simp)) t) ((smooth.differentiable (by simp)) t),
        add_smul, U,smul_smul]
    simp only [eqn,integral_add il im, mul_smul] at h
    simp only [G, smul_add, integral_add im ir]
    rw [eq_neg_iff_add_eq_zero, ← add_assoc, h, neg_add_cancel]
  obtain ⟨c,ce⟩ := ae_eq_const_of_weakDeriv_zero
    ((uc.sub pc).locallyIntegrable (μ := volume.restrict (Ioi 0))) (fun φ hf hc _ => by
      have dφ := (contDiff_infty_iff_deriv.mp hf).2
      have il : Integrable (fun t => deriv φ t • U t) :=
        (dφ.continuous.smul uc).integrable_of_hasCompactSupport hc.deriv.smul_right
      have ip : Integrable (fun t => deriv φ t • P t) :=
        (dφ.continuous.smul pc).integrable_of_hasCompactSupport hc.deriv.smul_right
      have ibp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
        (L := ContinuousLinearMap.lsmul ℝ ℝ (E := H))
        (fun t _ => ((hf.differentiable (by simp)) t).hasDerivAt)
        (fun t _ => pd t)
        ((hf.continuous.smul gc).integrable_of_hasCompactSupport hc.smul_right) ip
        ((hf.continuous.smul pc).integrable_of_hasCompactSupport hc.smul_right)
      change (∫ t, φ t • G t) = -∫ t, deriv φ t • P t at ibp
      change (∫ t, deriv φ t • (U t - P t)) = 0
      simp_rw [smul_sub]
      rw [integral_sub il ip,dist φ hf hc,ibp,neg_neg,sub_self])
  have eqn : EqOn (fun t => U t - P t) (fun _ => c) (Ioi 0) :=
    Measure.eqOn_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).mpr ce)
      (uc.sub pc).continuousOn continuousOn_const (by simp [isOpen_Ioi.interior_eq])
  have near := χ.eventuallyEq_one
  have ue : u =ᶠ[𝓝 s] (fun t => P t + c) := by
    filter_upwards [isOpen_Ioi.mem_nhds (hpos hs),near] with t ht htχ
    have ev := eqn ht
    change χ t • u t - P t = c at ev
    rw [show χ t = 1 from htχ,one_smul,sub_eq_iff_eq_add] at ev
    simpa only [add_comm] using ev
  have ds : deriv χ s = 0 := by simpa using near.deriv_eq
  have gval : G s = du s := by simp [G, ds, show χ s = 1 from near.eq_of_nhds]
  rw [← gval]
  exact ((pd s).add_const c).congr_of_eventuallyEq ue

end ThermalCrystals.Ground
