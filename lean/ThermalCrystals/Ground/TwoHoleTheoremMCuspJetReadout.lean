import ThermalCrystals.Ground.TwoHoleTheoremMCuspReduction

/-! # Theorem M: read the conjugated distribution on the same M2 jet -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open private compact_test_integrable from ThermalCrystals.Ground.TwoHoleTheoremMCuspReduction

universe u v

local notation "Slice" H:max => Lp H 2 (volume : Measure Phys)

private theorem integral_residual {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (l q s r : α → ℂ) (a b : ℝ)
    (hl : Integrable l μ) (hq : Integrable q μ) (hs : Integrable s μ) (hr : Integrable r μ) :
    (∫ X, a • l X + q X - b • s X - r X ∂μ) =
      a • (∫ X, l X ∂μ) + (∫ X, q X ∂μ) - b • (∫ X, s X ∂μ) - ∫ X, r X ∂μ := by
  let l' : α → ℂ := fun X => a • l X
  let s' : α → ℂ := fun X => b • s X
  have il : Integrable l' μ := hl.smul a
  have is : Integrable s' μ := hs.smul b
  have e1 := integral_sub ((il.add hq).sub is) hr
  have e2 := integral_sub (il.add hq) is
  have e3 := integral_add il hq
  simp only [Pi.sub_apply, Pi.add_apply] at e1 e2 e3
  change (∫ X, l' X + q X - s' X - r X ∂μ) = _
  rw [e1, e2, e3]
  simp only [l', s', integral_smul]

/-- The scalar equation after the actual receiver test is sufficient to
feed the M3 residual. It uses the first and second weak derivatives of
the same M2 kinetic jet. The frozen `−κ²/2` term is placed on the kinetic
side of the residual rather than changing the physical receiver form. -/
theorem twoHoleTheoremM_punctured_residual_of_projected_receiver {d : ℕ} {κ Z : ℝ}
    {ψ : PartialWaveSpace d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport ψ)
    (M : TwoHoleTheoremMGaugeModel d κ Z ψ)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    {Q : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [InnerProductSpace ℝ Q]
    [IsScalarTower ℝ ℂ Q] [CompleteSpace Q]
    (U G : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K)
    (V : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → Q)
    (hU : IsMixedSobolevJet (d + 4) 2 U) (hG : IsMixedSobolevJet (d + 2) 2 G)
    (hV : IsMixedSobolevJet (d + 3) 2 V)
    (A F : Slice K →L[ℝ] ℂ) (B : Slice Q →L[ℝ] ℂ)
    (hbare : (∫ X, (Real.exp (-κ * ‖X‖) *
        (-(1 / 2 : ℝ) * twoHoleTheoremM_delta (M.forward * ψ) X -
          (Z / ‖X‖) * (M.forward * ψ) X)) • F (mixedSlice (U [] []) X)) =
      ∫ X, (Real.exp (-κ * ‖X‖) * (M.forward * ψ) X) •
        (F (mixedSlice (G [] []) X) - A (mixedSlice (U [] []) X) - B (mixedSlice (V [] []) X))) :
    ∫ X, ψ X • twoHoleTheoremM_lifted_test_residual d κ U G V
      (A - (κ ^ 2 / 2 : ℝ) • F) F B X = 0 := by
  let u := fun X => F (mixedSlice (U [] []) X)
  let du := fun i X => F (mixedSlice (U [i] []) X)
  let ddu := fun i X => F (mixedSlice (U [i, i] []) X)
  let rhs := fun X => F (mixedSlice (G [] []) X) -
    A (mixedSlice (U [] []) X) - B (mixedSlice (V [] []) X)
  have hS := (mixed_curry U hU [] (by simp)).1
  have hu : MemLp u 2 volume := F.comp_memLp' (hS.memLp [] (by simp))
  have hd (i : Fin (2 * d + 3)) : MemLp (du i) 2 volume := F.comp_memLp' (hS.memLp [i] (by simp))
  have hdd (i : Fin (2 * d + 3)) : MemLp (ddu i) 2 volume := F.comp_memLp' (hS.memLp [i, i] (by simp))
  have hw : HasHilbertWeakGradientN u du :=
    (hS.weak [] (by simp)).map_clm ((hS.memLp [] (by simp)).locallyIntegrable (by norm_num))
      (fun i => (hS.memLp [i] (by simp)).locallyIntegrable (by norm_num)) F
  have hr : (∫ X, (Real.exp (-κ * ‖X‖) *
        (-(1 / 2 : ℝ) * twoHoleTheoremM_delta (M.forward * ψ) X -
          (Z / ‖X‖) * (M.forward * ψ) X)) • u X) =
      ∫ X, ψ X • rhs X := by
    refine hbare.trans (integral_congr_ae (ae_of_all _ fun X => ?_))
    change (Real.exp (-κ * ‖X‖) * (M.forward * ψ) X) • rhs X = ψ X • rhs X
    by_cases hx : X ∈ tsupport ψ
    · rw [← M.inverse_read _ hx, Pi.mul_apply, ← mul_assoc, M.cancel hx, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have eq := twoHoleTheoremM_cusp_reduced_test hψ hcψ away M hu hw
    (fun i => twoHoleTheoremM_pure_second_test hU (by omega) F i ψ hψ hcψ) hr
  let l := fun X => ψ X • ∑ i, ddu i X
  let q := fun X => ψ X • ∑ i, (κ * unitRadialDrift d X i) • du i X
  let s := fun X => ψ X • u X
  let r := fun X => ψ X • rhs X
  have il (i : Fin (2 * d + 3)) : Integrable (fun X => ψ X • ddu i X) :=
    compact_test_integrable (hdd i) hψ.continuous hcψ
  have iq (i : Fin (2 * d + 3)) :
      Integrable (fun X => (ψ X * (κ * unitRadialDrift d X i)) • du i X) := by
    have h := compact_test_integrable (hd i) (hψ.continuous.mul (M.smooth_drift i).continuous)
      hcψ.mul_right
    refine h.congr (ae_of_all _ fun X => ?_)
    by_cases hx : X ∈ tsupport ψ
    · simp only [Pi.mul_apply, M.drift_read hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have el : (∫ X, l X) = ∑ i, ∫ X, ψ X • ddu i X := by
    simp only [l, Finset.smul_sum]
    exact integral_finsetSum _ (fun i _ => il i)
  have eql : (∫ X, q X) = ∑ i, ∫ X, (ψ X * (κ * unitRadialDrift d X i)) • du i X := by
    simp only [q, Finset.smul_sum, smul_smul]
    exact integral_finsetSum _ (fun i _ => iq i)
  have hL : Integrable l := by
    simpa only [l, Finset.smul_sum] using integrable_finsetSum Finset.univ (fun i _ => il i)
  have hQ : Integrable q := by
    simpa only [q, Finset.smul_sum, smul_smul] using integrable_finsetSum Finset.univ (fun i _ => iq i)
  have hS' : Integrable s := compact_test_integrable hu hψ.continuous hcψ
  have hG' : MemLp (fun X => F (mixedSlice (G [] []) X)) 2 volume :=
    F.comp_memLp' (memLp_mixedSlice (hG.memLp [] [] (by simp) (by simp)))
  have hA' : MemLp (fun X => A (mixedSlice (U [] []) X)) 2 volume :=
    A.comp_memLp' (hS.memLp [] (by simp))
  have hB' : MemLp (fun X => B (mixedSlice (V [] []) X)) 2 volume :=
    B.comp_memLp' (memLp_mixedSlice (hV.memLp [] [] (by simp) (by simp)))
  have hR : Integrable r := compact_test_integrable ((hG'.sub hA').sub hB') hψ.continuous hcψ
  have hp (X : PartialWaveSpace d) :
      ψ X • twoHoleTheoremM_lifted_test_residual d κ U G V
        (A - (κ ^ 2 / 2 : ℝ) • F) F B X =
      -(1 / 2 : ℝ) • l X + q X - (κ ^ 2 / 2 : ℝ) • s X - r X := by
    have hΔ : F ((1 / 2 : ℝ) • ∑ i, mixedSlice (U [i, i] []) X) =
        (1 / 2 : ℝ) • ∑ i, ddu i X := by
      rw [map_smul, map_sum]
    have hD : (κ • ∑ i, unitRadialDrift d X i • du i X) =
        ∑ i, (κ * unitRadialDrift d X i) • du i X := by
      simp only [Finset.smul_sum, smul_smul]
    simp only [twoHoleTheoremM_lifted_test_residual, sub_apply, smul_apply,
      map_add, hΔ]
    change ψ X • ((A (mixedSlice (U [] []) X) - (κ ^ 2 / 2 : ℝ) • u X) +
      B (mixedSlice (V [] []) X) -
      (F (mixedSlice (G [] []) X) + (1 / 2 : ℝ) • (∑ i, ddu i X) -
        κ • ∑ i, unitRadialDrift d X i • du i X)) = _
    rw [hD]
    simp only [l, q, s, r, rhs, smul_add, smul_sub,
      smul_comm (ψ X) (κ ^ 2 / 2 : ℝ), smul_comm (ψ X) (1 / 2 : ℝ), neg_smul]
    abel
  have e := integral_residual l q s r (-(1 / 2 : ℝ)) (κ ^ 2 / 2) hL hQ hS' hR
  rw [el, eql] at e
  exact (integral_congr_ae (ae_of_all _ hp)).trans (e.trans (sub_eq_zero.mpr eq))

end ThermalCrystals.Ground
