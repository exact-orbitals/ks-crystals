import ThermalCrystals.Ground.SelectionTools
import ThermalCrystals.Ground.OneHoleGlueAdapter
import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.FieldWeightedJetMaskAndEval

/-! A continuous representative of a selected one-hole trace near a nucleus. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open Transport PhysicalBoundary

/-- Single selection and a bounded linear map agree locally with the mapped
Fourier series. No point evaluation is performed on the L² class. -/
theorem selA_nuclearPoint (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r : ℝ} (hr : 0 < r) (R : Phys) (z : ColumnSpace S n)
    (A : ColumnSpace' S m →L[ℂ] ColumnSpace' S m) (hfc : ChartFits S r)
    (hsum : Summable fun k => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr R θ : ℂ) • singleSelection S hn z θ) k‖)
    {b : ℝ} (hb : b ≤ 3 * r / 2) (hfit : ‖toCoordCLM S‖ * b < 1 / 2) (ζ : ℝ) :
    let u := fun y : Phys => A (spectatorPointValue (UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr R θ : ℂ) • singleSelection S hn z θ))
      (cellPoint S (R + y)))
    ((fun y : Phys => selA S hn A z (cellPoint S (R + y))) =ᵐ[volume.restrict (ball 0 b)] u) ∧
    ContinuousOn (fun y => Real.exp (ζ * ‖y‖) • u y) (ball 0 b) ∧ Continuous u := by
  intro u
  have hc : Continuous u :=
    A.continuous.comp ((continuous_spectatorPointValue_of_summable _ hsum).comp
      ((continuous_cellPoint_phys S).comp (continuous_const.add continuous_id)))
  refine ⟨?_, ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).smul
    hc).continuousOn, hc⟩
  let χ := s3aNuclearCutoff S hr R
  let G := fun θ : Cell => (χ θ : ℂ) • singleSelection S hn z θ
  have hi : MemLp G 2 (cellMeasure S) := by
    have hsel := memLp_singleSelection S hn z
    refine hsel.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp
        (measurable_s3aNuclearCutoff S hr R)).aestronglyMeasurable).smul
        hsel.aestronglyMeasurable) ?_
    filter_upwards with θ
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_s3aNuclearCutoff_le_one S hr R θ)
  have hae := FieldWeightedJets.ae_eq_spectatorPointValue_of_injective_map
    (ContinuousLinearMap.id ℂ (ColumnSpace' S m)) Function.injective_id S hi hsum
  have hcell := ae_restrict_of_ae_restrict_of_subset (ball_subset_chartDisp S R hfit)
    (ae_chartDisp_of_ae S (R := R) (hae.and (selA_coe S hn A z)))
  filter_upwards [hcell, ae_restrict_mem measurableSet_ball] with y hy hyb
  obtain ⟨hG,hsel⟩ := hy
  have hχ : χ (cellPoint S (R + y)) = 1 :=
    s3aNuclearCutoff_cellPoint_of_mem_closedBall S hr R hfc (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hyb).le.trans hb)
  change _ = A (spectatorPointValue (FieldWeightedJets.cellFourierCoeff G) (cellPoint S (R + y)))
  rw [← hG]
  change _ = A ((χ (cellPoint S (R + y)) : ℂ) • singleSelection S hn z (cellPoint S (R + y)))
  rw [hχ, Complex.ofReal_one, one_smul, hsel]

/-- The original nuclear bound implies the absolute summability used above
for every spectator count witness, component and site. -/
theorem selected_summable_of_nuclear (h4 : oneHole_nuclear_chart_regularity_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ Z σ r : ℝ}
    (hc : OneHoleCentre M c ρ Z) (hσ : 0 < σ) (hr : 0 < r)
    (hρ : 2 * r ≤ ρ) (hcut : 2 * r ≤ oneHolePhysRadius Λ σ) (d : ℕ) :
    ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
      {m : ℕ} (hn : spectators M l = m + 1) (i : Fin (2*d+1))
      (p : (_ : M.Site) × (Fin 3 → ℤ)),
      let S := Λ.supercell l hl
      let z := oneHoleMaskedTrace E c Z σ d i
      Summable fun k => ‖UnitAddTorus.mFourierCoeff
        (fun θ => (s3aNuclearCutoff S hr (crystalNucleus M p) θ : ℂ) •
          singleSelection S hn z θ) k‖ := by
  obtain ⟨_, L, _, h⟩ := h4 M c ρ Z σ r hc hσ hr hρ hcut d
  refine ⟨L, ?_⟩
  intro l hl late E m hn i p S z
  have hm : m = spectators M l - 1 := by omega
  subst m
  have weighted := (summable_columnSpectatorCoeff_iff_s3aCutoff S hn hr (7/4)
    (crystalNucleus M p) z).mp (h l hl late E hn i p).1
  exact summable_spectator_coefficient_norm (by norm_num : (3 : ℝ) / 2 < 7 / 4) _
    ((summable_physicalFourierWeight_iff S (7 / 4) _).mp weighted)

end ThermalCrystals.Ground
