module

public import ThermalCrystals.Ground.SecondNucleusSelection
public import ThermalCrystals.Ground.OneHoleSelectedSpectatorRegularity
public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.Ground.CellFourierSeries
public import ThermalCrystals.Ground.NuclearChartRegularity

/-! # The continuous representative of the masked trace near a nucleus -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open Transport Interacting

/-- Near a nucleus, choosing one spectator as the second tag and applying a bounded operator gives
almost everywhere the sum of a Fourier series, which is continuous. -/
theorem selected_eq_fourier_sum_near_nucleus (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r : ℝ} (hr : 0 < r) (R : Phys) (z : ColumnSpace S n)
    (A : ColumnSpace' S m →L[ℂ] ColumnSpace' S m) (hfc : ChartFits S r)
    (hsum : Summable fun k => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (nuclearChartCutoff S hr R θ : ℂ) • holdOneMoreL2 S hn z θ) k‖)
    {b : ℝ} (hb : b ≤ 3 * r / 2) (hfit : ‖toCoordCLM S‖ * b < 1 / 2) (ζ : ℝ) :
    let u := fun y : Phys => A (spectatorPointValue (UnitAddTorus.mFourierCoeff
      (fun θ => (nuclearChartCutoff S hr R θ : ℂ) • holdOneMoreL2 S hn z θ))
      (reducePosition S (R + y)))
    ((fun y : Phys => selectionMap S hn A z (reducePosition S (R + y))) =ᵐ[volume.restrict (ball 0 b)] u) ∧
    ContinuousOn (fun y => Real.exp (ζ * ‖y‖) • u y) (ball 0 b) ∧ Continuous u := by
  intro u
  have hc : Continuous u :=
    A.continuous.comp ((continuous_spectatorPointValue_of_summable _ hsum).comp
      ((continuous_reducePosition S).comp (continuous_const.add continuous_id)))
  refine ⟨?_, ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).smul
    hc).continuousOn, hc⟩
  let χ := nuclearChartCutoff S hr R
  let G := fun θ : Cell => (χ θ : ℂ) • holdOneMoreL2 S hn z θ
  have hi : MemLp G 2 (cellMeasure S) := by
    have hsel := memLp_holdOneMoreL2 S hn z
    refine hsel.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp
        (measurable_nuclearChartCutoff S hr R)).aestronglyMeasurable).smul
        hsel.aestronglyMeasurable) ?_
    filter_upwards with θ
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_nuclearChartCutoff_le_one S hr R θ)
  have hae := FieldWeightedJets.ae_eq_spectatorPointValue_of_injective_map
    (ContinuousLinearMap.id ℂ (ColumnSpace' S m)) Function.injective_id S hi hsum
  have hcell := ae_restrict_of_ae_restrict_of_subset (ball_subset_chartDisp S R hfit)
    (ae_chartDisp_of_ae S (R := R) (hae.and (selectionMap_coe S hn A z)))
  filter_upwards [hcell, ae_restrict_mem measurableSet_ball] with y hy hyb
  obtain ⟨hG,hsel⟩ := hy
  have hχ : χ (reducePosition S (R + y)) = 1 :=
    nuclearChartCutoff_reducePosition_of_mem_closedBall S hr R hfc (by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp hyb).le.trans hb)
  change _ = A (spectatorPointValue (FieldWeightedJets.cellFourierCoeff G) (reducePosition S (R + y)))
  rw [← hG]
  change _ = A ((χ (reducePosition S (R + y)) : ℂ) • holdOneMoreL2 S hn z (reducePosition S (R + y)))
  rw [hχ, Complex.ofReal_one, one_smul, hsel]

/-- The Fourier coefficients of the masked trace near a nucleus are absolutely summable, for every
component and every nucleus. -/
theorem summable_maskedTrace_coeff_near_nucleus
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ Z σ r : ℝ}
    (hc : OneHoleCentre M c ρ Z) (hσ : 0 < σ) (hr : 0 < r)
    (hρ : 2 * r ≤ ρ) (hcut : 2 * r ≤ oneHolePhysRadius Λ σ) (d : ℕ) :
    ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
      {m : ℕ} (hn : spectators M l = m + 1) (i : Fin (2*d+1))
      (p : (_ : M.Site) × (Fin 3 → ℤ)),
      let S := Λ.supercell l hl
      let z := oneHoleMaskedTrace E c Z σ d i
      Summable fun k => ‖UnitAddTorus.mFourierCoeff
        (fun θ => (nuclearChartCutoff S hr (crystalNucleus M p) θ : ℂ) •
          holdOneMoreL2 S hn z θ) k‖ := by
  obtain ⟨_, L, _, h⟩ := maskedTrace_regular_near_nucleus M c ρ Z σ r hc hσ hr hρ hcut d
  refine ⟨L, ?_⟩
  intro l hl late E m hn i p S z
  have hm : m = spectators M l - 1 := by omega
  subst m
  have weighted := (summable_columnSpectatorCoeff_iff_nuclearChartCutoff S hn hr (7/4)
    (crystalNucleus M p) z).mp (h l hl late E hn i p).1
  exact summable_spectator_coefficient_norm (by norm_num : (3 : ℝ) / 2 < 7 / 4) _
    ((summable_supercellFourierWeight_iff S (7 / 4) _).mp weighted)

end ThermalCrystals.Ground
