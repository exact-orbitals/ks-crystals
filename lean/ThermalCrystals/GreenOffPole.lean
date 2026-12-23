module

public import ThermalCrystals.GreenLocalRepresentative
public import ThermalCrystals.GreenSmearing

/-!
# The periodic Green function away from its pole, uniformly in the supercell

The Green function of the supercell of size `L` differs from `1/|x|` by at most `C/L` near the pole.
The smeared Green function at the origin is therefore bounded uniformly in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Complex Topology
open scoped ContDiff Convolution ENNReal Laplacian
namespace ThermalCrystals

/-- For radii below a quarter of half the shortest period, the Green function of the supercell of
size `L` differs from `1/|x|` by at most `C/L` near the pole. -/
theorem green_off_pole (A : Lattice) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord A (fun i => (n i : ℝ))‖) :
    ∃ C ≥ 0, ∀ (L : ℕ) (hL : 1 ≤ L) (G : Cell → ℝ), IsPeriodicGreen (A.supercell L hL) G →
      ∃ u : Cell → ℝ, u =ᵐ[μcell] G ∧
        ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ δ →
          |(A.supercell L hL).lift u x - greenBareCoulomb x| ≤ C / (L : ℝ) := by
  obtain ⟨n,hn,hmin⟩ := (greenInjectivityRadius_spec A).2.1
  have small : δ < greenInjectivityRadius A / 4 := by
    have hs : 8*δ < ‖greenLatticeVector A n‖ := hsep n hn
    linarith
  obtain ⟨G,hG,_,_⟩ := periodicGreen_exists A
  obtain ⟨_,C,hC,bound⟩ := green_lower_scaled hG hδ small
  refine ⟨C,hC,fun L hL H hH => ?_⟩
  obtain ⟨h,_,near⟩ := bound L hL hH
  exact ⟨h.value,h.ae_eq,near⟩

private theorem greenSmear_origin_pairing {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    {Λ : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell) :
    greenConvolution Λ G (greenPeriodize Λ (greenDoubleSmear η)) 0 =
      ∫ y, greenDoubleSmear η y * Λ.lift G (-y) := by
  let ρ := greenDoubleSmear η
  let g := fun θ : Cell => G (-θ)
  have hg : Integrable g μcell := (Measure.measurePreserving_neg μcell).integrable_comp_of_integrable hG
  have hl := locallyIntegrable_lift_of_cell Λ (hg.smul_measure ENNReal.ofReal_ne_top)
  have hρ := greenDoubleSmear_data hη
  have he := greenPeriodize_pairing Λ (g := g) hρ.hasCompactSupport
    (hl.integrable_smul_left_of_hasCompactSupport hρ.smooth.continuous hρ.hasCompactSupport)
  unfold greenConvolution
  calc
    _ = ∫ θ, greenPeriodize Λ ρ θ • g θ ∂(ENNReal.ofReal Λ.vol • μcell) := by
      simp only [g, zero_sub, smul_eq_mul, mul_comm]
      rfl
    _ = _ := he.trans (integral_congr_ae (Eventually.of_forall fun y => by
      change ρ y * G (-(Λ.lift id y)) = ρ y * G (Λ.lift id (-y))
      rw [lift_id_neg]))

set_option maxHeartbeats 650000 in
private theorem greenSelf_majorant_integrable {a B : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) :
    Integrable (fun y => greenDoubleSmear η y * (greenBareCoulomb y + B)) volume := by
  let ρ := greenDoubleSmear η
  let K : Set Phys := closedBall 0 (2 * a)
  let v := K.indicator greenBareCoulomb
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvi : Integrable v volume := (integrable_indicator_iff hK.measurableSet).mpr
    (greenBareCoulomb_locallyIntegrable.integrableOn_isCompact hK)
  have hvs : Function.support v ⊆ K := by
    intro y hy
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  have hd := greenDoubleSmear_data hη
  have hvρ : Integrable (fun y => v y • ρ y) volume :=
    integrable_smul_of_support_subset hvi hK hvs hd.smooth.continuous
  have h₁ : Integrable (fun y => ρ y * greenBareCoulomb y) volume := by
    apply hvρ.congr
    exact Eventually.of_forall fun y => by
      change K.indicator greenBareCoulomb y * ρ y = ρ y * greenBareCoulomb y
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy, mul_comm]
      · have hz : ρ y = 0 := Function.notMem_support.mp (fun h => hy (ball_subset_closedBall (hd.support_ball h)))
        rw [hz, zero_mul, mul_zero]
  have h₂ : Integrable (fun y => ρ y * B) volume := hd.integrable.mul_const B
  have he : (fun y => ρ y * (greenBareCoulomb y + B)) =
      (fun y => ρ y * greenBareCoulomb y) + (fun y => ρ y * B) := funext fun y => mul_add _ _ _
  change Integrable (fun y => ρ y * (greenBareCoulomb y + B)) volume
  rw [he]
  exact h₁.add h₂

set_option maxHeartbeats 650000 in
private theorem greenSelf_pointwise_majorant {a δ B : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) (haδ : 2 * a ≤ δ) {Λ : Lattice} {G u : Cell → ℝ}
    (hrep : u =ᵐ[μcell] G)
    (hlocal : ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ δ → |Λ.lift u x - greenBareCoulomb x| ≤ B) :
    ∀ᵐ y ∂(volume : Measure Phys),
      ‖greenDoubleSmear η y * Λ.lift G (-y)‖ ≤
        greenDoubleSmear η y * (greenBareCoulomb y + B) := by
  let ρ := greenDoubleSmear η
  have hρ := greenDoubleSmear_data hη
  have hAE := ae_lift_eq_of_ae Λ hrep
  have hneg : ∀ᵐ y : Phys, Λ.lift u (-y) = Λ.lift G (-y) :=
    (Measure.measurePreserving_neg (volume : Measure Phys)).quasiMeasurePreserving.ae_eq_comp hAE
  have hne : ∀ᵐ y : Phys, y ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun y hy => mem_singleton_iff.mpr (Classical.not_not.mp hy))
      (measure_singleton (0 : Phys))
  filter_upwards [hneg, hne] with y hy hy₀
  change ‖ρ y * Λ.lift G (-y)‖ ≤ ρ y * (greenBareCoulomb y + B)
  by_cases hs : y ∈ Function.support ρ
  · have hn := norm_pos_iff.mpr hy₀
    have hr := (mem_ball_zero_iff.mp (hρ.support_ball hs)).le.trans haδ
    have hpos : 0 < ‖-y‖ := by rwa [norm_neg]
    have hrad : ‖-y‖ ≤ δ := by rwa [norm_neg]
    have hb : |Λ.lift G (-y) - greenBareCoulomb y| ≤ B := by
      have he := hlocal (-y) hpos hrad
      simpa only [greenBareCoulomb, norm_neg, hy] using he
    have hv : 0 ≤ greenBareCoulomb y := inv_nonneg.mpr (norm_nonneg y)
    have he : |Λ.lift G (-y)| ≤ greenBareCoulomb y + B := calc
      _ = |(Λ.lift G (-y) - greenBareCoulomb y) + greenBareCoulomb y| :=
        congrArg abs (sub_add_cancel _ _).symm
      _ ≤ |Λ.lift G (-y) - greenBareCoulomb y| + |greenBareCoulomb y| := abs_add_le _ _
      _ ≤ B + greenBareCoulomb y := by
        rw [abs_of_nonneg hv]
        exact add_le_add hb le_rfl
      _ = _ := add_comm _ _
    have hnρ : 0 ≤ ρ y := hρ.nonneg y
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnρ]
    exact mul_le_mul_of_nonneg_left he hnρ
  · simp only [Function.notMem_support.mp hs, zero_mul, norm_zero, le_refl]

/-- The smeared Green function at the origin is bounded uniformly in the supercell. -/
theorem green_self_bounded (A : Lattice)
    {δ a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (hδ : 0 < δ) (hδsep : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      8 * δ < ‖fromCoord A (fun i => (n i : ℝ))‖) (haδ : 2 * a ≤ δ) :
    ∃ C ≥ 0, ∀ (L : ℕ) (hL : 1 ≤ L) (G : Cell → ℝ), IsPeriodicGreen (A.supercell L hL) G →
      |greenConvolution (A.supercell L hL) G
        (greenPeriodize (A.supercell L hL) (greenDoubleSmear η)) 0| ≤ C := by
  obtain ⟨B, hB, hrep⟩ := green_off_pole A hδ hδsep
  let ρ := greenDoubleSmear η
  have hρ := greenDoubleSmear_data hη
  let C := ∫ y, ρ y * (greenBareCoulomb y + B)
  have hC : 0 ≤ C := integral_nonneg (fun y => mul_nonneg (hρ.nonneg y)
    (add_nonneg (inv_nonneg.mpr (norm_nonneg _)) hB))
  refine ⟨C, hC, fun L hL G hG => ?_⟩
  let Λ := A.supercell L hL
  obtain ⟨u, hu, hlocal⟩ := hrep L hL G hG
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hU (x : Phys) (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ δ) :
      |Λ.lift u x - greenBareCoulomb x| ≤ B :=
    (hlocal x hx hx').trans (div_le_self hB hLr)
  let F (y : Phys) := ρ y * Λ.lift G (-y)
  have hbound : ∀ᵐ y ∂(volume : Measure Phys), ‖F y‖ ≤ ρ y * (greenBareCoulomb y + B) :=
    greenSelf_pointwise_majorant hη haδ hu hU
  have hI : Integrable (fun y => ρ y * (greenBareCoulomb y + B)) volume :=
    greenSelf_majorant_integrable hη
  have hpair : greenConvolution Λ G (greenPeriodize Λ ρ) 0 = ∫ y, F y :=
    greenSmear_origin_pairing hη hG.1
  calc
    _ = |∫ y, F y| := congrArg abs hpair
    _ = ‖∫ y, F y‖ := (Real.norm_eq_abs _).symm
    _ ≤ C := norm_integral_le_of_norm_le (f := F) hI hbound

end ThermalCrystals
