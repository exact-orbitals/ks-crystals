import ThermalCrystals.Ground.OneHoleP4Mixture
import ThermalCrystals.Ground.MovingSmearFieldDiv

/-! # Physical cutoff and smeared electronic occupation -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic Transport FieldWeightedJets
open private physPartial_smooth physPartial_const_outside from ThermalCrystals.Ground.FieldWeightedJetMaskAndEval
open private periodizedSmear_eq_chart smearedCharge_electronCharges from ThermalCrystals.Ground.MovingSmearFieldDiv
open private cellPoint_sub_eq from ThermalCrystals.Ground.FieldWeightedJetUniqueTag

/-- A compact radial Cartesian cutoff whose periodization is one on
the entire physical smear support. -/
theorem oneHole_p4_patch_cutoff {b : ℝ} (hb : 0 < b) :
    ∃ B ≥ (0 : ℝ), ∀ (S : Lattice) (z : Phys) {R : ℝ}, 2*b ≤ R →
      ChartFits S (2*b) →
      ∃ χ : P4PatchCutoff S z (2*b) R B,
        ∀ θ, χ.cutoff θ = scaledCountBump b (chartPoint S z θ - z) := by
  let f := scaledCountBump b
  let r := 5*b/4
  have ht : 0 < 2*b := by positivity
  have hrt : r ≤ 2*b := by dsimp [r]; linarith
  have hf := scaledCountBump_smooth b
  have hzero (u : Phys) (hu : r ≤ ‖u‖) : f u = 0 := scaledCountBump_zero_of_ge hb hu
  have hd0 (j : Fin 3) := physPartial_const_outside j hf hzero
  let D (u : Phys) := ∑ j : Fin 3, (physPartial j f u)^2
  have hDc : Continuous D := continuous_finsetSum _ fun j _ =>
    (physPartial_smooth j hf).continuous.pow 2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:Phys) r).exists_bound_of_continuousOn hDc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun S z R hR hfit => ?_⟩
  let χ (θ : Cell) := f (chartPoint S z θ - z)
  have hχle (θ : Cell) : χ θ ^ 2 ≤ 1 := by
    have h := scaledCountBump_mem_Icc b (chartPoint S z θ-z)
    exact (pow_le_pow_left₀ h.1 h.2 2).trans (by norm_num)
  have hnone {s : ℝ} (θ : Cell) (h : θ ∉ radialCoreBall S z s) :
      s < ‖chartPoint S z θ - z‖ := by
    apply lt_of_not_ge
    intro hnorm
    exact h ⟨chartPoint S z θ, by simpa [mem_closedBall, dist_eq_norm] using hnorm,
      cellPoint_chartPoint S z θ⟩
  have hχsmooth : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hev := chartPoint_lift_eventuallyEq ht hrt hfit z hzero x
    exact ((hf.of_le (by simp)).comp (contDiff_const.add (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev
  refine ⟨⟨χ, hχsmooth, fun θ hθ => hzero _ (hrt.trans (hnone θ hθ).le), ?_, ?_, ?_⟩,
    fun _ => rfl⟩
  · let O := {y : Phys | r < ‖y-z‖} ∩ {y : Phys | ‖y-z‖ < 4*b}
    have hcont : Continuous (fun y : Phys => ‖y-z‖) := (continuous_id.sub continuous_const).norm
    refine ⟨b/2, by positivity, O,
      (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const), ?_, ?_⟩
    · intro y hy hz
      change r < ‖y-z‖ ∧ ‖y-z‖ < 4*b
      dsimp only [r]
      constructor <;> linarith
    · intro y hy
      change r < ‖y-z‖ ∧ ‖y-z‖ < 4*b at hy
      have h := chartPoint_cellPoint_of_le_two_mul hfit (show ‖y-z‖ ≤ 2*(2*b) by linarith [hy.2])
      change f (chartPoint S z (cellPoint S y) - z) = 0
      rw [h]
      exact hzero _ hy.1.le
  · intro θ
    by_cases hθ : θ ∈ radialCoreBall S z R
    · simpa [hθ] using hχle θ
    · simp [hθ, show χ θ = 0 from hzero _ ((hrt.trans hR).trans (hnone θ hθ).le)]
  · intro x
    let u := chartPoint S z (cellPoint S x) - z
    have hev := chartPoint_lift_eventuallyEq ht hrt hfit z hzero x
    have hd (j : Fin 3) :
        fderiv ℝ (fun y : Phys => χ (greenProjection S y)) x (EuclideanSpace.single j 1) =
          physPartial j f u := by
      have htrans : HasFDerivAt (fun y : Phys => u + (y-x)) (ContinuousLinearMap.id ℝ Phys) x :=
        ((hasFDerivAt_id x).sub_const x).const_add u
      have hv : HasFDerivAt f (fderiv ℝ f u) (u + (x-x)) := by
        simpa only [sub_self, add_zero] using (hf.differentiable (by simp) u).hasFDerivAt
      have hlift : HasFDerivAt (fun y : Phys => f (u + (y-x))) (fderiv ℝ f u) x := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hv.comp x htrans
      have hr := hlift.congr_of_eventuallyEq hev
      change (fderiv ℝ (fun y => f (chartPoint S z (cellPoint S y) - z)) x)
        (EuclideanSpace.single j 1) = _
      rw [hr.fderiv]
      rfl
    simp only [hd]
    change D u ≤ max B 0 * (radialCoreBall S z R).indicator (fun _ => (1 : ℝ)) (cellPoint S x)
    have hdb : D u ≤ max B 0 := by
      by_cases hu : ‖u‖ ≤ r
      · exact ((Real.le_norm_self (D u)).trans
          (hB u (by simpa [mem_closedBall] using hu))).trans (le_max_left _ _)
      · have hz (j : Fin 3) : physPartial j f u = 0 := hd0 j u (le_of_not_ge hu)
        simp only [D, hz, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero, le_max_right]
    by_cases hx : cellPoint S x ∈ radialCoreBall S z R
    · simpa [hx] using hdb
    · have hz (j : Fin 3) : physPartial j f u = 0 :=
        hd0 j u ((hrt.trans hR).trans (hnone (cellPoint S x) hx).le)
      simp [D, hz, hx]

/-- Positive electronic number density. The signed electronic charge
entering the centered Poisson equation is its negative. -/
def p4ElectronDensity (S : Lattice) (η : NeutralSmear) {N : ℕ} (z : Phys)
    (q : SectorConfig N) : ℝ :=
  ∑ i, periodizedSmear S η.profile (greenProjection S z - (q i).1)

theorem p4_electron_density_neg_charge (S : Lattice) (η : NeutralSmear) {N : ℕ}
    (z : Phys) (q : SectorConfig N) :
    smearedCharge S η (electronCharges q) (greenProjection S z) = -p4ElectronDensity S η z q :=
  smearedCharge_electronCharges S η q (greenProjection S z)

private theorem p4_smear_read (S : Lattice) (η : NeutralSmear) {b : ℝ}
    (hη : GreenSmear b η.profile) (hfit : ChartFits S (2*b)) (z : Phys) (θ : Cell) :
    periodizedSmear S η.profile (greenProjection S z - θ) =
      η.profile (chartPoint S z θ - z) := by
  have hb : 0 < b := hη.radius_pos
  have hmem : chartPoint S z θ - z ∈ hardyChartRegion S (centredChart S 0) := by
    have h := (mem_chartRegion_iff S z (chartPoint S z θ)).mp (chartPoint_mem_chartRegion S z θ)
    rw [mem_chartRegion_iff]
    simpa using h
  have he : θ - cellPoint S z = cellPoint S (chartPoint S z θ - z) := by
    rw [cellPoint_sub_eq, cellPoint_chartPoint]
  change periodizedSmear S η.profile (cellPoint S z - θ) = _
  rw [← neg_sub, periodizedSmear_neg_of_even S η.even, he,
    periodizedSmear_eq_chart hη hfit (by linarith), chartPoint_cellPoint_of_mem S 0 hmem]

/-- The local occupation cutoff dominates the true smeared electronic
density by a single profile-dependent constant, uniform in the cell. -/
theorem oneHole_p4_density_le_occupation (η : NeutralSmear) {b : ℝ}
    (hη : GreenSmear b η.profile) :
    ∃ P ≥ (0 : ℝ), ∀ (S : Lattice) (z : Phys), ChartFits S (2*b) →
      ∀ {N : ℕ} (q : SectorConfig N),
        0 ≤ p4ElectronDensity S η z q ∧
        p4ElectronDensity S η z q ≤
          P * ∑ i, (scaledCountBump b (chartPoint S z (q i).1 - z))^2 := by
  obtain ⟨P, hP⟩ := (isCompact_closedBall (0:Phys) b).exists_bound_of_continuousOn
    η.smooth.continuous.continuousOn
  refine ⟨max P 0, le_max_right _ _, fun S z hfit N q => ?_⟩
  unfold p4ElectronDensity
  simp_rw [p4_smear_read S η hη hfit z]
  refine ⟨Finset.sum_nonneg fun i _ => η.nonneg _, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let u := chartPoint S z (q i).1 - z
  by_cases h : ‖u‖ ≤ b
  · rw [scaledCountBump_one_of_le hη.radius_pos h, one_pow, mul_one]
    exact ((Real.le_norm_self _).trans (hP u (by simpa [mem_closedBall] using h))).trans (le_max_left _ _)
  · have hz : η.profile u = 0 := Function.notMem_support.mp fun hu =>
      h ((by simpa [mem_ball] using hη.support_ball hu : ‖u‖ < b).le)
    rw [hz]
    positivity

end ThermalCrystals.Ground
