import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifference
import ThermalCrystals.Ground.TheoremJFormTransfer
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Chart

/-! # Receiver lift input and transfer to the chosen physical realization -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
attribute [local instance] InnerProductSpace.complexToReal

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- The two kinetic rectangles and the form rectangle on one physical
base. Only the zeroth word needs to agree under evaluation. -/
def TheoremMRectangle (d p : ℕ) (ev : Q →L[ℂ] K) (r s C : ℝ)
    (f : PartialWaveSpace d × Phys → K) : Prop :=
  ∃ (U : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K)
    (V : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → Q),
    TopZeroChartJet (d := d) (p+1) C r s f U ∧
    IsMixedSobolevJet p 3 U ∧ mixedJetNormSq U p 3 ≤ C^2 ∧
    IsMixedSobolevJet p 2 V ∧ mixedJetNormSq V p 2 ≤ C^2 ∧
    (fun z => ev (V [] [] z)) =ᵐ[volume] U [] []

/-- Change realization, shrink the chart, and prove compatibility in
the entire common rectangle by uniqueness. -/
theorem TheoremMRectangle.transfer {P : Type} [NormedAddCommGroup P]
    [InnerProductSpace ℂ P] [CompleteSpace P]
    {d p : ℕ} {r s L C : ℝ} {f : PartialWaveSpace d × Phys → K}
    {ev : Q →L[ℂ] K} (h : TheoremMRectangle d p ev r s C f)
    (lr : L ≤ r) (ls : L ≤ s) (ep : P →L[ℂ] K) (T : Q →L[ℂ] P)
    (eq : ∀ v, ep (T v) = ev v) {D : ℝ} (bd : ∀ v, ‖T v‖ ≤ D * ‖v‖)
    (pd : 0 ≤ D) (pc : 0 ≤ C) {B : ℝ} (cb : C ≤ B) (db : D*C ≤ B) :
    ∃ (U : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K)
      (V : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → P),
      IsMixedSobolevJet (p+1) 2 U ∧ mixedJetNormSq U (p+1) 2 ≤ B^2 ∧
      IsMixedSobolevJet p 3 U ∧ mixedJetNormSq U p 3 ≤ B^2 ∧
      IsMixedSobolevJet p 2 V ∧ mixedJetNormSq V p 2 ≤ B^2 ∧
      (∀ w v, w.length ≤ p → v.length ≤ 2 →
        (fun z => ep (V w v z)) =ᵐ[volume] U w v) ∧
      (∃ profile : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
        U [] [] z = profile (‖z.1‖,z.2)) ∧
      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), z.1 ∈ ball 0 L →
        z.2 ∈ ball 0 L → U [] [] z = f z) := by
  obtain ⟨U,V,⟨ux,cx,rad,base⟩,uy,cy,hv,cv,hit⟩ := h
  let A := T.restrictScalars ℝ
  have na : ‖A‖ ≤ D := A.opNorm_le_bound pd bd
  have sq := pow_le_pow_left₀ pc cb 2
  refine ⟨U, _, ux, cx.trans sq, uy, cy.trans sq, hv.map_clm A, ?_, ?_, rad,
    base.mono fun _ h x y => h (ball_subset_ball lr x) (ball_subset_ball ls y)⟩
  · refine (mixedJetNormSq_map_clm_le hv A).trans ?_
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) na 2) cv
      (mixedJetNormSq_nonneg _ _ _) (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg pd pc) db 2
  · intro w v hw hv'
    have e := topZero_chart_words ((hv.map_clm A).map_clm (ep.restrictScalars ℝ)) ux
      isOpen_univ (by
        rw [Measure.restrict_univ]
        filter_upwards [hit] with z hz
        exact (eq _).trans hz) w v hw (by omega) hv' hv'
    rwa [Measure.restrict_univ] at e

end ThermalCrystals.Ground
