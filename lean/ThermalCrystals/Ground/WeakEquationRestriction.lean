module

public import ThermalCrystals.Ground.RealClamp
public import ThermalCrystals.Ground.NormingExteriorForm
public import ThermalCrystals.Ground.ExteriorFormDisplacement

/-!
# Restriction of the weak equation and point values of the column

The weak Poisson equation restricts to smaller open sets. The point values of a jet depend only on
the values of the function almost everywhere, and they commute with continuous linear maps.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open AxisBootstrap Interacting Transport

/-- The weak equation restricts to a smaller measurable set. -/
theorem WeakPoissonOn.mono {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω Ω' : Set (Chart d)} {u f : Chart d → E} (h : WeakPoissonOn Ω u f) (hΩ : Ω' ⊆ Ω)
    (hm : MeasurableSet Ω) : WeakPoissonOn Ω' u f := by
  intro φ hφ hc hs
  have h1 := h φ hφ hc (hs.trans hΩ)
  have e1 : (∫ z in Ω, laplacian φ z • u z) = ∫ z in Ω', laplacian φ z • u z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hΩ fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hz.2 (hs (laplacian_tsupport φ h')),
        zero_smul]
  have e2 : (∫ z in Ω, φ z • f z) = ∫ z in Ω', φ z • f z :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm hΩ fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hz.2 (hs h')), zero_smul]
  rw [← e1, ← e2]
  exact h1

section PointValues

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
  [IsScalarTower ℝ ℂ K] [CompleteSpace K]

theorem mem_chart_of_mem_ball {d : ℕ} {L r s : ℝ} (hr : L ≤ r) (hs : L ≤ s) {z : Chart d}
    (hz : z ∈ ball (0 : Chart d) L) : z.1 ∈ ball (0 : MixedSobolev.PartialWaveSpace d) r ∧ z.2 ∈ ball (0 : Phys) s := by
  have hz' : ‖z‖ < L := mem_ball_zero_iff.1 hz
  exact ⟨mem_ball_zero_iff.2 ((norm_fst_le z).trans_lt (hz'.trans_le hr)),
    mem_ball_zero_iff.2 ((norm_snd_le z).trans_lt (hz'.trans_le hs))⟩

/-- Two jets with the same value almost everywhere on the chart region have the same point values
on the ball. -/
theorem mixedPointValue_eq_on {d a b a' b' : ℕ} (ha : 2*d+3 < 2 * a) (hb : 3 < 2 * b)
    (ha' : 2*d+3 < 2 * a') (hb' : 3 < 2 * b')
    {J J' : List (Fin (2*d+3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → K}
    (hJ : IsMixedSobolevJet a b J) (hJ' : IsMixedSobolevJet a' b' J') {r s L : ℝ} (hr : L ≤ r)
    (hs : L ≤ s)
    (h : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → J [] [] z = J' [] [] z) :
    ∀ z ∈ ball (0 : Chart d) L, mixedPointValue J z.1 z.2 = mixedPointValue J' z.1 z.2 := by
  obtain ⟨_, _, hD⟩ := mixed_pointValue.{0} (2*d+3) 3 a b ha hb
  obtain ⟨_, _, hD'⟩ := mixed_pointValue.{0} (2*d+3) 3 a' b' ha' hb'
  obtain ⟨hc, hae, -⟩ := hD K J hJ
  obtain ⟨hc', hae', -⟩ := hD' K J' hJ'
  have hae'' : (fun z : Chart d => mixedPointValue J z.1 z.2) =ᵐ[volume.restrict (ball 0 L)]
      fun z => mixedPointValue J' z.1 z.2 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [hae, hae', h] with w h1 h2 h3 hw
    have ⟨hw1, hw2⟩ := mem_chart_of_mem_ball hr hs hw
    exact h1.trans ((h3 hw1 hw2).trans h2.symm)
  exact Measure.eqOn_open_of_ae_eq hae'' isOpen_ball hc.continuousOn hc'.continuousOn

/-- Point values commute with a continuous linear map whose composition with one jet agrees
almost everywhere with the value of another jet. -/
theorem mixedPointValue_eq_clm {d : ℕ} {K' : Type} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [InnerProductSpace ℝ K'] [IsScalarTower ℝ ℂ K'] [CompleteSpace K']
    {J : List (Fin (2*d+3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → K'}
    (hJ : IsMixedSobolevJet (d+3) 2 J)
    {J' : List (Fin (2*d+3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → K}
    (hJ' : IsMixedSobolevJet (d+4) 2 J') (T : K' →L[ℂ] K)
    (h : (fun z => T (J [] [] z)) =ᵐ[volume] J' [] []) (z : Chart d) :
    mixedPointValue J' z.1 z.2 = T (mixedPointValue J z.1 z.2) := by
  let T' : K' →L[ℝ] K := T.restrictScalars ℝ
  have hJT := hJ.map_clm T'
  have hz : z ∈ ball (0 : Chart d) (‖z‖ + 1) := mem_ball_zero_iff.2 (by linarith)
  have e := mixedPointValue_eq_on (by omega) (by norm_num) (by omega) (by norm_num) hJ' hJT
    (r := ‖z‖ + 1) (s := ‖z‖ + 1) le_rfl le_rfl
    (by filter_upwards [h] with w hw _ _; exact hw.symm) z hz
  rw [e]
  exact mixedPointValue_clm (by omega) (by norm_num) hJ T' z.1 z.2

end PointValues

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- The change of the potential of one electron under a displacement is measurable in the
configuration of the spectators. -/
theorem measurable_oneTagIncrement (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (y : Phys) :
    Measurable fun q : SectorConfig n => twoHoleOneTagIncrement M l hl g R y q := by
  let P : Phys → Phys → SectorConfig n → ℝ := fun x y => Γ.twoHoleRegularPotential hN g c R
    (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y
  have e : (fun q : SectorConfig n => twoHoleOneTagIncrement M l hl g R y q) =
      fun q => P 0 y q - P 0 0 q - twoHoleSelectedPairIncrement g c R 0 y := by
    funext q
    have h := Γ.twoHolePotentialIncrement_split hN g c R (0, y) q
    simp only [twoHolePotentialIncrement] at h
    rw [twoHoleOneTagIncrement_zero, zero_add] at h
    change P 0 y q - P 0 0 q = _ at h
    linarith
  rw [e]
  exact ((Γ.measurable_regularPotential hN g c R _ _ 0 y).sub
    (Γ.measurable_regularPotential hN g c R _ _ 0 0)).sub_const _

end GroundCell

end ThermalCrystals.Ground
