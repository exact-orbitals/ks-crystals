import ThermalCrystals.Ground.OneHoleJetLiftForm
import ThermalCrystals.Ground.OneHoleJetLiftStatements
import ThermalCrystals.Ground.NormingTaylorField
import ThermalCrystals.Ground.GreenRepSmear

/-! # The original observation field on the half-width mask

On this exterior the two regular potentials agree up to their value at
zero throughout an open neighbourhood of the observation ball. Hence the
restored fields coincide there. The auxiliary smear disappears before the
lifted energy test, whose weight still uses the prescribed smear.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private observationField from ThermalCrystals.Ground.NormingPatchAmplitude

/-- No loss of observation radius when passing to the half-width mask.
Only the auxiliary smear is required to be smaller. -/
theorem oneHole_lift_field_same {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (θ : NeutralSmear) {σ : ℝ} (hθ : GreenSmear σ θ.profile) (hs : σ ≤ ρ) :
    ∃ L : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
      (p : ColumnIndex (spectators M l)),
      p ∈ oneHoleSupport (cellPoint (Λ.supercell l hl) c) (δ / 2 / (l : ℝ)) (spectators M l) →
      E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) =
        E.oneHoleFieldFn θ c r_obs (fun i => (p.2.2 i).1) := by
  have fit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < 2 * (δ / 2) := by linarith
  have fit' : ‖toCoordCLM Λ‖ * (r_obs + 2 * σ) < 2 * (δ / 2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) fit
  obtain ⟨L₁, orig⟩ := oneHole_lift_clear_increment_of_fit M c hc (δ := δ/2) η hη hr fit hclear
  obtain ⟨L₂, aux⟩ := oneHole_lift_clear_increment_of_fit M c hc (δ := δ/2) θ hθ hr fit'
    (by linarith)
  refine ⟨max L₁ L₂, fun l hl hL E p hp => ?_⟩
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  let S := Λ.supercell l hl
  let y := fun i => (p.2.2 i).1
  let P := fun (μ : NeutralSmear) => normingRegularTag M l hl E.cell.green μ (greenProjection S c) y
  have inc (t : Phys) (ht : ‖t‖ < r_obs + σ) :
      P η t - P η 0 = P θ t - P θ 0 :=
    (orig l hl ((le_max_left _ _).trans hL) E g t (by linarith) p hp).symm.trans
      (aux l hl ((le_max_right _ _).trans hL) E g t ht p hp)
  have grad (x : Phys) (hx : ‖x‖ ≤ r_obs) : gradient (P η) x = gradient (P θ) x := by
    have mem : x ∈ ball (0 : Phys) (r_obs + σ) :=
      mem_ball_zero_iff.mpr (by linarith [hθ.radius_pos])
    have near : (fun t => P η t - P η 0) =ᶠ[𝓝 x] fun t => P θ t - P θ 0 := by
      filter_upwards [isOpen_ball.mem_nhds mem] with t ht using inc t (mem_ball_zero_iff.mp ht)
    apply (InnerProductSpace.toDual ℝ Phys).injective
    rw [toDual_gradient, toDual_gradient]
    simpa only [fderiv_sub_const] using near.fderiv_eq (𝕜 := ℝ)
  let field := fun (μ : NeutralSmear) => observationField S E.cell.green μ
    (twoHoleRestoredIonic M l hl E.cell.green μ c (twoHoleSiteCharge M l hl (greenProjection S c))) y
  have point (t : Phys) (ht : t ∈ closedBall c r_obs) : field η t = field θ t := by
    have hx : ‖t - c‖ ≤ r_obs := by simpa only [mem_closedBall, dist_eq_norm] using ht
    have eq := ((normingRegularTag_gradient M l hl E.cell.green_eq η hη c y (t - c)).symm.trans
      (grad (t - c) hx)).trans (normingRegularTag_gradient M l hl E.cell.green_eq θ hθ c y (t - c))
    rw [show c + (t - c) = t by abel] at eq
    exact eq
  have read (μ : NeutralSmear) : E.oneHoleFieldFn μ c r_obs y =
      Real.sqrt (1 + ((∫ t in closedBall c r_obs, ‖field μ t‖ ^ 2) +
        ∫ t in (∅ : Set Phys), ‖field μ t‖ ^ 2)) := rfl
  have eq : (∫ t in closedBall c r_obs, ‖field η t‖ ^ 2) =
      ∫ t in closedBall c r_obs, ‖field θ t‖ ^ 2 := by
    exact setIntegral_congr_fun measurableSet_closedBall fun t ht => by rw [point t ht]
  change E.oneHoleFieldFn η c r_obs y = E.oneHoleFieldFn θ c r_obs y
  rw [read η, read θ, eq, setIntegral_empty, setIntegral_empty]

/-- Transport every mixed moment on the half-width mask. This does not
compare the two weights at configurations where the mask vanishes. -/
theorem oneHole_lift_chart_moments_of_comparison {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (θ : NeutralSmear) {σ : ℝ} (hθ : GreenSmear σ θ.profile) (hs : σ ≤ ρ)
    {A : ℕ} (mom : oneHoleChartMoments M c (δ / 2) r_obs θ A) :
    oneHoleChartMoments M c (δ / 2) r_obs η A := by
  obtain ⟨L₁, eq⟩ := oneHole_lift_field_same M c hc hδ η hη hr hfit hclear θ hθ hs
  intro a b ha R
  obtain ⟨C, L₂, hC, mass⟩ := mom a b ha R
  refine ⟨C, max L₁ L₂, hC, fun l hl hL E => ?_⟩
  refine le_trans (le_of_eq ?_) (mass l hl ((le_max_right _ _).trans hL) E)
  apply lintegral_congr
  intro x
  apply lintegral_congr_ae
  have hl' : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l from hl)
  filter_upwards [oneHoleSmoothMask_exterior (Λ.supercell l hl) (spectators M l)
    (cellPoint (Λ.supercell l hl) c) (div_pos (half_pos hδ) hl') (E.chartColumn c x)] with p hp
  by_cases h : p ∈ oneHoleSupport (cellPoint (Λ.supercell l hl) c)
      (δ / 2 / (l : ℝ)) (spectators M l)
  · rw [eq l hl ((le_max_left _ _).trans hL) E p h]
  · simp [hp h]

end ThermalCrystals.Ground
