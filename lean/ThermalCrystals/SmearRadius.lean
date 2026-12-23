module

public import ThermalCrystals.GibbsShortRangeGreenTransfer

/-! # Radial smears of small radius -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
namespace ThermalCrystals.Interacting

/-- For every `a > 0` there is a smooth radial probability density supported in the ball of radius
`a`. -/
theorem small_green_smear {a : ℝ} (ha : 0 < a) :
    ∃ η : NeutralSmear, GreenSmear a η.profile := by
  obtain ⟨η, _, hη, -, -⟩ := exists_flat_smear le_rfl ha
  exact ⟨hη.toNeutral, hη⟩

/-- For every lattice and every `d > 0` there are a radius `δ` below an eighth of the shortest
lattice vector and a radial smear of radius `a` with `2a ≤ δ` and `4a < d`. -/
theorem exists_smear_radius (Λ : Lattice) {d : ℝ} (hd : 0 < d) :
    ∃ (δ a : ℝ) (η : NeutralSmear), GreenSmear a η.profile ∧ 0 < δ ∧
      (∀ n : Fin 3 → ℤ, n ≠ 0 → 8*δ < ‖fromCoord Λ (fun i => (n i:ℝ))‖) ∧
      2*a ≤ δ ∧ 4*a < d := by
  have hc : Continuous (toCoord Λ) := (Matrix.toLin' Λ.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have near : {x : Phys | ‖toCoord Λ x‖ < 1} ∈ 𝓝 0 := (isOpen_lt hc.norm continuous_const).mem_nhds
    (by change ‖toCoord Λ 0‖ < 1; rw [show toCoord Λ 0=0 from Matrix.mulVec_zero _,norm_zero]; norm_num)
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp near
  let δ := r/16
  let a := min (δ/4) (d/8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  obtain ⟨η,hη⟩ := small_green_smear ha
  refine ⟨δ,a,η,hη,hδ,?_,by linarith [min_le_left (δ/4) (d/8)],by linarith [min_le_right (δ/4) (d/8)]⟩
  intro n hn
  by_contra! small
  let v := fromCoord Λ (fun i => (n i:ℝ))
  have inside : v ∈ Metric.ball 0 r := by rw [Metric.mem_ball,dist_zero_right]; dsimp [δ] at small; linarith
  have norm : ‖toCoord Λ v‖ < 1 := ball inside
  have coords := toCoord_fromCoord Λ (fun i => (n i:ℝ))
  apply hn
  funext i
  have hi := ((norm_le_pi_norm (toCoord Λ v) i).trans_lt norm)
  rw [show toCoord Λ v i=(n i:ℝ) from congrFun coords i,Real.norm_eq_abs] at hi
  have h' : |n i| < 1 := by exact_mod_cast hi
  obtain ⟨lo,hi⟩ := abs_lt.mp h'
  change n i=0
  omega

end ThermalCrystals.Interacting
