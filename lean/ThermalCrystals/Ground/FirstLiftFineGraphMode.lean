import ThermalCrystals.Ground.FirstLiftFineReadout
import ThermalCrystals.Ground.FirstLiftNormalizedSlice
import ThermalCrystals.Ground.TheoremJBSourceLiftAE
import ThermalCrystals.Ground.PhysicalLiftedCuspLocalData

/-! # Identification of the normalized graph representative on the fine plateau -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary ColumnEngine Transport GateKinetic LiftRegularity
open private g1_lift_scalars from ThermalCrystals.Ground.G1FirstLiftModeReadout

private theorem firstLift_nested_ball {H : Type*} [NormedAddCommGroup H]
    {u v : Phys × Phys → H} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    {b : ℝ} (rep : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) b → ∀ᵐ y ∂volume,
      y ∈ ball (0 : Phys) b → u (x,y) = v (x,y)) :
    u =ᵐ[volume.restrict (ball (0 : Phys × Phys) b)] v := by
  have meas : MeasurableSet {z : Phys × Phys | z ∈ ball 0 b → u z = v z} := by
    have eq : {z : Phys × Phys | z ∈ ball 0 b → u z = v z} =
        (ball (0 : Phys × Phys) b)ᶜ ∪ {z | u z = v z} := by
      ext z
      simp only [mem_setOf_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [eq]
    exact measurableSet_ball.compl.union
      (hu.measurableSet_eq_fun hv)
  apply (ae_restrict_iff' measurableSet_ball).mpr
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phys × Phys => z ∈ ball 0 b → u z = v z) meas).mpr
  filter_upwards [rep] with x h
  by_cases hx : x ∈ ball (0 : Phys) b
  · filter_upwards [h hx] with y k hy
    exact k (mem_ball_zero_iff.mpr ((norm_snd_le (x,y)).trans_lt (mem_ball_zero_iff.mp hy)))
  · exact .of_forall fun y hy =>
      (hx (mem_ball_zero_iff.mpr ((norm_fst_le (x,y)).trans_lt (mem_ball_zero_iff.mp hy)))).elim

private theorem firstLift_gauged_coeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : H →L[ℂ] H) (e : ℝ)
    (k : SphIdx) (F : Phys → H) (r : ℝ)
    (hi : Integrable (fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys))) sphMeasure) :
    angCoeff k (fun x => J (e • F x)) r = J (e • angCoeff k F r) := by
  let L : H →L[ℂ] H := e • J
  have coeff : angCoeff k (fun x => L (F x)) r = L (angCoeff k F r) := by
    unfold angCoeff
    rw [← L.integral_comp_comm (integrable_Yk_smul k hi)]
    exact integral_congr_ae (ae_of_all _ fun ω => (L.map_smul_of_tower _ _).symm)
  have act (u : H) : J (e • u) = L u := J.map_smul_of_tower e u
  simp_rw [act]
  exact coeff

private theorem firstLift_mode_transport {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {b : ℝ} (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ)
    (U : Column 3 (Column 3 H)) (v : Column (2*d+3) (Column 3 H))
    (V : Phys × Phys → H) (W : PartialWaveSpace d × Phys → H)
    (smV : StronglyMeasurable V)
    (base : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 b →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b → U x y = V (x,y))
    (mode : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 b →
      v X = cuspGauge κ X • normalizedRealMode (E := Column 3 H) d a U X)
    (physical : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), z ∈ ball 0 b →
      cuspGauge κ z.1 • AxisBootstrap.degreeLift d a V z = W z) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 b →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b → v X y = W (X,y) := by
  obtain ⟨u,sm,_,rep,lift⟩ := firstLift_normalized_slice U
  have hu : u =ᵐ[volume.restrict (ball (0 : Phys × Phys) b)] V := by
    apply firstLift_nested_ball sm smV
    filter_upwards [rep,base] with x r h hx
    filter_upwards [r,h hx] with y e k hy
    exact e.symm.trans (k hy)
  have hd : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), z ∈ ball 0 b →
      AxisBootstrap.degreeLift d a u z = AxisBootstrap.degreeLift d a V z :=
    (ae_restrict_iff' measurableSet_ball).mp (AxisBootstrap.degreeLift_congr_ae_ball (d := d) a hu)
  have joint : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), z ∈ ball 0 b →
      cuspGauge κ z.1 • AxisBootstrap.degreeLift d a u z = W z := by
    filter_upwards [hd,physical] with z hz h hz'
    rw [hz hz',h hz']
  rw [Measure.volume_eq_prod] at joint
  filter_upwards [lift d a,mode,Measure.ae_ae_of_ae_prod joint] with X h m k hx
  rw [m hx]
  filter_upwards [Lp.coeFn_smul (cuspGauge κ X) (normalizedRealMode (E := Column 3 H) d a U X),h,k] with y ey hy eq hby
  have hz : (X,y) ∈ ball (0 : PartialWaveSpace d × Phys) b := by
    simpa only [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] using
      And.intro (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hby)
  rw [ey,Pi.smul_apply,hy]
  exact eq hz

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "H₀" => ColumnSpace' S (M.q*l^3-2)

private theorem firstLift_gauged_sphere (hN : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ : ℝ)
    (d : ℕ) (a : Fin (2*d+1)) (J : H₀ →L[ℂ] H₀) (z : PartialWaveSpace d × Phys)
    (hi : Integrable (fun ω : sphere (0 : Phys) 1 =>
      E.twoHoleChartColumn hN c R (‖z.1‖ • (ω : Phys), z.2)) sphMeasure) :
    cuspGauge (twoHoleKappa Z d) z.1 •
        AxisBootstrap.degreeLift d a (fun p => J (E.twoHoleGaugedColumn hN c R ζ p)) z =
      J (E.twoHoleLiftedMode hN c R Z ζ d a z) := by
  let F : Phys → H₀ := fun x => E.twoHoleChartColumn hN c R (x,z.2)
  let p := twoHoleKappa Z d * ‖z.1‖
  let q := ζ * ‖z.2‖
  let b := ‖z.1‖⁻¹^d
  have coeff := firstLift_gauged_coeff J (Real.exp q) ⟨d,a⟩ F ‖z.1‖ hi
  have scalar : Real.exp p • (b • J (Real.exp q • angCoeff ⟨d,a⟩ F ‖z.1‖)) =
      J (Real.exp (p+q) • (b • angCoeff ⟨d,a⟩ F ‖z.1‖)) :=
    g1_lift_scalars (J.restrictScalars ℝ) p q b (angCoeff ⟨d,a⟩ F ‖z.1‖)
  exact (congrArg (fun u : H₀ => Real.exp p • (b • u)) coeff).trans scalar

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
/-- The graph value before any final multiplier retains its physical
form cutoff of width σ. The width is independent of the chart fit. -/
theorem firstLift_graph_mode (hN : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ : ℝ)
    (σ : ℝ) {b : ℝ} (fit : ‖toCoordCLM S‖ * b < 1/2)
    (d : ℕ) (a : Fin (2*d+1)) (U : Column 3 (Column 3 H₀))
    (v : Column (2*d+3) (Column 3 H₀))
    (base : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 b → ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b →
      U x y = E.twoHolePhysicalSmoothMask c R σ (E.twoHoleGaugedColumn hN c R ζ (x,y)))
    (mode : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 b →
      v X = cuspGauge (twoHoleKappa Z d) X • normalizedRealMode (E := Column 3 H₀) d a U X) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 b →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 b →
      v X y = E.twoHolePhysicalSmoothMask c R σ (E.twoHoleLiftedMode hN c R Z ζ d a (X,y)) := by
  let J := E.twoHolePhysicalSmoothMask c R σ
  let V : Phys × Phys → H₀ := fun z => J (E.twoHoleGaugedColumn hN c R ζ z)
  have smV : StronglyMeasurable V := by
    have he : Continuous (fun z : Phys × Phys => Real.exp (ζ * ‖z.2‖)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_snd.norm)
    exact J.continuous.comp_stronglyMeasurable
      (he.stronglyMeasurable.smul (E.twoHoleChartColumn_stronglyMeasurable hN c R))
  let W : PartialWaveSpace d × Phys → H₀ := fun z => J (E.twoHoleLiftedMode hN c R Z ζ d a z)
  apply firstLift_mode_transport (H := H₀) (b := b) d a (twoHoleKappa Z d) U v V W smV base mode
  filter_upwards [E.ae_integrable_sphere_chartColumn hN c R d fit] with z h hz
  have h0 := mem_ball_zero_iff.mp hz
  exact E.firstLift_gauged_sphere hN c R Z ζ d a J z
    (h ((norm_fst_le z).trans_lt h0) ((norm_snd_le z).trans_lt h0)).2

end ThermalCrystals.Ground.GroundCell
