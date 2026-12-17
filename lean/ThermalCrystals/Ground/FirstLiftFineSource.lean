import ThermalCrystals.Ground.FirstLiftFineIncrement

/-! # Signed normalized source readout on the same fine plateau -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic LiftRegularity
open ColumnEngine (cuspGauge)
open private firstLift_nested_ball from ThermalCrystals.Ground.FirstLiftFineGraphMode

private theorem firstLift_local_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {b : ℝ} (T : H →L[ℂ] H)
    {u v : Phys × Phys → H} (hu : StronglyMeasurable u) (hv : IntegrableOn v (ball 0 b))
    (rep : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) b → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) b →
      T (u (x,y)) = -(T (v (x,y)))) :
    (fun z => T (u z)) =ᵐ[volume.restrict (ball (0 : Phys × Phys) b)] fun z => (-T) (v z) := by
  let w := hv.aestronglyMeasurable.mk v
  have sm : StronglyMeasurable w := hv.aestronglyMeasurable.stronglyMeasurable_mk
  have eq : v =ᵐ[volume.restrict (ball (0 : Phys × Phys) b)] w := hv.aestronglyMeasurable.ae_eq_mk
  have h := (ae_restrict_iff' measurableSet_ball).mp eq
  rw [Measure.volume_eq_prod] at h
  have replaceV : (fun z => (-T) (w z)) =ᵐ[volume.restrict (ball (0 : Phys × Phys) b)]
      fun z => (-T) (v z) := eq.symm.mono fun z hz => congrArg (fun t => (-T) t) hz
  refine EventuallyEq.trans ?_ replaceV
  apply firstLift_nested_ball (T.continuous.comp_stronglyMeasurable hu)
    ((-T).continuous.comp_stronglyMeasurable sm)
  filter_upwards [rep,Measure.ae_ae_of_ae_prod h] with x r hx xb
  filter_upwards [r xb,hx] with y k hy yb
  have p : (x,y) ∈ ball (0 : Phys × Phys) b := by
    simpa only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] using
      And.intro (mem_ball_zero_iff.mp xb) (mem_ball_zero_iff.mp yb)
  exact (k yb).trans (congrArg (fun t => (-T) t) (hy p))

private theorem firstLift_angular_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {b : ℝ} (T : H →L[ℂ] H)
    {u v : Phys × Phys → H} (hu : MemLp u 2 volume) (hv : IntegrableOn v (ball 0 b))
    (rep : (fun z => T (u z)) =ᵐ[volume.restrict (ball (0 : Phys × Phys) b)] fun z => (-T) (v z))
    (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) :
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), z ∈ ball 0 b →
      T (cuspGauge κ z.1 • AxisBootstrap.degreeLift d a u z) =
        T (-(Real.exp (κ * ‖z.1‖) * (‖z.1‖⁻¹ ^ d)) •
          angCoeff ⟨d,a⟩ (fun x => v (x,z.2)) ‖z.1‖) := by
  have iu : IntegrableOn u (ball 0 b) := by
    letI : IsFiniteMeasure ((volume : Measure (Phys × Phys)).restrict (ball 0 b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact (hu.restrict (ball 0 b)).integrable (by norm_num)
  apply (ae_restrict_iff' measurableSet_ball).mp
  filter_upwards [AxisBootstrap.ae_angCoeff_congr (d := d) ⟨d,a⟩ rep,
    AxisBootstrap.ae_angCoeff_clm (d := d) T ⟨d,a⟩ iu,
    AxisBootstrap.ae_angCoeff_clm (d := d) (-T) ⟨d,a⟩ hv] with z h hu' hv'
  have e := hu'.trans (h.trans hv'.symm)
  unfold AxisBootstrap.degreeLift
  rw [smul_smul,T.map_smul_of_tower,T.map_smul_of_tower,e,
    ContinuousLinearMap.neg_apply,neg_smul,smul_neg]
  <;> rfl

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "H₀" => ColumnSpace' S (M.q*l^(3:ℕ)-(2:ℕ))

/-- Only local integrability at the G1 radius is needed. The fine graph
representative at radius δ/4 is tested after exactly one J₃ field gate. -/
theorem firstLift_j3_source_mode (hN : 2 ≤ M.q*l^3) (gr : GreenLocalRepresentative S E.cell.green)
    (c R : Phys) (Z ζ : ℝ) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (o : ℝ)
    {δ b : ℝ} (hδ : 0 < δ)
    (small : ∀ x ∈ ball (0 : Phys) b, ‖greenProjection S x‖ ≤ ((δ/2)/2)/(l:ℝ))
    (hi : IntegrableOn (fun z : Phys × Phys =>
      E.twoHoleBMultiplier hN gr c R (δ/2) z.1 z.2 (E.twoHoleGaugedColumn hN c R ζ z)) (ball 0 b))
    (g : Column 3 (Column 3 H₀))
    (src : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) b → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) b →
      g x y = -(E.twoHoleBMultiplier hN gr c R ((δ/2)/2) x y (E.twoHoleGaugedColumn hN c R ζ (x,y))))
    (d : ℕ) (a : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) b, ⇑χ =ᶠ[𝓝 X] fun _ => 1) :
    let D := twoHoleColumnMult S (E.twoHoleGateRep η hη c R Z ζ (o+ρ) 1 0 δ 3)
    let G := cuspSourceColumn (twoHoleKappa Z d) χ (jetColumn (normalizedRealMode d a g))
    ∀ᵐ X ∂volume, X ∈ ball (0 : PartialWaveSpace d) b → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) b →
      D (G X y) = D (E.twoHoleLiftedSource hN gr c R Z ζ (δ/2) d a (X,y)) := by
  intro D G
  obtain ⟨u,sm,mu,rep,lift⟩ := firstLift_normalized_slice g
  have pair := firstLift_local_pair D sm hi (by
    filter_upwards [rep,src] with x h s hx
    filter_upwards [h,s hx] with y e k hy
    rw [← e,k hy,map_neg]
    exact congrArg Neg.neg (E.firstLift_j3_increment hN gr c R hδ (small x hx) y η hη Z ζ o _))
  have joint := firstLift_angular_pair D mu hi pair d a (twoHoleKappa Z d)
  rw [Measure.volume_eq_prod] at joint
  let v := jetColumn (normalizedRealMode d a g)
  have val : ⇑v =ᵐ[volume] normalizedRealMode d a g := jetColumn_ae (realMode_form_mass d a g).1
  filter_upwards [cuspSourceColumn_plateau (twoHoleKappa Z d) χ v _ plateau, val, lift d a,
    Measure.ae_ae_of_ae_prod joint] with X p e h k hx
  have read : G X = cuspGauge (twoHoleKappa Z d) X • normalizedRealMode d a g X :=
    (p hx).trans (congrArg (cuspGauge (twoHoleKappa Z d) X • ·) e)
  rw [read]
  filter_upwards [Lp.coeFn_smul (cuspGauge (twoHoleKappa Z d) X) (normalizedRealMode d a g X),
    h,k] with y ey hy eq hby
  have hz : (X,y) ∈ ball (0 : PartialWaveSpace d × Phys) b := by
    simpa only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] using
      And.intro (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hby)
  rw [ey,Pi.smul_apply]
  exact (congrArg (fun t => D (cuspGauge (twoHoleKappa Z d) X • t)) hy).trans (eq hz)

end ThermalCrystals.Ground.GroundCell
