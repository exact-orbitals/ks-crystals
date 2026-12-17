import ThermalCrystals.Ground.PhysicalOriginalChartLaw
import ThermalCrystals.Ground.LiftPhysicalCartesianEquation

/-! # The supported physical law on every lifted Cartesian test through the first site -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity GroundCell ColumnEngine
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
attribute [local instance] InnerProductSpace.complexToReal
local notation "volY" => (volume : Measure Phys)

private theorem solid_chart_support {η : ℝ → ℝ} (p : Poly3) {b : ℝ} (h : tsupport η⊆Ioo 0 b) :
    tsupport (radTest η p)⊆ball 0 b := by
  have incl : Function.support (radTest η p)⊆(fun x : Phys => ‖x‖) ⁻¹' tsupport η :=
    fun x hit => subset_tsupport η (left_ne_zero_of_mul hit)
  intro x hx
  exact mem_ball_zero_iff.mpr ((h ((closure_minimal incl ((isClosed_tsupport η).preimage continuous_norm)) hx)).2)

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) (B : Lp (Q →L[ℝ] Q) ∞ volY)
    (G : SecondTagDomainAt (E.restrictScalars ℝ) B) {V : Set Phys} (mV : MeasurableSet V)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) G.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) G.toGraph.toContinuousLinearMap
set_option maxHeartbeats 2000000

/-- A physical chart law on its supported y tests implies the full Cartesian
test identity of each harmonic mode, including at the lifted origin. The
admitted spectator directions are exactly the original supported graph. -/
theorem PhysicalFrozenChartLaw.cartesian_modes {b C : ℝ} (hb : 0<b) (D : FrozenModeData Q H)
    (law : PhysicalFrozenChartLaw E inj B G mV b C D) :
    ∃ W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J, NestedRep (energyValue J W) D.value ∧
      (∀ i, NestedRep (energyGradient J i W) (D.dx i)) ∧
    ∃ ambient : Column 3 (Column 3 H), NestedRep ambient (D.ambient C) ∧
    ∃ r : Column 3 (Column 3 Q), NestedRep r D.remainder ∧
    ∃ s : Column 3 G.Carrier, (∀ᵐ x ∂volY, ∀ θ : G.Carrier, inner ℝ (s x) θ = -inner ℝ (r x) (pr θ)) ∧
    ∀ d (Y : Fin (2*d+1)), ∃ w : energyGraph (F:=G.Carrier) (H:=Column 3 H) (2*d+3) J,
      (⇑(energyTransverse J w) =ᵐ[volume] fun x => ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ (energyTransverse J W) ‖x‖) ∧
      (⇑(energyValue J w) =ᵐ[volume] fun x => ‖x‖⁻¹^d • angCoeff ⟨d,Y⟩ (energyValue J W) ‖x‖) ∧
    ∀ (φ : PartialWaveSpace d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 b →
    ∀ t : PhysicalColumnFormTest E mV,
      let θ := supportedToVarying E inj mV B G t
      inner ℝ (∫ x, φ x • energyTransverse J w x) θ +
        (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => energyGradient J i w)) (J θ) =
      inner ℝ (∫ x : PartialWaveSpace d, φ x • (‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ ambient ‖x‖)) (J θ) +
        inner ℝ (∫ x : PartialWaveSpace d, φ x • (‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ s ‖x‖)) θ := by
  have : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  obtain ⟨W,hW,hx,_,ambient,ha,r,hr,s,hs,orig⟩ := law
  refine ⟨W,hW,hx,ambient,ha,r,hr,s,hs,?_⟩
  intro d Y
  let admissible := fun θ : G.Carrier => ∃ t : PhysicalColumnFormTest E mV, θ=supportedToVarying E inj mV B G t
  let native : InnerProductSpace ℝ (Column 3 H) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (Column 3 H) := InnerProductSpace.complexToReal
  have adj (x y : Column 3 H) := same_real_inner restricted native x y
  have weak := (mem_energyGraph_iff J W.val).mp W.property
  apply Exists.elim (physical_mode_cartesian_equation_on admissible J d Y (energyTransverse J W) s
    (fun i => energyGradient J i W) ambient weak hb (fun η sη cη tη θ test => by
      obtain ⟨t,rfl⟩ := test
      let p := sphHarmPoly d Y
      have pos : tsupport η⊆Ioi 0 := fun x h => (tη h).1
      have h := orig (radTest η p) (contDiff_radTest sη pos cη p) (hasCompactSupport_radTest pos cη p)
        (solid_chart_support p tη) t
      exact (congrArg₂ (·+·) rfl (congrArg ((1/2:ℝ)*·) (adj _ _))).trans
        (h.trans (congrArg₂ (·+·) (adj _ _).symm rfl))))
  intro w h
  refine ⟨w,h.1,h.2.1,?_⟩
  intro φ sφ cφ fx t θ
  have eqn := h.2.2 φ sφ cφ fx θ ⟨t,rfl⟩
  exact (congrArg₂ (·+·) rfl (congrArg ((1/2:ℝ)*·) (adj _ _).symm)).trans
    (eqn.trans (congrArg₂ (·+·) (adj _ _) rfl))

end ThermalCrystals.Ground
