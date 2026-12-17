import ThermalCrystals.Ground.PhysicalOriginalModeProjection
import ThermalCrystals.Ground.PhysicalCuspProjectedRows

/-! # Transport the two physical source rows through the first-site radial gauge -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain PhysicalBoundary
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
attribute [local instance] InnerProductSpace.complexToReal
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagDomainAt (E.restrictScalars ℝ) B) {V : Set Phys} (mV : MeasurableSet V)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) T.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) T.toGraph.toContinuousLinearMap
local notation "volY" => (volume : Measure Phys)
set_option maxHeartbeats 2200000

/-- The gauged modes of one physical chart, with the true ambient and transverse
sources identified before the harmonic index is chosen. -/
def GaugedFrozenModes (b C Z : ℝ) (data : FrozenModeData Q H) : Prop :=
    ∃ W : energyGraph (F:=T.Carrier) (H:=Column 3 H) 3 J, NestedRep (energyValue J W) data.value ∧
    ∃ regular : Column 3 (Column 3 H), NestedRep regular (fun z => data.mass z+C • data.value z-data.drift z+data.commutator z) ∧
    ∃ r : Column 3 (Column 3 Q), NestedRep r data.remainder ∧
    ∃ s : Column 3 T.Carrier, (∀ᵐ x ∂volY, ∀ θ : T.Carrier, inner ℝ (s x) θ = -inner ℝ (r x) (pr θ)) ∧
    ∀ d (Y : Fin (2*d+1)) (χ : Cutoff (2*d+3)), (∀ x∈ball (0:PartialWaveSpace d) b, ⇑χ=ᶠ[𝓝 x] fun _ => 1) →
      GaugedProjectedMode J (fun z => ∃ t : PhysicalColumnFormTest E mV, z=supportedToVarying E inj mV B T t)
        d Z b χ (jetColumn (normalizedRealMode d Y regular)) (jetColumn (normalizedRealMode d Y s))
        (normalizedRealMode d Y (energyTransverse J W)) (normalizedRealMode d Y (energyValue J W))

theorem PhysicalFrozenChartLaw.gauged_modes {b C Z : ℝ} (hb : 0<b) (data : FrozenModeData Q H)
    (chart : PhysicalFrozenChartLaw E inj B T mV b C data)
    (physical : ∀ u ambient : Column 3 (Column 3 H), NestedRep u data.value → NestedRep ambient (data.ambient C) →
      ∃ regular : Column 3 (Column 3 H), NestedRep regular (fun z => data.mass z+C • data.value z-data.drift z+data.commutator z) ∧
        PhysicalModeSourceSplit Z u ambient regular) :
    GaugedFrozenModes E inj B T mV b C Z data := by
  have : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩
  obtain ⟨W,hW,_,ambient,hA,r,hr,s,hs,modes⟩ := PhysicalFrozenChartLaw.cartesian_modes E inj B T mV hb data chart
  obtain ⟨regular,hreg,identity⟩ := physical (energyValue J W) ambient hW hA
  refine ⟨W,hW,regular,hreg,r,hr,s,hs,?_⟩
  intro d Y χ plateau
  refine Exists.elim (modes d Y) (fun w rows => ?_)
  have tr := rows.1
  have value := rows.2.1
  have scalar := rows.2.2
  have ji : Function.Injective J := (energyValue_injective (m:=3) I inj).comp T.toGraph.injective
  have dec := identity d Y (energyValue J w) value
  apply gauge_projected_mode_rows J ji _ d Z b χ plateau w _ _ tr value
    (normalizedRealMode d Y regular) (normalizedRealMode d Y ambient) (normalizedRealMode d Y s)
    dec.1 (realMode_form_mass d Y ambient).1 (realMode_form_mass d Y s).1 dec.2.2.1
  intro φ hφ cφ inφ z hz
  obtain ⟨t,rfl⟩ := hz
  let native : InnerProductSpace ℝ (Column 3 H) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (Column 3 H) := InnerProductSpace.complexToReal
  let θ := supportedToVarying E inj mV B T t
  let lhs := modeKinetic φ (fun i => energyGradient J i w)
  let rhs := ∫ x : PartialWaveSpace d, φ x • normalizedRealMode d Y ambient x
  have kl := same_real_inner restricted native lhs (J θ)
  have ar := same_real_inner native restricted rhs (J θ)
  exact (congrArg₂ (·+·) rfl (congrArg ((1/2:ℝ)*·) kl)).trans
    ((scalar φ hφ cφ inφ t).trans (congrArg₂ (·+·) ar rfl))

end ThermalCrystals.Ground
