import ThermalCrystals.Ground.PhysicalPrincipalCommutatorCut
import ThermalCrystals.Ground.PhysicalGroundCuspModes
import ThermalCrystals.Ground.PhysicalPrincipalGaugedModes
import ThermalCrystals.Ground.PhysicalVaryingTagCutGround

/-! # The physical squared-test mode equation with the exact inner spectator cutoff -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
local notation "ν" => (volume : Measure Phys)
local notation "μ" => (volume : Measure (Phys×Phys))

section
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E)
    (B : Lp (Q →L[ℝ] Q) ∞ ν) (T : SecondTagDomainAt (E.restrictScalars ℝ) B) {V : Set Phys} (mV : MeasurableSet V)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) T.toGraph.toContinuousLinearMap

/-- The mode retains its gauged form and value representatives. Testing with the square
of the physical mask removes the ambient commutator source. -/
def SquaredPrincipalMode (Y : T.Carrier →L[ℝ] Column 3 H) (d : ℕ) (Z b : ℝ) (χ : Cutoff (2*d+3))
    (a : T.Carrier →L[ℝ] T.Carrier) (K : Column 3 H →L[ℝ] Column 3 H) (cmp : (J).comp a=K.comp J)
    (s : Column (2*d+3) T.Carrier) (w : PartialWaveSpace d → T.Carrier) (u : PartialWaveSpace d → Column 3 H) : Prop :=
  let κ := Z/((d:ℝ)+1)
  ∃ v : energyGraph (2*d+3) J,
    (∀ᵐ x ∂volume, x∈ball 0 b → energyTransverse J v x=cuspGauge κ x • w x) ∧
    (∀ᵐ x ∂volume, x∈ball 0 b → energyValue J v x=cuspGauge κ x • u x) ∧
    ∀ test : energyGraph (2*d+3) J, InteriorEnergyTest J (ball 0 b) test →
      let θ := transverseMask J a K cmp (transverseMask J a K cmp test)
      EnergyEquationAt J v θ (originalDriftForcing J κ (fun _ => 0) v+Y.compLpL 2 volume (energyTransverse J v)) (cuspSourceColumn κ χ s)

/-- The original ground form row and its signed dual source for one inner-masked mode. -/
def InnerPrincipalModeRows (b C Z ζ : ℝ) (data : FrozenModeData Q H) (d : ℕ) (t : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (K : Column 3 H →L[ℝ] Column 3 H) : Prop :=
  ∃ W : energyGraph (F:=T.Carrier) (H:=Column 3 H) 3 J, NestedRep (energyValue J W) data.value ∧
  ∃ r : Column 3 (Column 3 Q), NestedRep r data.remainder ∧
  ∃ s : Column 3 T.Carrier, (∀ᵐ x ∂ν, ∀ θ : T.Carrier, inner ℝ (s x) θ = -inner ℝ (r x) (((energyTransverse I).comp T.toGraph.toContinuousLinearMap) θ)) ∧
  ∃ a : T.Carrier →L[ℝ] T.Carrier, ∃ cmp : (J).comp a=K.comp J,
    SquaredPrincipalMode E B T ((principalSecondTag I ζ C).comp T.toGraph.toContinuousLinearMap)
      d Z b χ a K cmp (jetColumn (normalizedRealMode d t s))
      (normalizedRealMode d t (energyTransverse J W)) (normalizedRealMode d t (energyValue J W))

/-- The ground form, its signed dual source, and the mode equation on a given cutoff operator. -/
def PrincipalModeAtFixedCut (b C Z ζ : ℝ) (data : FrozenModeData Q H) (d : ℕ) (t : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (a : T.Carrier →L[ℝ] T.Carrier) (K : Column 3 H →L[ℝ] Column 3 H) (cmp : (J).comp a=K.comp J) : Prop :=
  ∃ W : energyGraph (F:=T.Carrier) (H:=Column 3 H) 3 J, NestedRep (energyValue J W) data.value ∧
  ∃ r : Column 3 (Column 3 Q), NestedRep r data.remainder ∧
  ∃ s : Column 3 T.Carrier, (∀ᵐ x ∂ν, ∀ θ : T.Carrier, inner ℝ (s x) θ = -inner ℝ (r x) (((energyTransverse I).comp T.toGraph.toContinuousLinearMap) θ)) ∧
  SquaredPrincipalMode E B T ((principalSecondTag I ζ C).comp T.toGraph.toContinuousLinearMap)
      d Z b χ a K cmp (jetColumn (normalizedRealMode d t s))
      (normalizedRealMode d t (energyTransverse J W)) (normalizedRealMode d t (energyValue J W))

/-- Specify the cutoff operator in the projected mode equation before the column witnesses. -/
theorem PrincipalModeAtFixedCut.of_chart {b C Z ζ : ℝ} (data : FrozenModeData Q H) (d : ℕ) (t : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (K : Column 3 H →L[ℝ] Column 3 H) (law : PrincipalGaugedFrozenModes E inj B T mV b C Z ζ data)
    (plateau : ∀ x∈ball (0:PartialWaveSpace d) b, ⇑χ=ᶠ[𝓝 x] fun _ => 1)
    (zero : ∀ k : Column 3 (Column 3 H), NestedRep k data.commutator → AnnihilatesGaugedMode K d t (Z/((d:ℝ)+1)) χ k)
    (a : T.Carrier →L[ℝ] T.Carrier) (cmp : (J).comp a=K.comp J) (sym : K.toLinearMap.IsSymmetric)
    (range : ∀ z, a (a z)∈Set.range (supportedToVarying E inj mV B T)) :
    PrincipalModeAtFixedCut E B T b C Z ζ data d t χ a K cmp := by
  obtain ⟨W,hW,reg,_,k,hk,r,hr,s,hs,modes⟩ := law
  refine ⟨W,hW,r,hr,s,hs,?_⟩
  have rnge (z : T.Carrier) : ∃ t : PhysicalColumnFormTest E mV, a (a z)=supportedToVarying E inj mV B T t :=
    (range z).imp fun _ e => e.symm
  have g := PrincipalGaugedProjectedMode.squared_without_commutator J ((principalSecondTag I ζ C).comp T.toGraph.toContinuousLinearMap)
    _ d Z b χ _ _ _ _ _ (modes d t χ plateau) a K cmp sym rnge (zero _ hk)
  exact g

end

end ThermalCrystals.Ground
