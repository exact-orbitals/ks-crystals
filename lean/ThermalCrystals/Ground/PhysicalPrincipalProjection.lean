import ThermalCrystals.Ground.PhysicalModeRadialMultiplier
import ThermalCrystals.Ground.PhysicalOriginalChartLaw
import ThermalCrystals.Ground.LiftPrincipalSecondTag

/-! # The physical second-site drift before and after first-site mode projection -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell
open private realModeCoefficient_sub from ThermalCrystals.Ground.PhysicalModeRadialMultiplier
open private nested_sub from ThermalCrystals.Ground.PhysicalModeRadialMultiplier
local notation "ν" => (volume : Measure Phys)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000

section
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (I : Q →L[ℝ] H) (B : Lp (Q →L[ℝ] Q) ∞ ν) (G : SecondTagDomainAt I B)
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) G.toGraph.toContinuousLinearMap
local notation "Y" => (fun (ζ C : ℝ) => ContinuousLinearMap.comp (principalSecondTag I ζ C) G.toGraph.toContinuousLinearMap)

/-- Read the signed second-site drift on the common physical value and all three
physical derivative representatives. -/
theorem nested_principalSecondTag (ζ C : ℝ) (W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J)
    {u : Phys × Phys → H} {dy : Fin 3 → Phys × Phys → H}
    (value : NestedRep (energyValue J W) u)
    (grad : ∀ i, NestedRep (frozenTensorYDerivative I B G i (energyTransverse J W)) (dy i)) :
    NestedRep ((Y ζ C).compLpL 2 ν (energyTransverse J W))
      (fun z => (C+ζ^2/2) • u z - ∑ j : Fin 3, liftDriftComponent ζ j z.2 • dy j z) := by
  let w := energyTransverse J W
  have au := (J).coeFn_compLpL w
  have ag (i : Fin 3) := ((energyGradient I i).comp G.toGraph.toContinuousLinearMap).coeFn_compLpL w
  have ay (i : Fin 3) : ∀ᵐ x ∂ν, ⇑(energyGradient I i (G.toGraph (w x))) =ᵐ[ν] fun y => dy i (x,y) := by
    filter_upwards [grad i,ag i] with x p eq
    change frozenTensorYDerivative I B G i w x = _ at eq
    rw [eq] at p
    exact p
  filter_upwards [(Y ζ C).coeFn_compLpL w,value,au,ae_all_iff.mpr ay] with x row val vrow drow
  change (Y ζ C).compLpL 2 ν w x = _ at row
  rw [row]
  change ∀ᵐ y ∂ν, principalSecondTag I ζ C (G.toGraph (w x)) y = _
  change energyValue J W x=J (w x) at vrow
  rw [vrow] at val
  filter_upwards [principalSecondTag_ae I ζ C (G.toGraph (w x)),val,ae_all_iff.mpr drow] with y sy vy gy
  rw [sy,←vy]
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg (liftDriftComponent ζ j y • ·) (gy j)
/-- The physical regular row is the sum of the ordinary spectator commutator
and the bounded signed first-order operator on the same second-tag graph. -/
theorem nested_principalSecondTag_split (ζ C : ℝ) (W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J)
    (data : FrozenModeData Q H) (reg : Column 3 (Column 3 H))
    (value : NestedRep (energyValue J W) data.value)
    (grad : ∀ i, NestedRep (frozenTensorYDerivative I B G i (energyTransverse J W)) (data.dy i))
    (mass : ∀ z, data.mass z=(ζ^2/2) • data.value z)
    (drift : ∀ z, data.drift z=∑ i : Fin 3, liftDriftComponent ζ i z.2 • data.dy i z)
    (regular : NestedRep reg (fun z => data.mass z+C • data.value z-data.drift z+data.commutator z)) :
    ∃ k : Column 3 (Column 3 H), NestedRep k data.commutator ∧
      reg=k+(Y ζ C).compLpL 2 ν (energyTransverse J W) := by
  let p := (Y ζ C).compLpL 2 ν (energyTransverse J W)
  have hp := nested_principalSecondTag I B G ζ C W value grad
  refine ⟨reg-p,?_,(sub_add_cancel ..).symm⟩
  apply (nested_sub regular hp).mono
  intro x hx
  apply hx.trans
  filter_upwards with y
  rw [mass,drift,add_smul]
  abel
end

section Projection
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Physical first-tag harmonic projection commutes with a bounded transverse
operator, and hence separates the projected principal source from the
spectator commutator without differentiating it in the first tag. -/
theorem normalizedRealMode_principal_split (L : F →L[ℝ] E) (d : ℕ) (t : Fin (2*d+1))
    (w : Column 3 F) {k reg : Column 3 E} (split : reg=k+L.compLpL 2 ν w) :
    normalizedRealMode d t reg =ᵐ[volume] fun x => normalizedRealMode d t k x + L (normalizedRealMode d t w x) := by
  have h : k=reg-L.compLpL 2 ν w := by rw [split,add_sub_cancel_right]
  rw [h]
  filter_upwards [ae_lifted_radius d (realModeCoefficient_sub ⟨d,t⟩ reg (L.compLpL 2 ν w)),
    ae_lifted_radius d (realModeCoefficient_map L ⟨d,t⟩ w)] with x sub lin
  simp only [normalizedRealMode,sub,lin,smul_sub,map_smul,sub_add_cancel]
/-- The same split for the canonical L² representatives used as mode sources. -/
theorem normalizedModeColumn_principal_split (L : F →L[ℝ] E) (d : ℕ) (t : Fin (2*d+1))
    (w : Column 3 F) {k reg : Column 3 E} (split : reg=k+L.compLpL 2 ν w) :
    ∀ᵐ x ∂volume, jetColumn (normalizedRealMode d t reg) x=jetColumn (normalizedRealMode d t k) x+L (normalizedRealMode d t w x) := by
  have rep {g : PartialWaveSpace d → E} (h : MemLp g 2 volume) : ⇑(jetColumn g) =ᵐ[volume] g := by
    classical
    unfold jetColumn
    rw [dite_eq_left h]
    exact h.coeFn_toLp
  have fr := rep (realMode_form_mass d t reg).1
  have kr := rep (realMode_form_mass d t k).1
  filter_upwards [fr,kr,normalizedRealMode_principal_split L d t w split] with x rv kv eqn
  change jetColumn (normalizedRealMode d t reg) x=normalizedRealMode d t reg x at rv
  change jetColumn (normalizedRealMode d t k) x=normalizedRealMode d t k x at kv
  rw [rv,kv,eqn]
end Projection

end ThermalCrystals.Ground
