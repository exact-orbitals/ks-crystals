import ThermalCrystals.Ground.TwoHoleTailPhysicalSuccessorWeak
import ThermalCrystals.Ground.TwoHoleTailYShift

/-! The actual second cut shift of the first-y root has an identified
kinetic x-successor. This identity is in compact tests and does not
require a graph representative for the successor. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section kinetic

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def physicalCutOp (T : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  ((t⁻¹ : ℝ) : ℂ) • (T - ContinuousLinearMap.id ℂ H)

theorem physicalCutOp_apply (T : H →L[ℂ] H) (t : ℝ) (v : H) :
    physicalCutOp T t v = t⁻¹ • (T v - v) := by
  simp only [physicalCutOp, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.id_apply, Complex.coe_smul]

theorem physical_kinetic_cut_read (E : V →L[ℂ] H) (S : V →L[ℂ] V) (T : H →L[ℂ] H)
    (same : ∀ f, E (S f) = T (E f)) (v : Lp V 2 μ) (t : ℝ) :
    E.compLp (t⁻¹ • (S.compLp v - v)) = (physicalCutOp T t).compLp (E.compLp v) := by
  apply Lp.ext
  filter_upwards [E.coeFn_compLp (t⁻¹ • (S.compLp v - v)),
    Lp.coeFn_smul t⁻¹ (S.compLp v - v), Lp.coeFn_sub (S.compLp v) v, S.coeFn_compLp v,
    (physicalCutOp T t).coeFn_compLp (E.compLp v), E.coeFn_compLp v]
    with x he hs hd hx hq hv
  have eq : (t⁻¹ • (S.compLp v - v)) x = t⁻¹ • (S (v x) - v x) := by
    rw [hs]
    simp only [Pi.smul_apply, hd, Pi.sub_apply, hx]
  rw [he, eq, hq, hv, physicalCutOp_apply, E.map_smul_of_tower, E.map_sub, same]

/-- Form the difference in the same column space as the input. -/
def physicalCutImage (E : V →L[ℂ] H) (S : V →L[ℂ] V) (t : ℝ) (v : Lp V 2 μ) : Lp H 2 μ :=
  let z : Lp V 2 μ := S.compLp v
  E.compLp (t⁻¹ • (z - v))

end kinetic

namespace TransverseDomain

section chart

variable {F B K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

end chart

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine
