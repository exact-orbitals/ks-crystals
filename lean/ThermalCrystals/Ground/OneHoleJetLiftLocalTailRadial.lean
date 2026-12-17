import ThermalCrystals.Ground.OneHoleJetLiftLocalTailLinear
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailHardy
import ThermalCrystals.Ground.OneHoleJetLiftLocalEven
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailLaw
import ThermalCrystals.Ground.OneHoleJetLiftLocalFormEnergy
import ThermalCrystals.Ground.OneHoleJetLiftAxisPrivate

/-! # The radial drift in the localized signed source

Only the sum of the three drift components commutes with the angular
tail. Take that sum before projecting and use the individual derivative
budgets on the projected column afterwards.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem tail_radial_cut (k : ℕ) (φ : Cutoff 3)
    (rad : ∃ p : ℝ → ℝ, ∀ x, φ x = p ‖x‖) (u : Column 3 H) :
    angularTail k (cutColumn φ u) = cutColumn φ (angularTail k u) := by
  obtain ⟨p,hp⟩ := rad
  let f := fun r => (p r : ℂ)
  have eq (v : Column 3 H) :
      ⇑(tagCutMap φ v) =ᵐ[volume] fun x => f ‖x‖ • v x := by
    filter_upwards [cutColumn_ae φ v] with x hx
    change cutColumn φ v x = _
    simp only [hx,hp,f,Complex.coe_smul]
  have mem (v : Column 3 H) : MemLp (fun x => f ‖x‖ • v x) 2 volume :=
    (Lp.memLp (tagCutMap φ v)).ae_eq (eq v)
  have rep (v : Column 3 H) : tagCutMap φ v = (mem v).toLp _ :=
    Lp.ext ((eq v).trans (mem v).coeFn_toLp.symm)
  have proj (d : ℕ) : angularProj d (tagCutMap φ u) = tagCutMap φ (angularProj d u) := by
    rw [rep,rep]
    exact angularProj_radial_smul d f u (mem u) (mem _)
  change angularTail k (tagCutMap φ u) = tagCutMap φ (angularTail k u)
  simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply,map_sub,map_sum,proj]

private theorem axis_sum_cut [TopologicalSpace.SeparableSpace H] (Z : ℝ) (φ : Cutoff 3) (g : Fin 3 → Column 3 H) :
    (∑ j, oneHoleAxisDir Z j (cutColumn φ (g j))) = Z • cutColumn φ (radialGradLp g) := by
  apply Lp.ext
  have axis := ae_all_iff.mpr fun j => oneHole_axis_dir_ae Z j (cutColumn φ (g j))
  have cut := ae_all_iff.mpr fun j => cutColumn_ae φ (g j)
  have grad : ⇑(radialGradLp g) =ᵐ[volume] radialGradientField (fun j => g j) :=
    (radialGradientField_memLp (fun j => Lp.memLp (g j))).coeFn_toLp
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j => oneHoleAxisDir Z j (cutColumn φ (g j))),axis,cut,
    Lp.coeFn_smul Z (cutColumn φ (radialGradLp g)),cutColumn_ae φ (radialGradLp g),grad]
    with x s a c b h r
  rw [s,b,Pi.smul_apply,h,r,radialGradientField,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [a j,c j,cuspDirection,mul_smul,smul_comm (x j / ‖x‖) (φ x)]

end LiftRegularity

end ThermalCrystals.Ground
