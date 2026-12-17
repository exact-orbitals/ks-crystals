import ThermalCrystals.Ground.OneHoleJetLiftLocalTailPoles
import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveDrift
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailRadial

/-! # Pole bounds for the coordinate times a gradient of the high column

In the ordered product rule the undifferentiated coordinate saves one
inverse radius. Each other split spends at least one derivative on the
cutoff and so needs only the original three-order pole table.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private splits splits_length term mul_memLp from ThermalCrystals.Ground.HilbertSobolevCutoff
open private pole_coord pole_cut axis_read from ThermalCrystals.Ground.OneHoleJetLiftLocalFivePole
attribute [local instance] InnerProductSpace.complexToReal

private def derivativeCut (φ : Cutoff 3) (w : List (Fin 3)) : Cutoff 3 :=
  ⟨hardyCartesianDerivative (⇑φ) w,hardyCartesianDerivative_smooth φ.contDiff w,
    hardyCartesianDerivative_compact φ.hasCompactSupport w,fun _ _ => trivial⟩

private def coordCoefficient (χ : Cutoff 3) (i : Fin 3) (a : List (Fin 3)) :=
  max (oneHole_local_cap 0 χ).choose
    (oneHole_local_cap 0 (derivativeCut (oneHoleCoordCut χ i) a)).choose

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem pole_sum {ι : Type*} (s : List ι) (f : ι → Phys → H) (c : ι → ℝ)
    (k : ℕ) (B : ℝ) (h : ∀ i ∈ s, MemLp (f i) 2 volume ∧
      OneHoleLocalPole k (jetColumn (f i)) (c i*B)) :
    MemLp (fun x => (s.map (fun i => f i x)).sum) 2 volume ∧
      OneHoleLocalPole k (jetColumn (fun x => (s.map (fun i => f i x)).sum))
        ((s.map c).sum*B) := by
  induction s with
  | nil =>
    have m : MemLp (fun _ : Phys => (0 : H)) 2 volume := by simp
    simp only [List.map_nil,List.sum_nil]
    refine ⟨m,0,by simp,?_⟩
    filter_upwards [Lp.coeFn_zero H 2 (volume : Measure Phys),jetColumn_ae m] with x a b
    change (0 : Column 3 H) x = (‖x‖⁻¹ ^ k) • jetColumn (fun _ : Phys => (0 : H)) x
    simp only [a,b,Pi.zero_apply,smul_zero]
  | cons a s ih =>
    obtain ⟨ha,ya,ba,ra⟩ := h a (by simp)
    obtain ⟨hs,ys,bs,rs⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    let z (x : Phys) := (s.map (fun i => f i x)).sum
    have hz : MemLp (fun x => f a x + z x) 2 volume := ha.add hs
    simp only [List.map_cons,List.sum_cons]
    refine ⟨hz,ya+ys,?_,?_⟩
    · rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add ba bs)
    · filter_upwards [Lp.coeFn_add ya ys,ra,rs,jetColumn_ae hz,jetColumn_ae ha,
        jetColumn_ae hs] with x a₀ a₁ a₂ a₃ a₄ a₅
      change (ya + ys) x = (‖x‖⁻¹ ^ k) • jetColumn (fun x => f a x + z x) x
      rw [a₀,Pi.add_apply,a₁,a₂,a₃,a₄,a₅,smul_add]
      <;> rfl

end ThermalCrystals.Ground.LiftRegularity
