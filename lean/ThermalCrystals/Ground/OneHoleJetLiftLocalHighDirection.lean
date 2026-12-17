import ThermalCrystals.Ground.OneHoleJetLiftLocalTailPoleTable
import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveDrift

/-! # Arbitrary-order direction multiplier at a high angular threshold

Each Leibniz summand uses one pole per derivative on the direction.
The physical jet and the direction product have the same order.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private splits splits_length term from ThermalCrystals.Ground.HilbertSobolevCutoff
open private local_drift_term from ThermalCrystals.Ground.OneHoleJetLiftLocalFiveDrift
open private bounded_sum from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
attribute [local instance] InnerProductSpace.complexToReal

private theorem direction_constants (s : ℕ) (Z : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (j : Fin 3) (w : List (Fin 3)), w.length ≤ s →
      ((splits w).map fun a => liftDriftConstant Z j a.1).sum ≤ P := by
  let f := fun p : Fin 3 × List (Fin 3) =>
    ((splits p.2).map fun a => liftDriftConstant Z p.1 a.1).sum
  have fin : {w : List (Fin 3) | w.length ≤ s}.Finite := List.finite_length_le _ _
  obtain ⟨P,h⟩ := (((Set.finite_univ (α := Fin 3)).prod fin).image f).bddAbove
  exact ⟨max 0 P,le_max_left _ _,fun j w le =>
    (h ⟨(j,w),⟨mem_univ _,le⟩,rfl⟩).trans (le_max_right _ _)⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem direction_of_poles (s : ℕ) (Z : ℝ) (j : Fin 3)
    {W : List (Fin 3) → Phys → H} (cut : IsHilbertSobolevJet s W)
    {M : ℝ} (poles : ∀ (k : ℕ) (w : List (Fin 3)), k+w.length ≤ s →
      OneHoleLocalPole k (jetColumn (W w)) M) :
    OneHoleModeOrder s (oneHoleAxisDir Z j (jetColumn (W [])))
      ((direction_constants s Z).choose * M) := by
  have hM : 0 ≤ M := by
    obtain ⟨y,b,_⟩ := poles s [] (by simp)
    exact (norm_nonneg y).trans b
  let R := chartCutoffJet (liftDriftComponent Z j) W
  have paid (w : List (Fin 3)) (hw : w.length ≤ s) :
      MemLp (R w) 2 volume ∧ ‖jetColumn (R w)‖ ≤ (direction_constants s Z).choose * M := by
    have parts := bounded_sum (splits w) (term (liftDriftComponent Z j) W)
      (fun t => liftDriftConstant Z j t.1) M
      (fun t ht => local_drift_term Z j t.1 (cut.memLp t.2
        ((Nat.le_add_left _ _).trans ((splits_length ht).le.trans hw)))
        (poles _ _ ((splits_length ht).le.trans hw)))
    exact ⟨parts.1,parts.2.trans (mul_le_mul_of_nonneg_right
      ((direction_constants s Z).choose_spec.2 j w hw) hM)⟩
  have ext : IsHilbertSobolevJet s R :=
    cut.puncturedProduct (by decide) (fun x hx => liftDriftComponent_smooth Z j hx)
      (fun w hw => (paid w hw).1)
  have eq : oneHoleAxisDir Z j (jetColumn (W [])) = jetColumn (R []) := by
    apply Lp.ext
    filter_upwards [oneHole_axis_dir_ae Z j (jetColumn (W [])),
      jetColumn_ae (cut.memLp [] (by simp)),jetColumn_ae (ext.memLp [] (by simp))] with x a d e
    rw [a,d,e]
    simp only [R,chartCutoffJet_nil,liftDriftComponent,cuspDirection,
      div_eq_mul_inv,mul_comm (‖x‖⁻¹) (x j)]
  rw [eq]
  exact oneHole_order_of_jet ext (fun w hw => (paid w hw).2) s [] (by simp)

def oneHoleDirectionOrderCost (s : ℕ) (Z B : ℝ) :=
  (direction_constants s Z).choose * oneHoleHighPoleCost B s

/-- Hˢ stability of a direction on Eₖ for s ≤ k+1, with all derivatives
interpreted globally across zero. -/
theorem oneHole_high_direction (s k : ℕ) (le : s ≤ k+1) (Z : ℝ) (j : Fin 3)
    (u : Column 3 H) (high : angularTail k u = u)
    {B : ℝ} (top : OneHoleModeOrder s u B) :
    OneHoleModeOrder s (oneHoleAxisDir Z j u) (oneHoleDirectionOrderCost s Z B) := by
  obtain ⟨J,jet,root,bd⟩ := oneHole_mode_order_jet s u top
  have same : jetColumn (J []) = u := by rw [root]; simp [jetColumn,Lp.memLp]
  have h : angularTail k (jetColumn (J [])) = jetColumn (J []) := by rw [same,high]
  have z := direction_of_poles s Z j jet (oneHole_tail_pole_table le jet h bd)
  rw [same] at z
  exact z

end ThermalCrystals.Ground.LiftRegularity
