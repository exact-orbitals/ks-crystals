import ThermalCrystals.Ground.PhysicalConormalDepthScales
import ThermalCrystals.Ground.PhysicalConormalFlexibleCut

/-! # Nested physical cutoffs with common positive Cartesian cores -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine

/-- The first region has radius r; the subsequent regions approach r/8 and
start with the same r/4 plateau as the physical first-derivative construction. -/
def conormalFixedRadius (r : ℝ) : ℕ → ℝ
  | 0 => r
  | j+1 => r/8+conormalDepthRadius (r/8) j

theorem conormalFixedRadius_lower {r : ℝ} (hr : 0<r) (j : ℕ) : r/8<conormalFixedRadius r j := by
  cases j with
  | zero => change r/8<r; linarith
  | succ j => exact lt_add_of_pos_right _ (conormalDepthRadius_pos (by linarith) j)

theorem conormalFixedRadius_strict {r : ℝ} (hr : 0<r) : StrictAnti (conormalFixedRadius r) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  cases j with
  | zero => change r/8+r/8<r; linarith
  | succ j =>
    change r/8+conormalDepthRadius (r/8) j/4 < r/8+conormalDepthRadius (r/8) j
    linarith [conormalDepthRadius_pos (show 0<r/8 by linarith) j]

def conormalFixedPadding (r : ℝ) : ℕ → ℝ
  | 0 => r/2
  | j+1 => (conormalFixedRadius r (j+1)+conormalFixedRadius r (j+2))/2

def conormalFixedRim (r : ℝ) (j : ℕ) := (conormalFixedRadius r (j+1)+conormalFixedPadding r j)/2

theorem conormalFixedSpacing {r : ℝ} (hr : 0<r) (j : ℕ) :
    0<conormalFixedRadius r (j+1) ∧ conormalFixedRadius r (j+1)<conormalFixedRim r j ∧
      conormalFixedRim r j<conormalFixedPadding r j ∧ conormalFixedPadding r j<conormalFixedRadius r j := by
  have pos := conormalFixedRadius_lower hr (j+1)
  have dec := conormalFixedRadius_strict hr (Nat.lt_succ_self j)
  have gap : conormalFixedRadius r (j+1)<conormalFixedPadding r j ∧ conormalFixedPadding r j<conormalFixedRadius r j := by
    cases j with
    | zero => change r/8+r/8<r/2 ∧ r/2<r; constructor <;> linarith
    | succ j => dsimp only [conormalFixedPadding]; constructor <;> linarith
  unfold conormalFixedRim
  exact ⟨by linarith,by linarith [gap.1],by linarith [gap.1],gap.2⟩

def conormalFixedXCut (r : ℝ) (j : ℕ) := ConormalInteriorStep.variableRadialCut (conormalFixedRadius r (j+1)) (conormalFixedRim r j)

theorem conormalFixedXCut_nested {r : ℝ} (hr : 0<r) {i j : ℕ} (ij : i<j) {x : Phys} (hx : x∈ball 0 (conormalFixedRadius r j)) :
    conormalFixedXCut r i ‖x‖=1 := ConormalInteriorStep.variableRadialCut_core (conormalFixedSpacing hr i).2.1
      ((mem_ball_zero_iff.mp hx).le.trans ((conormalFixedRadius_strict hr).antitone (show i+1≤j from ij)))

theorem conormalFixedXCut_common {r : ℝ} (hr : 0<r) (j : ℕ) {x : Phys} (hx : x∈closedBall 0 (r/8)) :
    conormalFixedXCut r j ‖x‖=1 := ConormalInteriorStep.variableRadialCut_core (conormalFixedSpacing hr j).2.1
      ((mem_closedBall_zero_iff.mp hx).trans (conormalFixedRadius_lower hr (j+1)).le)

private def fixedYOuter (b : ℝ) : ℕ → ℝ
  | 0 => 5*b/8
  | j+1 => 2*conormalFixedRadius b (j+1)

/-- Every transverse cutoff is one throughout the same ball of radius b/4. -/
def conormalFixedYCut (b : ℝ) (j : ℕ) := Interior.radialCutoff 0 (2*conormalFixedRadius b (j+1)) (fixedYOuter b j)

private theorem fixedYOuter_spacing {b : ℝ} (hb : 0<b) (j : ℕ) :
    0<2*conormalFixedRadius b (j+1) ∧ 2*conormalFixedRadius b (j+1)<fixedYOuter b j ∧ fixedYOuter b j≤3*b/4 := by
  have pos := conormalFixedRadius_lower hb (j+1)
  have dec := conormalFixedRadius_strict hb (Nat.lt_succ_self j)
  cases j with
  | zero => change 0<2*(b/8+b/8) ∧ 2*(b/8+b/8)<5*b/8 ∧ 5*b/8≤3*b/4; exact ⟨by linarith,by linarith,by linarith⟩
  | succ j =>
    have top : conormalFixedRadius b (j+1)≤b/8+b/8 := (conormalFixedRadius_strict hb).antitone (show 1≤j+1 by omega)
    change _ ∧ _ < 2*conormalFixedRadius b (j+1) ∧ 2*conormalFixedRadius b (j+1) ≤ _
    exact ⟨by linarith,by linarith,by linarith⟩

theorem conormalFixedYCut_spec {b : ℝ} (hb : 0<b) (j : ℕ) :
    ContDiff ℝ ∞ (conormalFixedYCut b j) ∧ HasCompactSupport (conormalFixedYCut b j) ∧
    tsupport (conormalFixedYCut b j)⊆ball 0 (3*b/4) ∧
    ∀ y∈closedBall (0:Phys) (b/4), conormalFixedYCut b j y=1 := by
  obtain ⟨ha,ab,bd⟩ := fixedYOuter_spacing hb j
  have p := Interior.radialCutoff_spec (0:Phys) ha ab
  refine ⟨p.1.1,p.1.2.1,p.1.2.2.trans (ball_subset_ball bd),fun y hy => p.2.2.1 y (closedBall_subset_closedBall ?_ hy)⟩
  linarith [conormalFixedRadius_lower hb (j+1)]

theorem conormalFixedYCut_nested {b : ℝ} (hb : 0<b) {i j : ℕ} (ij : i<j) (y : Phys) :
    conormalFixedYCut b i y*conormalFixedYCut b j y=conormalFixedYCut b j y := by
  by_cases zero : conormalFixedYCut b j y=0
  · rw [zero,mul_zero]
  obtain ⟨ha,ab,_⟩ := fixedYOuter_spacing hb i
  obtain ⟨ja,jb,_⟩ := fixedYOuter_spacing hb j
  have cap := (Interior.radialCutoff_spec (0:Phys) ja jb).1.2.2 (subset_tsupport _ zero)
  have small : fixedYOuter b j≤2*conormalFixedRadius b (i+1) := by
    cases j with
    | zero => omega
    | succ j => exact mul_le_mul_of_nonneg_left ((conormalFixedRadius_strict hb).antitone ij) (by norm_num)
  have one := (Interior.radialCutoff_spec (0:Phys) ha ab).2.2.1 y (ball_subset_closedBall (ball_subset_ball small cap))
  change conormalFixedYCut b i y=1 at one
  rw [one,one_mul]

end ThermalCrystals.Ground.GroundCell
