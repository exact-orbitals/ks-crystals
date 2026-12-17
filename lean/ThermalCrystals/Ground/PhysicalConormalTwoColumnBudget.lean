import ThermalCrystals.Ground.PhysicalConormalPairJetBudget
import ThermalCrystals.Ground.PhysicalConormalTagPermutation
import ThermalCrystals.Ground.TwoColumnChartGradient

/-! # Uniform intensities of true two-tag ground derivatives on two fixed windows -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary SharedWard
open private eNorm_sq_Lp from ThermalCrystals.Ground.TwoTagCount
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₀" => M.q*l^3
local notation "μ" => Measure.prod (cellMeasure S) (cellMeasure S)

/-- Integrate just the indicated primary and secondary windows, retaining the
ordered-pair normalization and the physical norm of each level. -/
theorem twoLevelColumn_window_trace (hn : 2≤N₀) (f : ℕ → SpaceSpinL2 S N₀) {A B : Set Cell} (mA : MeasurableSet A) (mB : MeasurableSet B) :
    let i := tagSlotFirst (n:=N₀-2) (by omega : N₀=(N₀-2)+2)
    let j := tagSlotSecond (n:=N₀-2) (by omega : N₀=(N₀-2)+2)
    ∫⁻ xy in A ×ˢ B, ‖Γ.twoLevelColumn hn f xy‖ₑ^2 ∂μ =
      ∑' k, ENNReal.ofReal (Γ.weight k) * ((N₀:ℕ)*(N₀-1:ℕ)) * ∫⁻ q : SectorConfig N₀,
        ‖f k q‖ₑ^2*(A.indicator 1 (q i).1*B.indicator 1 (q j).1) ∂fermionConfigMeasure S N₀ := by
  intro i j
  let H := fun q : SectorConfig N₀ => (A.indicator 1 (q i).1*B.indicator 1 (q j).1 : ℝ≥0∞)
  have mh : Measurable H := ((measurable_one.indicator mA).comp (by fun_prop)).mul ((measurable_one.indicator mB).comp (by fun_prop))
  rw [←Γ.lintegral_twoLevelColumnFun_weighted_family hn f mh,←lintegral_indicator (mA.prod mB)]
  apply lintegral_congr_ae
  filter_upwards [ae_memLp_slice (Γ.twoLevelColumnFun_stronglyMeasurable hn f) (Γ.twoLevelColumnFun_lintegral_lt_top hn f)] with xy mem
  have joined (p : ColumnIndex' (N₀-2)) :
      H (twoTagJoin (n:=N₀-2) (by omega) (twoTagArrange (N₀-2) (xy,p.2)))=A.indicator 1 xy.1*B.indicator 1 xy.2 := by
    unfold H
    have eq₁ := congrArg Prod.fst (twoTagJoin_first (N:=N₀) (by omega) (twoTagArrange (N₀-2) (xy,p.2)))
    have eq₂ := congrArg Prod.fst (twoTagJoin_second (N:=N₀) (by omega) (twoTagArrange (N₀-2) (xy,p.2)))
    dsimp only [i,j]
    rw [eq₁,eq₂]
    rfl
  by_cases first : xy.1∈A <;> by_cases second : xy.2∈B
  · rw [Set.indicator_of_mem (show xy∈A ×ˢ B from ⟨first,second⟩),eNorm_sq_Lp]
    apply lintegral_congr_ae
    filter_upwards [coeFn_curryL2 (ν:=columnMeasure' S (N₀-2)) mem] with p rep
    change ‖(curryL2 _ (Γ.twoLevelColumnFun hn f) xy) p‖ₑ^2=_
    rw [rep,joined,Set.indicator_of_mem first,Set.indicator_of_mem second]
    simp
  all_goals simp [joined,Set.mem_prod,first,second]

/-- Any actual sector family whose primary-slot density lies under the mass,
gradient and diagonal Hessian density inherits the intensive window cost. -/
theorem twoLevelColumn_window_le_jets (hn : 2≤N₀) (f : ℕ → SpaceSpinL2 S N₀) {A B : Set Cell} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (cost : ∀ k, ∀ᵐ q ∂fermionConfigMeasure S N₀, ‖f k q‖^2≤tagH2Density S (Γ.cell.ψ k) (tagSlotFirst (n:=N₀-2) (by omega : N₀=N₀-2+2)) q) :
    ∫⁻ xy in A ×ˢ B, ‖Γ.twoLevelColumn hn f xy‖ₑ^2 ∂μ ≤ ∑' k, ENNReal.ofReal (Γ.weight k)*orderedWindowJets S A B (Γ.cell.ψ k) := by
  let i := tagSlotFirst (n:=N₀-2) (by omega : N₀=(N₀-2)+2)
  let j := tagSlotSecond (n:=N₀-2) (by omega : N₀=(N₀-2)+2)
  rw [Γ.twoLevelColumn_window_trace hn f mA mB]
  refine tsum_le_tsum fun k => ?_
  rw [mul_assoc]
  apply mul_le_mul_right
  have sym := pair_window_taggedH2_eq (Γ.cell.graph k) (Γ.member_fermion k) mA mB i j (tagSlotFirst_ne_second (by omega))
  change _≤orderedWindowJets S A B (Γ.cell.ψ k)
  refine le_trans ?_ sym.le
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [cost k] with q h
  rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),mul_comm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h) _


end ThermalCrystals.Ground.GroundCell

namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate SharedWard

/-- A common intensive window bound for the actual ordered two-tag column,
its three primary weak gradients, and its three primary diagonal Hessians. -/
theorem uniform_ground_twoColumn_primary_jets {Λ : Lattice} (M : NeutralMotif Λ) {a b D : ℝ}
    (ha : 0<a) (hb : 0<b) (hD : 0≤D) :
    ∃ C ≥ (0:ℝ), ∀ᶠ l in atTop, ∀ (hl : 1≤l) (Γ : GroundCell M l hl) (hn : 2≤M.q*l^3)
      (X Y : Phys), dist Y X≤D →
    let S := Λ.supercell l hl
    let n := M.q*l^3
    let i := tagSlotFirst (n:=n-2) (by dsimp [n]; omega : n=n-2+2)
    let I := fun (v : Cell × Cell → ColumnSpace' S (n-2)) =>
      ∫⁻ xy in (radialCoreBall S X a) ×ˢ (radialCoreBall S Y b), ‖v xy‖ₑ^2 ∂(cellMeasure S).prod (cellMeasure S)
    I (Γ.twoColumn hn) ≤ ENNReal.ofReal C ∧
      (∀ j, I (Γ.twoColumnGradFirst hn j) ≤ ENNReal.ofReal C) ∧
      (∀ j, I (Γ.twoLevelColumn hn (fun k => WardPilot.second S (Γ.cell.ψ k) i j)) ≤ ENNReal.ofReal C) := by
  obtain ⟨C,hC,event⟩ := uniform_ground_ordered_window_jets M ha hb hD
  refine ⟨C,hC,?_⟩
  filter_upwards [event] with l cap hl Γ hn X Y hxy
  intro S n i I
  have bound (f : ℕ → SpaceSpinL2 S n)
      (h : ∀ k, ∀ᵐ q ∂fermionConfigMeasure S n, ‖f k q‖^2≤tagH2Density S (Γ.cell.ψ k) i q) :
      I (Γ.twoLevelColumn hn f)≤ENNReal.ofReal C :=
    (Γ.twoLevelColumn_window_le_jets hn f (measurableSet_radialCoreBall S X a)
      (measurableSet_radialCoreBall S Y b) h).trans (cap hl Γ X Y hxy)
  refine ⟨?_,?_,?_⟩
  · rw [Γ.twoColumn_eq_twoLevelColumn hn]
    apply bound
    intro k
    filter_upwards with q
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro j
    apply bound (fun k => WardPilot.first S (Γ.cell.ψ k) i j)
    intro k
    filter_upwards with q
    have st := Finset.single_le_sum (s:=Finset.univ) (f:=fun e => ‖WardPilot.first S (Γ.cell.ψ k) i e q‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    unfold tagH2Density
    linarith [sq_nonneg ‖Γ.cell.ψ k q‖,Finset.sum_nonneg (s:=Finset.univ) (f:=fun e => ‖WardPilot.second S (Γ.cell.ψ k) i e q‖^2) (fun _ _ => sq_nonneg _)]
  · intro j
    apply bound
    intro k
    filter_upwards with q
    have st := Finset.single_le_sum (s:=Finset.univ) (f:=fun e => ‖WardPilot.second S (Γ.cell.ψ k) i e q‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    unfold tagH2Density
    linarith [sq_nonneg ‖Γ.cell.ψ k q‖,Finset.sum_nonneg (s:=Finset.univ) (f:=fun e => ‖WardPilot.first S (Γ.cell.ψ k) i e q‖^2) (fun _ _ => sq_nonneg _)]
end ThermalCrystals.Ground
