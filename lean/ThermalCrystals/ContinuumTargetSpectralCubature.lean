import ThermalCrystals.GridRiemann
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Strong convergence of the physical Γ-grid cubature for bounded, continuous
Banach-valued fields on the actual half-open reduced Brillouin zone. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
attribute [local instance] Measure.Subtype.measureSpace
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Equal-weight average of actual node values, using cell-normalized Bloch
orbitals. At the empty mesh the sum is zero. -/
def zoneGridAverage (G : ℕ) (f : BZ → Y) : Y :=
  if h : 0 < G then ((G:ℝ)^3)⁻¹ • ∑ j : Fin 3 → Fin G, f ⟨gridPoint G j,gridPoint_mem_BZ h j⟩ else 0

/-- At positive mesh sizes this is the Γ-centred physical cubature with
exact weight G⁻³. -/
theorem zoneGridAverage_pos {G : ℕ} (hG : 0 < G) (f : BZ → Y) :
    zoneGridAverage G f = ((G:ℝ)^3)⁻¹ • ∑ j : Fin 3 → Fin G, f ⟨gridPoint G j,gridPoint_mem_BZ hG j⟩ :=
  dite_eq_left hG

/-- The continuous function only needs its original values on [0,1)³.
Each physical point has a lower grid corner at distance at most one mesh width. -/
theorem zoneGridAverage_tendsto [CompleteSpace Y] {f : BZ → Y} (hf : Continuous f) {K : ℝ}
    (bound : ∀ k, ‖f k‖ ≤ K) :
    Tendsto (fun G => zoneGridAverage G f) atTop (𝓝 (∫ k : BZ, f k)) := by
  classical
  let pieces (n : ℕ) (j : Fin 3 → Fin (n+1)) : Set BZ := Subtype.val ⁻¹' gridCube (n+1) j
  let node (n : ℕ) (j : Fin 3 → Fin (n+1)) : BZ := ⟨gridPoint (n+1) j,gridPoint_mem_BZ (Nat.succ_pos _) j⟩
  let term (n : ℕ) (j : Fin 3 → Fin (n+1)) := (pieces n j).indicator (fun _ : BZ => f (node n j))
  let step n k := ∑ j, term n j k
  have mp n j : MeasurableSet (pieces n j) := (measurableSet_gridCube (n+1) j).preimage measurable_subtype_coe
  have part n (k : BZ) : ∃ j, k ∈ pieces n j := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((iUnion_gridCube (Nat.succ_pos n)).symm.subset k.property)
    exact ⟨j,hj⟩
  choose loc hl using part
  have eq n (k : BZ) : step n k = f (node n (loc n k)) := by
    unfold step
    rw [Finset.sum_eq_single (loc n k)]
    · exact Set.indicator_of_mem (hl n k) _
    · intro j _ hne
      have hn : k ∉ pieces n j := fun hj => (Set.disjoint_left.mp (pairwiseDisjoint_gridCube (n+1) hne)) hj (hl n k)
      exact Set.indicator_of_notMem hn _
    · simp
  have hi n j : Integrable (term n j) (volume : Measure BZ) := (integrable_const _).indicator (mp n j)
  have hI n : (∫ k : BZ, step n k) = zoneGridAverage (n+1) f := by
    rw [zoneGridAverage_pos (Nat.succ_pos _),Finset.smul_sum]
    change (∫ k : BZ, ∑ j, term n j k) = _
    rw [integral_finsetSum Finset.univ (fun j _ => hi n j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (∫ k : BZ, term n j k) = volume.real (pieces n j) • f (node n j) from integral_indicator_const _ (mp n j)]
    congr 1
    rw [Measure.real,show volume (pieces n j) = volume (gridCube (n+1) j ∩ BZ) from
      volume_preimage_coe measurableSet_BZ.nullMeasurableSet (measurableSet_gridCube _ j),
      inter_eq_left.mpr (gridCube_subset_BZ (Nat.succ_pos n) j),volume_gridCube (Nat.succ_pos n),
      ENNReal.toReal_ofReal (by positivity)]
  have pt (k : BZ) : Tendsto (fun n => step n k) atTop (𝓝 (f k)) := by
    have d n : dist (node n (loc n k)) k ≤ 1/((n:ℝ)+1) := by
      rw [dist_comm]
      exact_mod_cast dist_gridPoint_le (Nat.succ_pos n) (loc n k) (hl n k)
    have lim := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg) d tendsto_one_div_add_atTop_nhds_zero_nat)
    exact ((hf.tendsto k).comp lim).congr fun n => (eq n k).symm
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (integrable_finsetSum _ (fun j _ => hi n j)).aestronglyMeasurable)
    (integrable_const K) (fun n => .of_forall fun k => by change ‖step n k‖ ≤ K; rw [eq]; exact bound _) (.of_forall pt)).congr hI

end ThermalCrystals.ContinuumTarget
