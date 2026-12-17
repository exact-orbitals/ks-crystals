import ThermalCrystals.Uniqueness.KatoEuclidean
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
noncomputable section
namespace ThermalCrystals.Uniqueness
open ThermalCrystals

/-- Every compact physical set meets only a finite covering family of the
existing lattice cells. The unit-ball cover is transferred by compactness. -/
theorem compact_subset_cells (L : Lattice) {K : Set Phys} (hK : IsCompact K) :
    ∃ s : Finset (Fin 3 → ℤ), K ⊆ ⋃ m ∈ s, fromCoord L '' cellCube m := by
  classical
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun x : Phys => Metric.ball x 1)
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, by simp⟩)
  refine ⟨t.biUnion (coverCells L), ?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp (ht hy)
  obtain ⟨hxt,hyx⟩ := mem_iUnion.mp hx
  have hc := ball_subset_coverCells L (le_refl (1:ℝ)) hyx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hc
  obtain ⟨hmc,hym⟩ := mem_iUnion.mp hm
  exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hxt,hmc⟩,hym⟩⟩

/-- A finite physical cell cover bounds a periodic nonnegative integral by its
single-cell integral. The lattice determinant and covering multiplicity remain
visible; no hidden normalized/physical measure identification is used. -/
theorem setLIntegral_lift_cover_le (L : Lattice) {K : Set Phys}
    (s : Finset (Fin 3 → ℤ)) (hcover : K ⊆ ⋃ m ∈ s, fromCoord L '' cellCube m)
    {F : Cell → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in K, F (L.lift id x)) ≤
      (s.card : ℝ≥0∞) * (ENNReal.ofReal L.vol * ∫⁻ θ, F θ ∂μcell) := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑s) (fun m => fromCoord L '' cellCube m) :=
    fun m _ m' _ hne => pairwiseDisjoint_cellImage L hne
  calc
    _ ≤ ∫⁻ x in ⋃ m ∈ s, fromCoord L '' cellCube m, F (L.lift id x) := lintegral_mono_set hcover
    _ = ∑ m ∈ s, ∫⁻ x in fromCoord L '' cellCube m, F (L.lift id x) :=
      lintegral_biUnion_finset hdisj (fun m _ => measurableSet_cellImage L m) _
    _ = ∑ _m ∈ s, ENNReal.ofReal L.vol * ∫⁻ θ, F θ ∂μcell :=
      Finset.sum_congr rfl fun m _ => setLIntegral_lift_cellImage L m hF
    _ = _ := by simp

/-- A compact smooth physical cutoff equal to one on a fundamental cell, with
uniform value and derivative bounds. Its support has a finite cell cover by
`compact_subset_cells`; it is not postulated as an analytic input. -/
theorem exists_physical_cell_cutoff (L : Lattice) :
    ∃ (χ : Phys → ℝ) (B : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ 0 ≤ B ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1 ∧ ‖fderiv ℝ χ x‖ ≤ B) ∧
      ∀ x ∈ fromCoord L '' cellCube 0, χ x = 1 := by
  let Q : Set (Fin 3 → ℝ) := Set.pi univ (fun _ => Icc (0 : ℝ) 1)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact (fromCoord L '' Q) := hQ.image (continuous_fromCoord L)
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let b : ContDiffBump (0 : Phys) :=
    { rIn := max R 0 + 1, rOut := max R 0 + 2,
      rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hc : Continuous (fderiv ℝ (b : Phys → ℝ)) :=
    (b.contDiff (n := 1)).continuous_fderiv (by simp)
  obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  refine ⟨b,max B 0,b.contDiff,b.hasCompactSupport,le_max_right _ _,?_,?_⟩
  · exact fun x => ⟨b.nonneg,b.le_one,(hB x).trans (le_max_left _ _)⟩
  · intro x hx
    have hsub : fromCoord L '' cellCube 0 ⊆ fromCoord L '' Q := by
      apply image_mono
      intro y hy i _
      have hi := hy i
      constructor
      · simpa only [Pi.zero_apply, Int.cast_zero] using hi.1.le
      · simpa only [Pi.zero_apply, Int.cast_zero, zero_add] using hi.2
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR x (hsub hx)).trans (by dsimp [b]; linarith [le_max_left R 0])
end ThermalCrystals.Uniqueness
