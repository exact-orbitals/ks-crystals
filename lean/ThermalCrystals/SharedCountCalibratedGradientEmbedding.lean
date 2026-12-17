import ThermalCrystals.SharedCountCalibratedGradientTransport
import ThermalCrystals.LocalGibbsPhysicalRadius
import ThermalCrystals.DirectCountChartProfile

/-!
# The coordinate embedding of a region block into the cube

The inside labels of the block `Jn n` of a calibrated window sit in the core `w.core`, the
image in the supercell torus of the physical ball `closedBall z t`. The same ball projects
injectively to the torus of the cube of side `2(2W+5) r`, because `2t < 2(2W+5) r`. This file
builds the resulting coordinate embedding of the inside configurations into the cube.

* `Compression.AeEmbedding.adjoint_extend_ae`: the adjoint of the transport of an
  almost-everywhere embedding is the pull-back along the embedding.
* `map_greenProjection_closedBall`: the projection of the volume of a physical ball on which
  the projection has a left inverse is the cell measure on the image of the ball.
* `CalibratedWindow.cubeCoord`, `CalibratedWindow.cubeCoordInv`: the one-particle coordinate
  map `(θ, s) ↦ (greenProjection w.cube (w.L θ), s)` and its inverse on the image.
* `CalibratedWindow.measurePreserving_cubeCoord`: the one-particle measure identity.
* `CalibratedWindow.regionEmbedding`: the embedding of the inside configurations of the block
  `Jn n`, with the cube label `i` reading the inside label `(Jn n).orderEmbOfFin (hJ n) i`.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Compression

open private AeEmbedding.measurePreserving_σ from ThermalCrystals.CompressionTensor

section Adjoint
variable {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
variable {μ : Measure X} {μ' : Measure X'}

/-- The pull-back of a square-integrable function along an almost-everywhere embedding is
square integrable. -/
theorem AeEmbedding.memLp_comp_τ (e : AeEmbedding μ μ') (g : Lp ℂ 2 μ') :
    MemLp (fun x => g (e.τ x)) 2 μ := by
  have h : MemLp g 2 (Measure.map e.τ μ) := by
    rw [e.map_eq]
    exact (Lp.memLp g).restrict _
  exact h.comp_of_map e.measurable_τ.aemeasurable

/-- The pull-back along the embedding respects almost-everywhere equality in the target. -/
theorem AeEmbedding.ae_comp_τ (e : AeEmbedding μ μ') {g g' : X' → ℂ} (h : g =ᵐ[μ'] g') :
    (fun x => g (e.τ x)) =ᵐ[μ] fun x => g' (e.τ x) := by
  have hq : QuasiMeasurePreserving e.τ μ μ' :=
    ⟨e.measurable_τ.aemeasurable,
      by rw [e.map_eq]; exact Measure.restrict_le_self.absolutelyContinuous⟩
  exact hq.ae_eq_comp h

variable [SigmaFinite μ] [SigmaFinite μ']

/-- The adjoint of the transport along an almost-everywhere embedding is the pull-back. -/
theorem AeEmbedding.adjoint_extend (e : AeEmbedding μ μ') (g : Lp ℂ 2 μ') :
    (e.extend.toContinuousLinearMap).adjoint g = (e.memLp_comp_τ g).toLp _ := by
  refine ext_inner_left ℂ fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  have hm : AEStronglyMeasurable (fun x' => inner ℂ (f (e.σ x')) (g x')) (Measure.map e.τ μ) := by
    rw [e.map_eq]
    exact ((Lp.aestronglyMeasurable f).comp_measurePreserving
      (AeEmbedding.measurePreserving_σ e)).inner
      (Lp.aestronglyMeasurable g).restrict
  calc (∫ x', inner ℂ (e.extend.toContinuousLinearMap f x') (g x') ∂μ')
      = ∫ x', e.U.indicator (fun x' => inner ℂ (f (e.σ x')) (g x')) x' ∂μ' := by
        refine integral_congr_ae ?_
        filter_upwards [e.extend_ae f] with x' hx'
        change inner ℂ (e.extend f x') (g x') = _
        rw [hx']
        by_cases h : x' ∈ e.U <;> simp [h]
    _ = ∫ x' in e.U, inner ℂ (f (e.σ x')) (g x') ∂μ' := integral_indicator e.measurableSet_U
    _ = ∫ x', inner ℂ (f (e.σ x')) (g x') ∂(Measure.map e.τ μ) := by rw [e.map_eq]
    _ = ∫ x, inner ℂ (f (e.σ (e.τ x))) (g (e.τ x)) ∂μ :=
        integral_map e.measurable_τ.aemeasurable hm
    _ = ∫ x, inner ℂ (f x) ((e.memLp_comp_τ g).toLp _ x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [e.left_inv, (e.memLp_comp_τ g).coeFn_toLp] with x h1 h2
        rw [h1, h2]

/-- **The adjoint of the transport is the pull-back along the embedding**, pointwise almost
everywhere. -/
theorem AeEmbedding.adjoint_extend_ae (e : AeEmbedding μ μ') (g : Lp ℂ 2 μ') :
    ⇑((e.extend.toContinuousLinearMap).adjoint g) =ᵐ[μ] fun x => g (e.τ x) := by
  rw [e.adjoint_extend g]
  exact (e.memLp_comp_τ g).coeFn_toLp

end Adjoint

end ThermalCrystals.Compression

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks BlobBudget BlockTransport

/-- **The projection of a physical ball.** If the lattice projection has a left inverse on
the ball `closedBall z A`, the volume of the ball projects to the cell measure on its image. -/
theorem map_greenProjection_closedBall (S : Lattice) (L : Cell → Phys) (z : Phys) (A : ℝ)
    (left : ∀ x ∈ closedBall z A, L (greenProjection S x) = x) :
    Measure.map (greenProjection S) (volume.restrict (closedBall z A)) =
      (cellMeasure S).restrict (radialCoreBall S z A) := by
  have hV : MeasurableSet (radialCoreBall S z A) := measurableSet_radialCoreBall S z A
  have pm : Measurable (greenProjection S) := measurable_liftId S
  have himg : radialCoreBall S z A = greenProjection S '' closedBall z A := rfl
  ext E hE
  rw [Measure.map_apply pm hE, Measure.restrict_apply (pm hE), Measure.restrict_apply hE]
  set F := greenProjection S ⁻¹' E ∩ closedBall z A
  have hF : MeasurableSet F := (pm hE).inter measurableSet_closedBall
  let η : Phys → ℝ := F.indicator 1
  have hη (q : Phys) : η q = F.indicator 1 q := rfl
  have supp : tsupport η ⊆ closedBall z A :=
    closure_minimal (Set.support_indicator_subset.trans inter_subset_right) isClosed_closedBall
  have per : periodizedSmear S η = (E ∩ radialCoreBall S z A).indicator 1 := by
    funext θ
    rw [chart_periodized S L left supp θ, himg]
    by_cases hθ : θ ∈ greenProjection S '' closedBall z A
    · obtain ⟨q, hq, rfl⟩ := hθ
      rw [indicator_of_mem (mem_image_of_mem _ hq), left q hq, hη]
      by_cases hE' : greenProjection S q ∈ E
      · rw [indicator_of_mem (show q ∈ F from ⟨hE', hq⟩),
          indicator_of_mem (show greenProjection S q ∈ E ∩ greenProjection S '' closedBall z A from
            ⟨hE', mem_image_of_mem _ hq⟩)]
        rfl
      · rw [indicator_of_notMem (fun h : q ∈ F => hE' h.1),
          indicator_of_notMem (fun h : greenProjection S q ∈
            E ∩ greenProjection S '' closedBall z A => hE' h.1)]
    · rw [indicator_of_notMem hθ, indicator_of_notMem
        (fun h : θ ∈ E ∩ greenProjection S '' closedBall z A => hθ h.2)]
  have hFfin : volume F ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  have hi : Integrable η volume := (integrable_indicator_iff hF).2 (integrableOn_const hFfin)
  have hc : HasCompactSupport η :=
    (isCompact_closedBall z A).of_isClosed_subset (isClosed_tsupport _) supp
  have hmeas : AEStronglyMeasurable (periodizedSmear S η) μcell := by
    rw [per]
    exact (measurable_const.indicator (hE.inter hV)).aestronglyMeasurable
  have key := integral_periodized_of_integrable S hi hc hmeas
  rw [per, integral_indicator_one (hE.inter hV), integral_indicator_one hF] at key
  exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hFfin).1 key).symm

/-- The one-electron region over a spatial set is a product with all spins. -/
theorem spinRegion_eq_prod (U : Set Cell) : spinRegion U = U ×ˢ (univ : Set (Fin 2)) := by
  ext q
  simp [spinRegion]

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-! ### The radius of the core fits in the cube -/

theorem t_nonneg : 0 ≤ w.D.t := by
  have := w.D.ht2; have := w.D.hr; linarith

theorem t_add_ell_le : w.D.t + w.D.ℓ ≤ 2*((2*W+2)*w.D.r+3*w.D.r) := by
  have h1 := w.D.ht.2; have h2 := w.ell_le; have h3 := w.D.hr; have h4 := d.hW
  nlinarith

theorem t_le_chart : w.D.t ≤ 2*((2*W+2)*w.D.r+3*w.D.r) := by
  have := w.t_add_ell_le; have := w.ell_pos; linarith

/-- The lattice vectors of the cube are at least as long as its side. -/
theorem cubeSide_le_injectivity : cubeSide W w.D.r ≤ 2 * greenInjectivityRadius w.cube := by
  obtain ⟨n, hn, hnorm⟩ := (greenInjectivityRadius_spec w.cube).2.1
  rw [← hnorm]
  have hL := w.cubeSide_pos
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := Function.ne_iff.mp hn
  have hcoord : (greenLatticeVector w.cube n) i = cubeSide W w.D.r * (n i : ℝ) := by
    simp [greenLatticeVector, fromCoord, cubeLattice, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : |(greenLatticeVector w.cube n) i| ≤ ‖greenLatticeVector w.cube n‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (greenLatticeVector w.cube n) i
  have h2 : (1 : ℝ) ≤ |(n i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi
  rw [hcoord, abs_mul, abs_of_pos hL] at h1
  nlinarith

theorem t_lt_cube : w.D.t < greenInjectivityRadius w.cube := by
  have h1 := w.cubeSide_le_injectivity
  have h2 := w.D.ht.2; have h3 := w.D.hr
  unfold cubeSide at h1
  nlinarith

/-! ### The one-particle coordinate map -/

/-- The image of the physical ball `closedBall z t` in the torus of the cube. -/
abbrev cubeCore : Set Cell := radialCoreBall w.cube w.D.z w.D.t

theorem measurableSet_cubeCore : MeasurableSet w.cubeCore :=
  measurableSet_radialCoreBall w.cube w.D.z w.D.t

/-- A measurable lift of the torus of the cube that inverts the projection on the physical
ball `closedBall z t`. -/
def cubeLift : Cell → Phys :=
  Classical.choose (windowGate_lift w.cube w.D.z w.t_nonneg w.t_lt_cube).2

theorem cubeLift_spec : Measurable w.cubeLift ∧
    (∀ x ∈ closedBall w.D.z w.D.t, w.cubeLift (greenProjection w.cube x) = x) ∧
    ∀ θ ∈ greenProjection w.cube '' closedBall w.D.z w.D.t,
      greenProjection w.cube (w.cubeLift θ) = θ ∧ w.cubeLift θ ∈ closedBall w.D.z w.D.t :=
  Classical.choose_spec (windowGate_lift w.cube w.D.z w.t_nonneg w.t_lt_cube).2

/-- The supercell lift inverts the projection on the physical ball `closedBall z t`. -/
theorem L_left {q : Phys} (hq : q ∈ closedBall w.D.z w.D.t) :
    w.L (greenProjection w.D.S q) = q :=
  w.left q (closedBall_subset_closedBall w.t_le_chart hq)

/-- The spatial coordinate map of the core into the torus of the cube. -/
def cubeChart (θ : Cell) : Cell := greenProjection w.cube (w.L θ)

/-- The spatial inverse of the coordinate map. -/
def cubeChartInv (θ : Cell) : Cell := greenProjection w.D.S (w.cubeLift θ)

theorem measurable_cubeChart : Measurable w.cubeChart :=
  (measurable_liftId w.cube).comp w.mL

theorem measurable_cubeChartInv : Measurable w.cubeChartInv :=
  (measurable_liftId w.D.S).comp w.cubeLift_spec.1

theorem cubeChart_projection {q : Phys} (hq : q ∈ closedBall w.D.z w.D.t) :
    w.cubeChart (greenProjection w.D.S q) = greenProjection w.cube q := by
  rw [cubeChart, w.L_left hq]

theorem cubeChartInv_cubeChart {θ : Cell} (hθ : θ ∈ w.core) :
    w.cubeChartInv (w.cubeChart θ) = θ := by
  obtain ⟨q, hq, rfl⟩ := hθ
  change w.cubeChartInv (w.cubeChart (greenProjection w.D.S q)) = greenProjection w.D.S q
  rw [w.cubeChart_projection hq, cubeChartInv, w.cubeLift_spec.2.1 q hq]

/-- **The spatial measure identity**: the coordinate map carries the supercell measure of the
core to the cube measure of the image of the ball. -/
theorem measurePreserving_cubeChart :
    MeasurePreserving w.cubeChart ((cellMeasure w.D.S).restrict w.core)
      ((cellMeasure w.cube).restrict w.cubeCore) := by
  refine ⟨w.measurable_cubeChart, ?_⟩
  have hS := map_greenProjection_closedBall w.D.S w.L w.D.z w.D.t (fun x hx => w.L_left hx)
  have hC := map_greenProjection_closedBall w.cube w.cubeLift w.D.z w.D.t w.cubeLift_spec.2.1
  change Measure.map w.cubeChart
    ((cellMeasure w.D.S).restrict (radialCoreBall w.D.S w.D.z w.D.t)) = _
  rw [← hS, Measure.map_map w.measurable_cubeChart
    (show Measurable (greenProjection w.D.S) from measurable_liftId w.D.S), ← hC]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with q hq
  exact w.cubeChart_projection hq

/-- The one-particle coordinate map: the spatial coordinate map, keeping the spin. -/
def cubeCoord (q : Cell × Fin 2) : Cell × Fin 2 := (w.cubeChart q.1, q.2)

/-- The inverse of the one-particle coordinate map. -/
def cubeCoordInv (q : Cell × Fin 2) : Cell × Fin 2 := (w.cubeChartInv q.1, q.2)

theorem measurable_cubeCoord : Measurable w.cubeCoord :=
  (w.measurable_cubeChart.comp measurable_fst).prodMk measurable_snd

theorem measurable_cubeCoordInv : Measurable w.cubeCoordInv :=
  (w.measurable_cubeChartInv.comp measurable_fst).prodMk measurable_snd

theorem cubeCoordInv_cubeCoord {q : Cell × Fin 2} (hq : q ∈ spinRegion w.core) :
    w.cubeCoordInv (w.cubeCoord q) = q :=
  Prod.ext (w.cubeChartInv_cubeChart hq) rfl

/-- **The one-particle measure identity**: the coordinate map carries the space–spin measure
of the core to the space–spin measure of the cube on the image of the ball. -/
theorem measurePreserving_cubeCoord :
    MeasurePreserving w.cubeCoord ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core))
      ((spaceSpinMeasure w.cube).restrict (spinRegion w.cubeCore)) := by
  rw [spinRegion_eq_prod, spinRegion_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
    ← Measure.restrict_prod_eq_prod_univ]
  exact w.measurePreserving_cubeChart.prod (MeasurePreserving.id _)

/-! ### The embedding of the inside configurations -/

section Region
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

local instance gradientEmbeddingFintypeIns (J : Finset (Fin w.D.N)) : Fintype (Ins J) :=
  Subtype.fintype (fun i => i ∈ J)
local instance gradientEmbeddingFintypeOut (J : Finset (Fin w.D.N)) : Fintype (Out J) :=
  Subtype.fintype (fun i => ¬i ∈ J)

/-- The coordinate map of the inside configurations of the block `Jn n` into the
`n`-particle configurations of the cube: the cube label `i` reads the inside label
`(Jn n).orderIsoOfFin (hJ n) i`. -/
def regionCoord (n : Fin (w.D.N + 1)) (u : Ins (Jn n) → Cell × Fin 2) : Fin n → Cell × Fin 2 :=
  fun i => w.cubeCoord (u ((Jn n).orderIsoOfFin (hJ n) i))

/-- The inverse of the coordinate map of the inside configurations. -/
def regionCoordInv (n : Fin (w.D.N + 1)) (v : Fin n → Cell × Fin 2) : Ins (Jn n) → Cell × Fin 2 :=
  fun i => w.cubeCoordInv (v (((Jn n).orderIsoOfFin (hJ n)).symm i))

theorem measurable_regionCoord (n : Fin (w.D.N + 1)) : Measurable (w.regionCoord Jn hJ n) :=
  measurable_pi_iff.mpr fun _ => w.measurable_cubeCoord.comp (measurable_pi_apply _)

theorem measurable_regionCoordInv (n : Fin (w.D.N + 1)) :
    Measurable (w.regionCoordInv Jn hJ n) :=
  measurable_pi_iff.mpr fun _ => w.measurable_cubeCoordInv.comp (measurable_pi_apply _)

/-- The coordinate map carries the inside measure of the block to the product of the
restricted space–spin measures of the cube. -/
theorem measurePreserving_regionCoord (n : Fin (w.D.N + 1)) :
    MeasurePreserving (w.regionCoord Jn hJ n)
      (insMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))
      (Measure.pi fun _ : Fin n => (spaceSpinMeasure w.cube).restrict (spinRegion w.cubeCore)) := by
  have h1 := measurePreserving_pi
    (fun _ : Ins (Jn n) => (spaceSpinMeasure w.D.S).restrict (spinRegion w.core))
    (fun _ : Ins (Jn n) => (spaceSpinMeasure w.cube).restrict (spinRegion w.cubeCore))
    (fun _ => w.measurePreserving_cubeCoord)
  have h2 := measurePreserving_arrowCongr'
    (fun _ : Ins (Jn n) => (spaceSpinMeasure w.cube).restrict (spinRegion w.cubeCore))
    (fun _ : Fin n => (spaceSpinMeasure w.cube).restrict (spinRegion w.cubeCore))
    ((Jn n).orderIsoOfFin (hJ n)).symm.toEquiv (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id _)
  exact h2.comp h1

/-- **The coordinate embedding of the inside configurations of the block `Jn n`** into the
`n`-particle configurations of the cube. -/
def regionEmbedding (n : Fin (w.D.N + 1)) :
    AeEmbedding (insMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))
      (fermionConfigMeasure w.cube n) where
  τ := w.regionCoord Jn hJ n
  σ := w.regionCoordInv Jn hJ n
  measurable_τ := w.measurable_regionCoord Jn hJ n
  measurable_σ := w.measurable_regionCoordInv Jn hJ n
  U := Set.pi univ fun _ => spinRegion w.cubeCore
  measurableSet_U :=
    MeasurableSet.univ_pi fun _ => measurableSet_spinRegion w.measurableSet_cubeCore
  map_eq := by
    rw [(w.measurePreserving_regionCoord Jn hJ n).map_eq]
    exact (Measure.restrict_pi_pi (fun _ : Fin n => spaceSpinMeasure w.cube)
      (fun _ => spinRegion w.cubeCore)).symm
  left_inv := by
    have hi (i : Ins (Jn n)) : ∀ᵐ u ∂insMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n),
        u i ∈ spinRegion w.core :=
      (Measure.quasiMeasurePreserving_eval
        (fun _ : Ins (Jn n) => (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)) i).ae
        (ae_restrict_mem (measurableSet_spinRegion w.measurableSet_core))
    filter_upwards [eventually_all.2 hi] with u hu
    funext i
    simp only [regionCoordInv, regionCoord, OrderIso.apply_symm_apply]
    exact w.cubeCoordInv_cubeCoord (hu i)

/-- **The inside transport into the cube**: the isometry of the full inside `L²` of the
block `Jn n` into the `n`-particle space of the cube, along the coordinate embedding. -/
def regionTransport (n : Fin (w.D.N + 1)) : w.RegionInFull Jn n →ₗᵢ[ℂ] SpaceSpinL2 w.cube n :=
  (w.regionEmbedding Jn hJ n).extend

/-- **The pulled-back plane wave.** The adjoint of the inside transport sends the plane wave
`p` of the cube to the plane wave evaluated at the coordinates of the inside labels. -/
theorem regionTransport_adjoint_ae (n : Fin (w.D.N + 1)) (p : CubeIndex n) :
    ⇑(((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p))
      =ᵐ[insMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n)]
      fun u => sectorModeValue w.cube p.1 p.2 (w.regionCoord Jn hJ n u) := by
  refine ((w.regionEmbedding Jn hJ n).adjoint_extend_ae (cubeBasis w.cube n p)).trans ?_
  rw [cubeBasis_apply]
  exact (w.regionEmbedding Jn hJ n).ae_comp_τ (sectorMode_apply_ae w.cube p.1 p.2)

end Region

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary
