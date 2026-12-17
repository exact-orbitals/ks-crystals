import ThermalCrystals.SharedCountCalibratedGradientEmbedding
import ThermalCrystals.SectorGradientH1

/-!
# The gradient transport of the physical block coordinates

This file proves `CalibratedWindow.RegionGradientTransport` from the count inequality of the
block maps: the fields `inner_tens₀` and `coeff` of `UnprojectedGradientTransport` for the
physical block coordinates `w.regionAPI Jn hJ`, with the inside transports
`w.regionTransport Jn hJ n` of `SharedCountCalibratedGradientEmbedding`.

* `RegionBlocks.inner_prodLp_orthogonalProjection` (**projection identity**): against a
  vector of `blockAsym`, a product `a ⊗ b` and the product of the antisymmetric part of `a`
  with `b` have the same inner product.
* `CalibratedWindow.regionBlock_translate_coeff`: the block image of a gated ket translated
  by `|s| ≤ ℓ` in one inside label, tested against a pulled-back plane wave, is the phase of
  the wave times the block image of the ket. The gated kets vanish where that label sits in
  the collar strip, and the supercell lift commutes with the translation on the core.
* `CalibratedWindow.regionBlock_gradient_coeff` (**Fourier identity**): the coefficient
  relation against the unprojected plane wave, the derivative at `s = 0` of the former.
* `CalibratedWindow.regionGradientTransport_of_count`: the gradient transport.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.RegionBlocks
open ProductHilbertBasis

open private antisymmetrizer_eq_zero_of_mem_orthogonal insideAntisymmetrizer_apply_of_mem
  inner_insideAntisymmetrizer insideAntisymmetrizer_prodLp from ThermalCrystals.RegionBlockAsym

section Projection
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
variable (ν : Measure α) [SigmaFinite ν] {O : Set α}

local instance gradientProjectionFintypeIns (J : Finset ι) : Fintype (Ins J) :=
  Subtype.fintype (fun i => i ∈ J)
local instance gradientProjectionFintypeOut (J : Finset ι) : Fintype (Out J) :=
  Subtype.fintype (fun i => ¬i ∈ J)

/-- **Projection identity.** Against a block vector that is antisymmetric in the inside
labels, a product `a ⊗ b` may be replaced by the product of the orthogonal projection of `a`
onto the antisymmetric inside space with `b`. -/
theorem inner_prodLp_orthogonalProjection (J : Finset ι) (a : Lp ℂ 2 (insMeasure ν O J))
    (b : Lp ℂ 2 (outMeasure ν O J)) {G : Lp ℂ 2 ((insMeasure ν O J).prod (outMeasure ν O J))}
    (hG : G ∈ blockAsym ν O J) :
    inner ℂ (prodLp a b) G =
      inner ℂ (prodLp (((asymL2 (Ins J) (ν.restrict O)).orthogonalProjectionOnto a :
        asymL2 (Ins J) (ν.restrict O)) : Lp ℂ 2 (insMeasure ν O J)) b) G := by
  set a' : Lp ℂ 2 (insMeasure ν O J) :=
    (((asymL2 (Ins J) (ν.restrict O)).orthogonalProjectionOnto a :
      asymL2 (Ins J) (ν.restrict O)) : Lp ℂ 2 (insMeasure ν O J))
  have hperp : a - a' ∈ (asymL2 (Ins J) (ν.restrict O))ᗮ :=
    (asymL2 (Ins J) (ν.restrict O)).sub_starProjection_mem_orthogonal a
  have h0 := antisymmetrizer_eq_zero_of_mem_orthogonal (Ins J) (ν.restrict O) hperp
  have h1 : inner ℂ (prodLp (a - a') b) G = 0 := by
    rw [← insideAntisymmetrizer_apply_of_mem ν J hG, ← inner_insideAntisymmetrizer,
      insideAntisymmetrizer_prodLp, h0,
      show prodLp (0 : Lp ℂ 2 (insMeasure ν O J)) b = 0 from (prodLpLeft b).map_zero,
      inner_zero_left]
  have h2 : prodLp a b = prodLp a' b + prodLp (a - a') b := by
    rw [← prodLp_add_left, add_sub_cancel]
  rw [h2, inner_add_left, h1, add_zero]

end Projection

end ThermalCrystals.RegionBlocks

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks BlobBudget BlockTransport

/-- The adjoint of an isometry restricted to a closed subspace is the adjoint of the
isometry followed by the orthogonal projection onto the subspace. -/
theorem adjoint_comp_subtypeₗᵢ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (K : Submodule ℂ E) [CompleteSpace K] (V : E →ₗᵢ[ℂ] F) (x : F) :
    ((V.comp K.subtypeₗᵢ).toContinuousLinearMap).adjoint x =
      K.orthogonalProjectionOnto ((V.toContinuousLinearMap).adjoint x) := by
  have h : (V.comp K.subtypeₗᵢ).toContinuousLinearMap = V.toContinuousLinearMap ∘L K.subtypeL :=
    rfl
  rw [h, ContinuousLinearMap.adjoint_comp, K.adjoint_subtypeL]
  rfl

/-- The lattice projection is additive. -/
theorem greenProjection_add_vec (S : Lattice) (u v : Phys) :
    greenProjection S (u + v) = greenProjection S u + greenProjection S v := by
  have h1 : toCoord S (u + v) = toCoord S u + toCoord S v := by
    simp only [toCoord]
    rw [← Matrix.mulVec_add]
    rfl
  have h2 (a b : Fin 3 → ℝ) : toCell (a + b) = toCell a + toCell b := by
    funext i
    simp [toCell]
  change toCell (toCoord S (u + v)) = toCell (toCoord S u) + toCell (toCoord S v)
  rw [h1, h2]

theorem greenProjection_zero_vec (S : Lattice) : greenProjection S 0 = 0 := by
  have h := greenProjection_add_vec S 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- A translation of one electron along one axis moves that electron only. -/
theorem sectorDisplace_axis_same {N : ℕ} (S : Lattice) (l : Fin N) (j : Fin 3) (s : ℝ)
    (x : SectorConfig N) :
    sectorDisplace S (sectorAxis l j s) x l =
      (greenProjection S (s • EuclideanSpace.single j (1 : ℝ)) + (x l).1, (x l).2) := by
  simp only [sectorDisplace, sectorAxis, Pi.single_eq_same]
  rfl

theorem sectorDisplace_axis_ne {N : ℕ} (S : Lattice) {l k : Fin N} (h : k ≠ l) (j : Fin 3)
    (s : ℝ) (x : SectorConfig N) : sectorDisplace S (sectorAxis l j s) x k = x k := by
  have h0 : toCell (toCoord S (0 : Phys)) = 0 := greenProjection_zero_vec S
  simp only [sectorDisplace, sectorAxis, Pi.single_eq_of_ne h, h0, zero_add]

theorem norm_axis_vec (j : Fin 3) (s : ℝ) : ‖s • EuclideanSpace.single j (1 : ℝ)‖ = |s| := by
  rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

open private blockInsertA blockInsertA_ae inner_blockInsertA blockMeasurePreservingA from
  ThermalCrystals.RegionBlockAsym
open private sectorModeValue_displace from ThermalCrystals.SectorKinetic

/-! ### Small translations of the core -/

/-- The supercell lift commutes with translations shorter than the collar width on the
core. -/
theorem L_translate {θ : Cell} (hθ : θ ∈ w.core) {v : Phys} (hv : ‖v‖ ≤ w.D.ℓ) :
    w.L (greenProjection w.D.S v + θ) = w.L θ + v := by
  obtain ⟨q, hq, rfl⟩ := hθ
  change w.L (greenProjection w.D.S v + greenProjection w.D.S q) =
    w.L (greenProjection w.D.S q) + v
  rw [w.L_left hq, ← greenProjection_add_vec, add_comm v q]
  refine w.left (q + v) ?_
  rw [mem_closedBall, dist_eq_norm] at hq ⊢
  have h1 : ‖q + v - w.D.z‖ ≤ ‖q - w.D.z‖ + ‖v‖ := by
    have e : q + v - w.D.z = (q - w.D.z) + v := by abel
    rw [e]
    exact norm_add_le _ _
  have h2 := w.t_add_ell_le
  linarith

/-- A translation shorter than the collar width keeps a point inside or outside the core,
unless the translated point has a lift in the collar strip `|‖y - z‖ - t| ≤ ℓ`. -/
theorem core_translate_or_collar (θ : Cell) {v : Phys} (hv : ‖v‖ ≤ w.D.ℓ) :
    (∃ y : Phys, greenProjection w.D.S y = greenProjection w.D.S v + θ ∧
      |‖y - w.D.z‖ - w.D.t| ≤ w.D.ℓ) ∨
    (greenProjection w.D.S v + θ ∈ w.core ↔ θ ∈ w.core) := by
  have hℓ := w.ell_pos
  by_cases h1 : θ ∈ w.core
  · by_cases h2 : greenProjection w.D.S v + θ ∈ w.core
    · exact Or.inr ⟨fun _ => h1, fun _ => h2⟩
    · left
      obtain ⟨q, hq, rfl⟩ := h1
      have hlift : greenProjection w.D.S (q + v) =
          greenProjection w.D.S v + greenProjection w.D.S q := by
        rw [greenProjection_add_vec, add_comm]
      refine ⟨q + v, hlift, ?_⟩
      have hout : q + v ∉ closedBall w.D.z w.D.t := fun hmem => h2 ⟨q + v, hmem, hlift⟩
      rw [mem_closedBall, dist_eq_norm] at hq hout
      have h3 : ‖q + v - w.D.z‖ ≤ ‖q - w.D.z‖ + ‖v‖ := by
        have e : q + v - w.D.z = (q - w.D.z) + v := by abel
        rw [e]
        exact norm_add_le _ _
      rw [abs_le]
      constructor <;> linarith
  · by_cases h2 : greenProjection w.D.S v + θ ∈ w.core
    · left
      obtain ⟨q', hq', hθ'⟩ := h2
      refine ⟨q', hθ', ?_⟩
      have hlift : greenProjection w.D.S (q' - v) = θ := by
        have h3 : greenProjection w.D.S (q' - v) + greenProjection w.D.S v =
            greenProjection w.D.S q' := by
          rw [← greenProjection_add_vec, sub_add_cancel]
        have h4 : greenProjection w.D.S q' = θ + greenProjection w.D.S v := by
          rw [add_comm]
          exact hθ'
        exact add_right_cancel (h3.trans h4)
      have hout : q' - v ∉ closedBall w.D.z w.D.t := fun hmem => h1 ⟨q' - v, hmem, hlift⟩
      rw [mem_closedBall, dist_eq_norm] at hq' hout
      have h3 : ‖q' - v - w.D.z‖ ≤ ‖q' - w.D.z‖ + ‖v‖ := by
        have e : q' - v - w.D.z = (q' - w.D.z) - v := by abel
        rw [e]
        exact norm_sub_le _ _
      rw [abs_le]
      constructor <;> linarith
    · exact Or.inr ⟨fun h => absurd h h2, fun h => absurd h h1⟩

/-- **The gated kets vanish on the collar strip.** Almost everywhere, a gated ket vanishes
when some electron has a lift in the strip `|‖y - z‖ - t| ≤ ℓ`. -/
theorem gatedKet_collar_ae (m : ℕ) :
    ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N, ∀ (k : Fin w.D.N) (y : Phys),
      greenProjection w.D.S y = (x k).1 → |‖y - w.D.z‖ - w.D.t| ≤ w.D.ℓ →
        w.gatedKet m x = 0 := by
  have hv : ⇑(w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le m)
      =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.gate x : ℂ) * w.D.B.ψ m x := by
    rw [gatedKet_eq_mult]
    exact GateKinetic.mult_ae _ _ _
  filter_upwards [hv] with x h1 k y hy hc
  change w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le m x = 0
  rw [h1, w.gate_eq_zero_of_collar x k y hy hc]
  simp

/-! ### The inserted plane wave and its translation -/

section Region
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

local instance gradientCoeffFintypeIns (J : Finset (Fin w.D.N)) : Fintype (Ins J) :=
  Subtype.fintype (fun i => i ∈ J)
local instance gradientCoeffFintypeOut (J : Finset (Fin w.D.N)) : Fintype (Out J) :=
  Subtype.fintype (fun i => ¬i ∈ J)

/-- A pointwise representative of the block product of a pulled-back plane wave and an
exterior function, inserted on the block `Jn n` and zero elsewhere. -/
def waveInsert (n : Fin (w.D.N + 1)) (p : CubeIndex n) (b : (Out (Jn n) → Cell × Fin 2) → ℂ) :
    SectorConfig w.D.N → ℂ :=
  (block (spinRegion w.core) (Jn n)).indicator fun x =>
    sectorModeValue w.cube p.1 p.2 (w.regionCoord Jn hJ n fun i => x i) * b fun i => x i

/-- The inserted block product of the pulled-back plane wave is `waveInsert`. -/
theorem waveInsert_ae (n : Fin (w.D.N + 1)) (p : CubeIndex n)
    (b : Lp ℂ 2 (outMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))) :
    ⇑(blockInsertA (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core) (Jn n)
        (ProductHilbertBasis.prodLp
          (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b))
      =ᵐ[fermionConfigMeasure w.D.S w.D.N] w.waveInsert Jn hJ n p b := by
  have hO := measurableSet_spinRegion w.measurableSet_core
  refine (blockInsertA_ae _ hO (Jn n) _).trans ?_
  refine (ae_eq_restrict_iff_indicator_ae_eq (measurableSet_block_pi hO (Jn n))).mp ?_
  have hmp := blockMeasurePreservingA (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n)
  have ha := Measure.quasiMeasurePreserving_fst
    (μ := insMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))
    (ν := outMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n)) |>.ae_eq_comp
      (w.regionTransport_adjoint_ae Jn hJ n p)
  have hp := ProductHilbertBasis.prodLp_ae
    (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b
  have hz : ⇑(ProductHilbertBasis.prodLp
      (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b)
      =ᵐ[(insMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n)).prod
        (outMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))]
      fun z => sectorModeValue w.cube p.1 p.2 (w.regionCoord Jn hJ n z.1) * b z.2 := by
    filter_upwards [hp, ha] with z h1 h2
    simp only [Function.comp_apply] at h2
    rw [h1, h2]
  exact hmp.quasiMeasurePreserving.ae_eq_comp hz

/-- Translating one inside label inside the core translates its cube coordinate. -/
theorem regionCoord_displace (n : Fin (w.D.N + 1)) (i₀ : Fin n) (j : Fin 3) {s : ℝ}
    (hs : |s| ≤ w.D.ℓ) (x : SectorConfig w.D.N)
    (hx : (x ((Jn n).orderEmbOfFin (hJ n) i₀)).1 ∈ w.core) :
    (w.regionCoord Jn hJ n fun i =>
      sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i₀) j s) x i) =
      sectorDisplace w.cube (sectorAxis i₀ j s) (w.regionCoord Jn hJ n fun i => x i) := by
  have hv : ‖s • EuclideanSpace.single j (1 : ℝ)‖ ≤ w.D.ℓ := by rw [norm_axis_vec]; exact hs
  funext i
  change w.cubeCoord (sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i₀) j s) x
    ((Jn n).orderEmbOfFin (hJ n) i)) = _
  by_cases hi : i = i₀
  · rw [hi, sectorDisplace_axis_same, sectorDisplace_axis_same]
    change (greenProjection w.cube (w.L
        (greenProjection w.D.S (s • EuclideanSpace.single j (1 : ℝ)) +
          (x ((Jn n).orderEmbOfFin (hJ n) i₀)).1)), (x ((Jn n).orderEmbOfFin (hJ n) i₀)).2) =
      (greenProjection w.cube (s • EuclideanSpace.single j (1 : ℝ)) +
        greenProjection w.cube (w.L (x ((Jn n).orderEmbOfFin (hJ n) i₀)).1),
        (x ((Jn n).orderEmbOfFin (hJ n) i₀)).2)
    rw [w.L_translate hx hv, greenProjection_add_vec, add_comm]
  · have hne : (Jn n).orderEmbOfFin (hJ n) i ≠ (Jn n).orderEmbOfFin (hJ n) i₀ :=
      fun h => hi (((Jn n).orderEmbOfFin (hJ n)).injective h)
    rw [sectorDisplace_axis_ne w.D.S hne, sectorDisplace_axis_ne w.cube hi]
    rfl

/-- **The inserted plane wave under a short translation of an inside label.** Either the
translated label has a lift in the collar strip, or the inserted wave picks up the phase of
the plane wave. -/
theorem waveInsert_displace (n : Fin (w.D.N + 1)) (i₀ : Fin n) (j : Fin 3) (p : CubeIndex n)
    (b : (Out (Jn n) → Cell × Fin 2) → ℂ) {s : ℝ} (hs : |s| ≤ w.D.ℓ) (x : SectorConfig w.D.N) :
    (∃ y : Phys, greenProjection w.D.S y =
        (sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i₀) j s) x
          ((Jn n).orderEmbOfFin (hJ n) i₀)).1 ∧ |‖y - w.D.z‖ - w.D.t| ≤ w.D.ℓ) ∨
    w.waveInsert Jn hJ n p b
        (sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i₀) j s) x) =
      sectorPhase w.cube p.2 (sectorAxis i₀ j s) * w.waveInsert Jn hJ n p b x := by
  have hlJ : (Jn n).orderEmbOfFin (hJ n) i₀ ∈ Jn n := Finset.orderEmbOfFin_mem _ _ _
  have hv : ‖s • EuclideanSpace.single j (1 : ℝ)‖ ≤ w.D.ℓ := by rw [norm_axis_vec]; exact hs
  have hsame := sectorDisplace_axis_same w.D.S ((Jn n).orderEmbOfFin (hJ n) i₀) j s x
  have hne : ∀ k, k ≠ (Jn n).orderEmbOfFin (hJ n) i₀ →
      sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i₀) j s) x k = x k :=
    fun k hk => sectorDisplace_axis_ne w.D.S hk j s x
  rcases w.core_translate_or_collar (x ((Jn n).orderEmbOfFin (hJ n) i₀)).1 hv with
    ⟨y, hy, hc⟩ | hiff
  · left
    exact ⟨y, by rw [hsame]; exact hy, hc⟩
  right
  have hblock : sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i₀) j s) x ∈
      block (spinRegion w.core) (Jn n) ↔ x ∈ block (spinRegion w.core) (Jn n) := by
    refine forall_congr' fun k => ?_
    by_cases hk : k = (Jn n).orderEmbOfFin (hJ n) i₀
    · rw [hk, hsame]
      exact iff_congr hiff Iff.rfl
    · rw [hne k hk]
  unfold waveInsert
  by_cases hb : x ∈ block (spinRegion w.core) (Jn n)
  · have hxl : (x ((Jn n).orderEmbOfFin (hJ n) i₀)).1 ∈ w.core := (hb _).mpr hlJ
    have hout : (fun i : Out (Jn n) =>
        sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i₀) j s) x i) =
        fun i : Out (Jn n) => x i :=
      funext fun i => hne i (fun h => i.2 (h ▸ hlJ))
    rw [indicator_of_mem hb, indicator_of_mem (hblock.mpr hb), hout,
      w.regionCoord_displace Jn hJ n i₀ j hs x hxl, sectorModeValue_displace]
    ring
  · rw [indicator_of_notMem hb, indicator_of_notMem (fun h => hb (hblock.mp h)), mul_zero]

/-! ### The coefficient relation against the unprojected plane wave -/

/-- **The block image of a translated gated ket against a pulled-back plane wave.** For
`|s| ≤ ℓ`, translating a gated ket by `s` along axis `j` of the inside label
`(Jn n).orderEmbOfFin (hJ n) i` multiplies its block coefficient against the plane wave `p`
pulled back to the full inside `L²` by the phase of the wave in the cube label `i`. -/
theorem regionBlock_translate_coeff (n : Fin (w.D.N + 1)) (m : ℕ) (i : Fin n) (j : Fin 3)
    (p : CubeIndex n)
    (b : Lp ℂ 2 (outMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))) {s : ℝ}
    (hs : |s| ≤ w.D.ℓ) :
    inner ℂ (ProductHilbertBasis.prodLp
        (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b)
      (blockRestrict (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core)
        (Jn n) (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s)
          (w.gatedKet m))) =
    sectorPhase w.cube p.2 (sectorAxis i j s) *
      inner ℂ (ProductHilbertBasis.prodLp
          (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b)
        (blockRestrict (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core)
          (Jn n) (w.gatedKet m)) := by
  rw [← inner_blockInsertA, ← inner_blockInsertA]
  set Q : SpaceSpinL2 w.D.S w.D.N :=
    blockInsertA (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core) (Jn n)
      (ProductHilbertBasis.prodLp
        (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b)
  set c := sectorPhase w.cube p.2 (sectorAxis i j s) with hcdef
  have hD := sectorDisplace_preserving w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s)
  have hQ : ⇑Q =ᵐ[fermionConfigMeasure w.D.S w.D.N] w.waveInsert Jn hJ n p b :=
    w.waveInsert_ae Jn hJ n p b
  have hTQ : ⇑(sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) Q)
      =ᵐ[fermionConfigMeasure w.D.S w.D.N]
      ⇑Q ∘ sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) :=
    Lp.coeFn_compMeasurePreserving Q hD
  have hTφ : ⇑(sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s)
      (w.gatedKet m)) =ᵐ[fermionConfigMeasure w.D.S w.D.N]
      ⇑(w.gatedKet m) ∘ sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) :=
    Lp.coeFn_compMeasurePreserving (w.gatedKet m) hD
  have key : conj c * inner ℂ Q
      (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) (w.gatedKet m)) =
      inner ℂ (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) Q)
        (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s)
          (w.gatedKet m)) := by
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hQ, hTQ, hD.quasiMeasurePreserving.ae_eq_comp hQ, hTφ,
      hD.quasiMeasurePreserving.ae (w.gatedKet_collar_ae m)] with x h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h2 h3 h4
    rw [h1, h2, h3, h4]
    rcases w.waveInsert_displace Jn hJ n i j p b hs x with ⟨y, hy, hc⟩ | hph
    · rw [h5 _ y hy hc]
      simp
    · rw [hph]
      simp only [RCLike.inner_apply, map_mul]
      ring
  have hcc : c * conj c = 1 := by
    have hp : ‖c‖ = 1 := by
      simp [hcdef, sectorPhase, Lattice.lift, norm_prod, norm_mFourier_apply]
    rw [Complex.mul_conj']
    simp [hp]
  rw [(sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s)).inner_map_map]
    at key
  rw [← key, ← mul_assoc, hcc, one_mul]

/-- **Fourier identity (the unprojected coefficient relation).** Against the plane wave `p`
of the cube pulled back to the full inside `L²` of the block `Jn n`, tensored with any
exterior vector, the block image of the gradient of a gated ket in the inside label
`(Jn n).orderEmbOfFin (hJ n) i` is `i k_p` times the block image of the ket, with `k_p` the
cube momentum of the label `i`. -/
theorem regionBlock_gradient_coeff (n : Fin (w.D.N + 1)) (m : ℕ) (i : Fin n) (j : Fin 3)
    (p : CubeIndex n) (y : BlockOut w.D.S w.core Jn n) :
    inner ℂ (w.regionFullTens Jn n
        (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y)
      ((w.regionAPI Jn hJ).R n
        (sectorGradient w.D.S (w.gatedKet m) ((Jn n).orderEmbOfFin (hJ n) i) j)) =
    (Complex.I * (cubeMomentum w.cubeSide_pos p i j : ℂ)) *
      inner ℂ (w.regionFullTens Jn n
          (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y)
        ((w.regionAPI Jn hJ).R n (w.gatedKet m)) := by
  set P := w.regionFullTens Jn n
    (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y
  let Ψ : SpaceSpinL2 w.D.S w.D.N →L[ℂ] ℂ := (innerSL ℂ P).comp ((w.regionAPI Jn hJ).R n)
  have hH1 := w.gatedKet_memH1 m
  have hd := hasDerivAt_sectorTranslate w.D.S (w.gatedKet m) hH1
    ((Jn n).orderEmbOfFin (hJ n) i) j
  rw [← sectorGradient_eq_hardySectorGradient w.D.S (w.gatedKet m) hH1] at hd
  have h1 : HasDerivAt (fun s : ℝ => Ψ (sectorTranslate w.D.S
      (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) (w.gatedKet m)))
      (Ψ (sectorGradient w.D.S (w.gatedKet m) ((Jn n).orderEmbOfFin (hJ n) i) j)) 0 :=
    (Ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 : (fun s : ℝ => Ψ (sectorTranslate w.D.S
      (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) (w.gatedKet m))) =ᶠ[𝓝 0]
      fun s : ℝ => sectorPhase w.cube p.2 (sectorAxis i j s) * Ψ (w.gatedKet m) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) w.ell_pos] with s hs
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hs
    have ht := w.regionBlock_translate_coeff Jn hJ n m i j p
      (y : Lp ℂ 2 (outMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))) hs
    change inner ℂ P (blockR w.D.S w.measurableSet_core Jn n _) =
      _ * inner ℂ P (blockR w.D.S w.measurableSet_core Jn n _)
    rw [blockR_apply, blockR_apply, inner_smul_right, inner_smul_right]
    change _ * inner ℂ (ProductHilbertBasis.prodLp _ _) _ =
      _ * (_ * inner ℂ (ProductHilbertBasis.prodLp _ _) _)
    rw [ht]
    ring
  have h3 : HasDerivAt
      (fun s : ℝ => sectorPhase w.cube p.2 (sectorAxis i j s) * Ψ (w.gatedKet m))
      (Complex.I * (w.cube.momentum 0 (p.2 i) j : ℂ) * Ψ (w.gatedKet m)) 0 :=
    (sectorPhase_axis_deriv w.cube p.2 i j).mul_const _
  exact h1.unique (h3.congr_of_eventuallyEq h2)

/-- **Projection identity for the block coordinates.** Against the block image of a gated
ket, the plane wave pulled back to the full inside `L²` and the plane wave pulled back to the
antisymmetric inside space of the block coordinates have the same coefficient: the second
wave is the orthogonal projection of the first, and the block image is antisymmetric in the
inside labels. -/
theorem regionBlock_projection_coeff (n : Fin (w.D.N + 1)) (m : ℕ) (p : CubeIndex n)
    (y : BlockOut w.D.S w.core Jn n) :
    inner ℂ (w.regionFullTens Jn n
        (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y)
      ((w.regionAPI Jn hJ).R n (w.gatedKet m)) =
    inner ℂ ((w.regionAPI Jn hJ).tens n
        ((((w.regionTransport Jn hJ n).comp (asymL2 (Ins (Jn n))
          ((spaceSpinMeasure w.D.S).restrict
            (spinRegion w.core))).subtypeₗᵢ).toContinuousLinearMap).adjoint
              (cubeBasis w.cube n p)) y)
      ((w.regionAPI Jn hJ).R n (w.gatedKet m)) := by
  have hG : (w.regionAPI Jn hJ).R n (w.gatedKet m) ∈
      blockAsym (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n) :=
    Submodule.smul_mem _ _ (blockRestrict_mem_blockAsym (spaceSpinMeasure w.D.S)
      (measurableSet_spinRegion w.measurableSet_core) (Jn n)
      (fermion_mem_asymL2 w.D.S (w.gatedKet_mem_fermion m)))
  rw [adjoint_comp_subtypeₗᵢ]
  exact inner_prodLp_orthogonalProjection (spaceSpinMeasure w.D.S) (Jn n) _ _ hG

/-- **Gradient transport of the physical block coordinates**, from the count inequality of
the block maps. The inside transports are `w.regionTransport Jn hJ n` and the inside label
of the cube label `i` is `(Jn n).orderEmbOfFin (hJ n) i`. -/
theorem regionGradientTransport_of_count
    (hcount : ∀ m : ℕ,
      ∑ n : Fin (w.D.N + 1), ∑ i : Fin (n : ℕ), ∑ j : Fin 3,
        ‖(w.regionAPI Jn hJ).R n (sectorGradient w.D.S (w.gatedKet m)
          ((Jn n).orderEmbOfFin (hJ n) i) j)‖^2 ≤
      ∑ i : Fin w.D.N, ∑ j : Fin 3,
        ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          ‖(sectorGradient w.D.S (w.gatedKet m) i j : SectorConfig w.D.N → ℂ) x‖^2
            ∂fermionConfigMeasure w.D.S w.D.N) :
    w.RegionGradientTransport Jn hJ := by
  refine ⟨fun n => w.regionTransport Jn hJ n, ⟨{
    inner_tens₀ := fun n a b a' b' => Compression.inner_prodLp _ _ _ _ _
    lab := fun n i => (Jn n).orderEmbOfFin (hJ n) i
    coeff := ?_
    count := hcount }⟩⟩
  intro n m i j p y
  rw [w.regionBlock_gradient_coeff Jn hJ n m i j p y,
    w.regionBlock_projection_coeff Jn hJ n m p y]

end Region

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary
