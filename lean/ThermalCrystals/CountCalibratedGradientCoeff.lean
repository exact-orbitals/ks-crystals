module

public import ThermalCrystals.CountCalibratedGradientEmbedding
public import ThermalCrystals.SectorGradientH1

/-! # The gradient in block coordinates, against plane waves

The postselected eigenfunctions vanish when an inside electron is within `ℓ` of the sphere of
radius `t`. Translating such an electron by at most `ℓ` therefore multiplies the overlap of the
block image with a plane wave of the enclosing cube by the phase of the wave. The derivative at
zero gives the Fourier identity for the gradient in each inside label, and with it the gradient
transport of the block coordinates. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.RegionBlocks
open ProductHilbertBasis


section Projection
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
variable (ν : Measure α) [SigmaFinite ν] {O : Set α}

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

namespace ThermalCrystals.Interacting
open RegionBlocks Crowding BlockTransport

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

/-- A translation of one electron along one axis moves that electron only. -/
theorem sectorDisplace_axis_same {N : ℕ} (S : Lattice) (l : Fin N) (j : Fin 3) (s : ℝ)
    (x : SectorConfig N) :
    sectorDisplace S (sectorAxis l j s) x l =
      (greenProjection S (s • EuclideanSpace.single j (1 : ℝ)) + (x l).1, (x l).2) := by
  simp only [sectorDisplace, sectorAxis, Pi.single_eq_same]
  rfl

theorem sectorDisplace_axis_ne {N : ℕ} (S : Lattice) {l k : Fin N} (h : k ≠ l) (j : Fin 3)
    (s : ℝ) (x : SectorConfig N) : sectorDisplace S (sectorAxis l j s) x k = x k := by
  have h0 : toCell (toCoord S (0 : Phys)) = 0 := greenProjection_zero S
  simp only [sectorDisplace, sectorAxis, Pi.single_eq_of_ne h, h0, zero_add]

theorem norm_axis_vec (j : Fin 3) (s : ℝ) : ‖s • EuclideanSpace.single j (1 : ℝ)‖ = |s| := by
  rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)


/-! ### Small translations of the core -/

/-- The supercell lift commutes with translations shorter than the width of the strip on the
core. -/
theorem L_translate {θ : Cell} (hθ : θ ∈ w.core) {v : Phys} (hv : ‖v‖ ≤ w.D.ℓ) :
    w.L (greenProjection w.D.S v + θ) = w.L θ + v := by
  obtain ⟨q, hq, rfl⟩ := hθ
  change w.L (greenProjection w.D.S v + greenProjection w.D.S q) =
    w.L (greenProjection w.D.S q) + v
  rw [w.L_left hq, ← greenProjection_add, add_comm v q]
  refine w.left (q + v) ?_
  rw [mem_closedBall, dist_eq_norm] at hq ⊢
  have h1 : ‖q + v - w.D.z‖ ≤ ‖q - w.D.z‖ + ‖v‖ := by
    have e : q + v - w.D.z = (q - w.D.z) + v := by abel
    rw [e]
    exact norm_add_le _ _
  have h2 := w.t_add_ell_le
  linarith

/-- A translation shorter than the width of the strip keeps a point inside or outside the core,
unless the translated point has a lift in the strip around the sphere `|‖y - z‖ - t| ≤ ℓ`. -/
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
        rw [greenProjection_add, add_comm]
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
          rw [← greenProjection_add, sub_add_cancel]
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

/-- **The truncated eigenfunctions vanish on the strip around the sphere.** Almost everywhere, a
truncated eigenfunction vanishes when some electron has a lift in the strip `|‖y - z‖ - t| ≤ ℓ`. -/
theorem truncatedEigenfunction_collar_ae (m : ℕ) :
    ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N, ∀ (k : Fin w.D.N) (y : Phys),
      greenProjection w.D.S y = (x k).1 → |‖y - w.D.z‖ - w.D.t| ≤ w.D.ℓ →
        w.D.level m x = 0 := by
  have hv : ⇑(w.D.B.radialTruncatedEigenfunction w.D.cutoff w.D.cutoff.continuous.measurable w.D.cutoff_le m)
      =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.cutoff x : ℂ) * w.D.B.ψ m x := by
    rw [truncatedEigenfunction_eq_mult]
    exact SmoothMultiplier.mult_ae _ _ _
  filter_upwards [hv] with x h1 k y hy hc
  change w.D.B.radialTruncatedEigenfunction w.D.cutoff w.D.cutoff.continuous.measurable w.D.cutoff_le m x = 0
  rw [h1, w.cutoff_eq_zero_of_collar x k y hy hc]
  simp

/-! ### The inserted plane wave and its translation -/

section Region
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

/-- A pointwise representative of the block product of a pulled-back plane wave and an
exterior function, inserted on the block `Jn n` and zero elsewhere. -/
def waveInsert (n : Fin (w.D.N + 1)) (p : SectorIndex n) (b : (Out (Jn n) → Cell × Fin 2) → ℂ) :
    SectorConfig w.D.N → ℂ :=
  (block (spinRegion w.core) (Jn n)).indicator fun x =>
    sectorModeValue w.cube p.1 p.2 (w.regionCoord Jn hJ n fun i => x i) * b fun i => x i

/-- The inserted block product of the pulled-back plane wave is `waveInsert`. -/
theorem waveInsert_ae (n : Fin (w.D.N + 1)) (p : SectorIndex n)
    (b : Lp ℂ 2 (outMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))) :
    ⇑(blockInsert (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core) (Jn n)
        (ProductHilbertBasis.prodLp
          (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b))
      =ᵐ[fermionConfigMeasure w.D.S w.D.N] w.waveInsert Jn hJ n p b := by
  have hO := measurableSet_spinRegion w.measurableSet_core
  refine (blockInsert_ae _ hO (Jn n) _).trans ?_
  refine (ae_eq_restrict_iff_indicator_ae_eq (measurableSet_block_pi hO (Jn n))).mp ?_
  have hmp := blockMeasurePreserving (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n)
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
    rw [w.L_translate hx hv, greenProjection_add, add_comm]
  · have hne : (Jn n).orderEmbOfFin (hJ n) i ≠ (Jn n).orderEmbOfFin (hJ n) i₀ :=
      fun h => hi (((Jn n).orderEmbOfFin (hJ n)).injective h)
    rw [sectorDisplace_axis_ne w.D.S hne, sectorDisplace_axis_ne w.cube hi]
    rfl

/-- **The inserted plane wave under a short translation of an inside label.** Either the translated
label has a lift in the strip around the sphere, or the inserted wave picks up the phase of the
plane wave. -/
theorem waveInsert_displace (n : Fin (w.D.N + 1)) (i₀ : Fin n) (j : Fin 3) (p : SectorIndex n)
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

/-! ### Overlaps with plane waves -/

/-- **The block image of a translated truncated eigenfunction against a pulled-back plane wave.**
For `|s| ≤ ℓ`, translating a truncated eigenfunction by `s` along axis `j` of the inside label
`(Jn n).orderEmbOfFin (hJ n) i` multiplies its block coefficient against the plane wave `p` pulled
back to the full inside `L²` by the phase of the wave in the cube label `i`. -/
theorem regionBlock_translate_coeff (n : Fin (w.D.N + 1)) (m : ℕ) (i : Fin n) (j : Fin 3)
    (p : SectorIndex n)
    (b : Lp ℂ 2 (outMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))) {s : ℝ}
    (hs : |s| ≤ w.D.ℓ) :
    inner ℂ (ProductHilbertBasis.prodLp
        (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b)
      (blockRestrict (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core)
        (Jn n) (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s)
          (w.D.level m))) =
    sectorPhase w.cube p.2 (sectorAxis i j s) *
      inner ℂ (ProductHilbertBasis.prodLp
          (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) b)
        (blockRestrict (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core)
          (Jn n) (w.D.level m)) := by
  rw [← inner_blockInsert, ← inner_blockInsert]
  set Q : SpaceSpinL2 w.D.S w.D.N :=
    blockInsert (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core) (Jn n)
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
      (w.D.level m)) =ᵐ[fermionConfigMeasure w.D.S w.D.N]
      ⇑(w.D.level m) ∘ sectorDisplace w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) :=
    Lp.coeFn_compMeasurePreserving (w.D.level m) hD
  have key : conj c * inner ℂ Q
      (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) (w.D.level m)) =
      inner ℂ (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) Q)
        (sectorTranslate w.D.S (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s)
          (w.D.level m)) := by
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hQ, hTQ, hD.quasiMeasurePreserving.ae_eq_comp hQ, hTφ,
      hD.quasiMeasurePreserving.ae (w.truncatedEigenfunction_collar_ae m)] with x h1 h2 h3 h4 h5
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

/-- **Fourier identity (the unprojected coefficient relation).** Against the plane wave `p` of the
cube pulled back to the full inside `L²` of the block `Jn n`, tensored with any exterior vector, the
block image of the gradient of a truncated eigenfunction in the inside label
`(Jn n).orderEmbOfFin (hJ n) i` is `i k_p` times the block image of the eigenfunction, with `k_p`
the cube momentum of the label `i`. -/
theorem regionBlock_gradient_coeff (n : Fin (w.D.N + 1)) (m : ℕ) (i : Fin n) (j : Fin 3)
    (p : SectorIndex n) (y : BlockOut w.D.S w.core Jn n) :
    inner ℂ (w.regionFullTens Jn n
        (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y)
      ((w.regionCoordinates Jn hJ).R n
        (sectorGradient w.D.S (w.D.level m) ((Jn n).orderEmbOfFin (hJ n) i) j)) =
    (Complex.I * (cubeMomentum w.cubeSide_pos p i j : ℂ)) *
      inner ℂ (w.regionFullTens Jn n
          (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y)
        ((w.regionCoordinates Jn hJ).R n (w.D.level m)) := by
  set P := w.regionFullTens Jn n
    (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y
  let Ψ : SpaceSpinL2 w.D.S w.D.N →L[ℂ] ℂ := (innerSL ℂ P).comp ((w.regionCoordinates Jn hJ).R n)
  have hH1 := w.truncatedEigenfunction_memH1 m
  have hd := hasDerivAt_sectorTranslate w.D.S (w.D.level m) hH1
    ((Jn n).orderEmbOfFin (hJ n) i) j
  rw [← sectorGradient_eq_hardySectorGradient w.D.S (w.D.level m) hH1] at hd
  have h1 : HasDerivAt (fun s : ℝ => Ψ (sectorTranslate w.D.S
      (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) (w.D.level m)))
      (Ψ (sectorGradient w.D.S (w.D.level m) ((Jn n).orderEmbOfFin (hJ n) i) j)) 0 :=
    (Ψ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 : (fun s : ℝ => Ψ (sectorTranslate w.D.S
      (sectorAxis ((Jn n).orderEmbOfFin (hJ n) i) j s) (w.D.level m))) =ᶠ[𝓝 0]
      fun s : ℝ => sectorPhase w.cube p.2 (sectorAxis i j s) * Ψ (w.D.level m) := by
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
      (fun s : ℝ => sectorPhase w.cube p.2 (sectorAxis i j s) * Ψ (w.D.level m))
      (Complex.I * (w.cube.momentum 0 (p.2 i) j : ℂ) * Ψ (w.D.level m)) 0 :=
    (sectorPhase_axis_deriv w.cube p.2 i j).mul_const _
  exact h1.unique (h3.congr_of_eventuallyEq h2)

/-- **Projection identity for the block coordinates.** Against the block image of a truncated
eigenfunction, the plane wave pulled back to the full inside `L²` and the plane wave pulled back to
the antisymmetric inside space of the block coordinates have the same coefficient: the second wave
is the orthogonal projection of the first, and the block image is antisymmetric in the inside
labels. -/
theorem regionBlock_projection_coeff (n : Fin (w.D.N + 1)) (m : ℕ) (p : SectorIndex n)
    (y : BlockOut w.D.S w.core Jn n) :
    inner ℂ (w.regionFullTens Jn n
        (((w.regionTransport Jn hJ n).toContinuousLinearMap).adjoint (cubeBasis w.cube n p)) y)
      ((w.regionCoordinates Jn hJ).R n (w.D.level m)) =
    inner ℂ ((w.regionCoordinates Jn hJ).tens n
        ((((w.regionTransport Jn hJ n).comp (asymL2 (Ins (Jn n))
          ((spaceSpinMeasure w.D.S).restrict
            (spinRegion w.core))).subtypeₗᵢ).toContinuousLinearMap).adjoint
              (cubeBasis w.cube n p)) y)
      ((w.regionCoordinates Jn hJ).R n (w.D.level m)) := by
  have hG : (w.regionCoordinates Jn hJ).R n (w.D.level m) ∈
      blockAsym (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n) :=
    Submodule.smul_mem _ _ (blockRestrict_mem_blockAsym (spaceSpinMeasure w.D.S)
      (measurableSet_spinRegion w.measurableSet_core) (Jn n)
      (fermion_mem_asymL2 w.D.S (w.truncatedEigenfunction_mem_fermion m)))
  rw [adjoint_comp_subtypeₗᵢ]
  exact inner_prodLp_orthogonalProjection (spaceSpinMeasure w.D.S) (Jn n) _ _ hG

/-- **Gradient transport of the block coordinates**, if the block images of the gradients
in the inside labels have together at most the gradient mass of the vector in the core. -/
theorem regionGradientTransport_of_count
    (hcount : ∀ m : ℕ,
      ∑ n : Fin (w.D.N + 1), ∑ i : Fin (n : ℕ), ∑ j : Fin 3,
        ‖(w.regionCoordinates Jn hJ).R n (sectorGradient w.D.S (w.D.level m)
          ((Jn n).orderEmbOfFin (hJ n) i) j)‖^2 ≤
      ∑ i : Fin w.D.N, ∑ j : Fin 3,
        ∫ x, (torusBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          ‖(sectorGradient w.D.S (w.D.level m) i j : SectorConfig w.D.N → ℂ) x‖^2
            ∂fermionConfigMeasure w.D.S w.D.N) :
    w.RegionGradientTransport Jn hJ := by
  refine ⟨fun n => w.regionTransport Jn hJ n, ⟨{
    inner_tens₀ := fun n a b a' b' => ProductHilbertBasis.inner_prodLp _ _ _ _
    lab := fun n i => (Jn n).orderEmbOfFin (hJ n) i
    coeff := ?_
    count := hcount }⟩⟩
  intro n m i j p y
  rw [w.regionBlock_gradient_coeff Jn hJ n m i j p y,
    w.regionBlock_projection_coeff Jn hJ n m p y]

end Region

end CalibratedWindow

end ThermalCrystals.Interacting
