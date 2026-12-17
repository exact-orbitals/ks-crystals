import ThermalCrystals.KatoLp
import ThermalCrystals.GridRiemann

/-!
# Physical volume on a supercell and its primitive covering

Contents:

1. `Lattice.supercell`: for a Bravais lattice `Λ : Lattice` and integer `L ≥ 1`, models the
   homothetic `L × L × L` supercell via `(L : ℝ) • Λ.A`.
2. `supercell_volume`: the physical volume `(Λ.supercell L hL).vol` equals `(L : ℝ) ^ 3 * Λ.vol`.
3. `primitive_cover_integral`: partitioning the half-open unit cube `BZ = [0, 1)³` into `(Fin L)³`
   translates (`gridCube L j`), rescaling piecewise to primitive reduced unit cubes (up to null
   faces), and pushing forward to the physical supercell `supercellRegion Λ L hL` gives
   `(∫ x in supercellRegion Λ L hL, Λ.lift f x) = (L : ℝ) ^ 3 * Λ.vol * (∫ θ, f θ ∂μcell)`
   for every `f : Cell → ℝ` integrable with respect to `μcell`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace ThermalCrystals

/-! ## 1. Homothetic supercell and its physical volume -/

/-- The homothetic `L × L × L` supercell of `Λ : Lattice` for `1 ≤ L`, with generator matrix
`(L : ℝ) • Λ.A`. -/
def Lattice.supercell (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L) : Lattice where
  A := (L : ℝ) • Λ.A
  det_ne_zero := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))) Λ.det_ne_zero

/-- The physical volume of `Λ.supercell L hL` equals `L³ * Λ.vol`. -/
theorem supercell_volume (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L) :
    (Λ.supercell L hL).vol = (L : ℝ) ^ 3 * Λ.vol := by
  simp only [Lattice.vol, Lattice.supercell, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow]
  rw [abs_of_nonneg (by positivity)]

/-- The physical supercell region `fromCoord (Λ.supercell L hL) '' BZ`. -/
def supercellRegion (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L) : Set Phys :=
  fromCoord (Λ.supercell L hL) '' BZ

/-- Half-open integer-translated reduced unit cube `[m, m + 1)` in `Fin 3 → ℝ`. -/
def halfOpenCube (m : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun i => Ico (m i : ℝ) ((m i : ℝ) + 1)

/-- Quotient projection `Fin 3 → ℝ → Cell`. -/
def toCell (θ : Fin 3 → ℝ) : Cell :=
  fun i => (θ i : UnitAddCircle)

lemma toCoord_supercell_fromCoord (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L) (θ : Fin 3 → ℝ) :
    toCoord Λ (fromCoord (Λ.supercell L hL) θ) = (L : ℝ) • θ := by
  simp only [toCoord, fromCoord, Lattice.supercell]
  change Λ.A⁻¹.mulVec (((L : ℝ) • Λ.A).mulVec θ) = (L : ℝ) • θ
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ Λ.det_ne_zero.isUnit, Matrix.one_mulVec]

lemma lift_supercell_fromCoord {β : Type*} (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L)
    (f : Cell → β) (θ : Fin 3 → ℝ) :
    Λ.lift f (fromCoord (Λ.supercell L hL) θ) = f (toCell ((L : ℝ) • θ)) := by
  have h := toCoord_supercell_fromCoord Λ L hL θ
  simp only [Lattice.lift]
  congr 1
  ext i
  exact congrArg (fun v : Fin 3 → ℝ => (v i : UnitAddCircle)) h

/-! ## 2. Measure preservation on unit cubes and piecewise rescaling -/

lemma measurableSet_halfOpenCube (m : Fin 3 → ℤ) : MeasurableSet (halfOpenCube m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private def faceCube (m : Fin 3 → ℤ) (i : Fin 3) (c : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun j => if j = i then {c} else Icc (m j : ℝ) ((m j : ℝ) + 1)

private lemma volume_faceCube (m : Fin 3 → ℤ) (i : Fin 3) (c : ℝ) :
    (volume : Measure (Fin 3 → ℝ)) (faceCube m i c) = 0 := by
  rw [faceCube, volume_pi, Measure.pi_pi]
  exact Finset.prod_eq_zero
    (f := fun j => (volume : Measure ℝ) (if j = i then {c} else Icc (m j : ℝ) ((m j : ℝ) + 1)))
    (Finset.mem_univ i)
    (by
      have hset : (if i = i then ({c} : Set ℝ) else Icc (m i : ℝ) ((m i : ℝ) + 1)) = {c} := by
        simp
      rw [hset, ← Set.Icc_self c, Real.volume_Icc, sub_self, ENNReal.ofReal_zero])

lemma halfOpenCube_ae_eq_cellCube (m : Fin 3 → ℤ) :
    (halfOpenCube m : Set (Fin 3 → ℝ)) =ᵐ[volume] cellCube m := by
  have hsdiff1 : halfOpenCube m \ cellCube m ⊆ ⋃ i : Fin 3, faceCube m i (m i : ℝ) := by
    rintro θ ⟨h1, h2⟩
    simp only [cellCube, mem_ofPred_eq, mem_Ioc, not_forall, not_and, not_le] at h2
    obtain ⟨i, hi⟩ := h2
    refine mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte, mem_singleton_iff]
      have h1j := h1 j (mem_univ j)
      by_cases hgt : (m j : ℝ) < θ j
      · exact absurd (le_of_lt h1j.2) (not_le.mpr (hi hgt))
      · exact le_antisymm (not_lt.mp hgt) h1j.1
    · simp only [hj, ↓reduceIte, mem_Icc]
      have h1j := h1 j (mem_univ j)
      exact ⟨h1j.1, h1j.2.le⟩
  have hsdiff2 : cellCube m \ halfOpenCube m ⊆ ⋃ i : Fin 3, faceCube m i ((m i : ℝ) + 1) := by
    rintro θ ⟨h1, h2⟩
    simp only [halfOpenCube, mem_univ_pi, mem_Ico, not_forall, not_and, not_lt] at h2
    obtain ⟨i, hi⟩ := h2
    refine mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
    by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte, mem_singleton_iff]
      have h1j := h1 j
      exact le_antisymm h1j.2 (hi h1j.1.le)
    · simp only [hj, ↓reduceIte, mem_Icc]
      have h1j := h1 j
      exact ⟨h1j.1.le, h1j.2⟩
  exact ae_eq_set.mpr
    ⟨measure_mono_null hsdiff1 (measure_iUnion_null fun i => volume_faceCube m i _),
     measure_mono_null hsdiff2 (measure_iUnion_null fun i => volume_faceCube m i _)⟩

lemma restrict_halfOpenCube_eq_cellCube (m : Fin 3 → ℤ) :
    (volume : Measure (Fin 3 → ℝ)).restrict (halfOpenCube m) =
      (volume : Measure (Fin 3 → ℝ)).restrict (cellCube m) :=
  Measure.restrict_congr_set (halfOpenCube_ae_eq_cellCube m)

lemma measurePreserving_toCell_cellCube (m : Fin 3 → ℤ) :
    MeasurePreserving toCell ((volume : Measure (Fin 3 → ℝ)).restrict (cellCube m)) μcell := by
  have hm : Measurable toCell := measurable_quotientProj
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm)]
  have hlt := UnitAddTorus.lintegral_preimage (s.indicator (1 : Cell → ℝ≥0∞)) (fun i => (m i : ℝ))
  have hcell : cellCube m = {θ : Fin 3 → ℝ | ∀ i : Fin 3, θ i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)} := rfl
  rw [← hcell] at hlt
  have hind : ∀ θ : Fin 3 → ℝ,
      s.indicator (1 : Cell → ℝ≥0∞) (toCell θ) = (toCell ⁻¹' s).indicator 1 θ := fun _ => rfl
  change ∫⁻ θ : Cell, s.indicator 1 θ ∂μcell =
      ∫⁻ θ in cellCube m, s.indicator (1 : Cell → ℝ≥0∞) (toCell θ) at hlt
  simp_rw [hind] at hlt
  rw [lintegral_indicator_one hs, lintegral_indicator_one (hs.preimage hm),
    Measure.restrict_apply (hs.preimage hm)] at hlt
  exact hlt.symm

lemma measurePreserving_toCell_halfOpenCube (m : Fin 3 → ℤ) :
    MeasurePreserving toCell ((volume : Measure (Fin 3 → ℝ)).restrict (halfOpenCube m)) μcell := by
  rw [restrict_halfOpenCube_eq_cellCube m]
  exact measurePreserving_toCell_cellCube m

private lemma integrableOn_toCell_halfOpenCube (m : Fin 3 → ℤ) {f : Cell → ℝ}
    (hf : Integrable f μcell) :
    IntegrableOn (fun θ => f (toCell θ)) (halfOpenCube m) volume := by
  have hmp := measurePreserving_toCell_halfOpenCube m
  have hmap : Integrable f (Measure.map toCell ((volume : Measure (Fin 3 → ℝ)).restrict (halfOpenCube m))) := by
    rwa [hmp.map_eq]
  exact (integrable_map_measure hmap.aestronglyMeasurable measurable_quotientProj.aemeasurable).mp hmap

private lemma setIntegral_toCell_halfOpenCube (m : Fin 3 → ℤ) {f : Cell → ℝ}
    (hf : Integrable f μcell) :
    (∫ θ in halfOpenCube m, f (toCell θ)) = ∫ θ, f θ ∂μcell := by
  have hmp := measurePreserving_toCell_halfOpenCube m
  have hmp' : MeasurePreserving (fun θ : Fin 3 → ℝ => (fun i => (θ i : UnitAddCircle)))
      ((volume : Measure (Fin 3 → ℝ)).restrict (halfOpenCube m)) μcell := hmp
  have hasm : AEStronglyMeasurable f
      (Measure.map (fun θ : Fin 3 → ℝ => (fun i => (θ i : UnitAddCircle)))
        ((volume : Measure (Fin 3 → ℝ)).restrict (halfOpenCube m))) := by
    rw [hmp'.map_eq]
    exact hf.aestronglyMeasurable
  change (∫ θ in halfOpenCube m, f (fun i => (θ i : UnitAddCircle))) = ∫ θ, f θ ∂μcell
  rw [← integral_map measurable_quotientProj.aemeasurable hasm, hmp'.map_eq]

private lemma restrict_image_eq_smul_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) {c : ℝ} (hc : 0 < c)
    (hmap : Measure.map e μ = ENNReal.ofReal c⁻¹ • ν) {A : Set α} (hA : MeasurableSet A) :
    ν.restrict (e '' A) = ENNReal.ofReal c • Measure.map e (μ.restrict A) := by
  ext s hs
  have heA : MeasurableSet (e '' A) := e.measurableEmbedding.measurableSet_image.mpr hA
  have hpre : e ⁻¹' ((e '' A) ∩ s) = A ∩ e ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_image]
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hsx⟩
      exact ⟨(e.injective hyx) ▸ hy, hsx⟩
    · rintro ⟨hx, hsx⟩
      exact ⟨⟨x, hx, rfl⟩, hsx⟩
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.map_apply e.measurable hs, Measure.restrict_apply (hs.preimage e.measurable)]
  have h1 : (Measure.map e μ) ((e '' A) ∩ s) = ENNReal.ofReal c⁻¹ * ν ((e '' A) ∩ s) := by
    rw [hmap, smul_apply, smul_eq_mul]
  rw [Measure.map_apply e.measurable (heA.inter hs), hpre, Set.inter_comm] at h1
  rw [Set.inter_comm, h1, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

private def scaleEquiv (L : ℕ) (hL : 1 ≤ L) : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) where
  toFun θ := (L : ℝ) • θ
  invFun θ := (L : ℝ)⁻¹ • θ
  left_inv θ := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : L ≠ 0)]
  right_inv θ := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : L ≠ 0)]
  measurable_toFun := continuous_const_smul (L : ℝ) |>.measurable
  measurable_invFun := continuous_const_smul (L : ℝ)⁻¹ |>.measurable

private lemma scaleMap_eq_smul_volume {L : ℕ} (hL : 1 ≤ L) :
    Measure.map (scaleEquiv L hL) (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal (((L : ℝ) ^ 3)⁻¹) • (volume : Measure (Fin 3 → ℝ)) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := (L : ℝ) • LinearMap.id
  have hT : (scaleEquiv L hL : (Fin 3 → ℝ) → (Fin 3 → ℝ)) = T := rfl
  have hdet : LinearMap.det T = (L : ℝ) ^ 3 := by
    simp [T, LinearMap.det_smul, Fintype.card_fin]
  have hne : LinearMap.det T ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero 3 (Nat.cast_ne_zero.mpr (by omega))
  rw [hT, Real.map_linearMap_volume_pi_eq_smul_volume_pi hne, hdet, abs_inv,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg L) 3)]

private lemma scale_image_gridCube {L : ℕ} (hL : 1 ≤ L) (j : Fin 3 → Fin L) :
    (scaleEquiv L hL) '' gridCube L j = halfOpenCube (fun i => (j i : ℤ)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  ext η
  simp only [mem_image, halfOpenCube, gridCube, gridPoint, mem_univ_pi, mem_Ico, Int.cast_natCast]
  constructor
  · rintro ⟨θ, hθ, rfl⟩ i
    have hθi := hθ i
    have hsc : (scaleEquiv L hL θ) i = (L : ℝ) * θ i := rfl
    rw [hsc]
    refine ⟨?_, ?_⟩
    · have := (div_le_iff₀ hL0).mp hθi.1; linarith
    · have := (lt_div_iff₀ hL0).mp hθi.2; linarith
  · intro hη
    refine ⟨(L : ℝ)⁻¹ • η, fun i => ?_, (scaleEquiv L hL).right_inv η⟩
    have hηi := hη i
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨(div_le_iff₀ hL0).mpr ?_, (lt_div_iff₀ hL0).mpr ?_⟩
    · have : (L : ℝ) * ((L : ℝ)⁻¹ * η i) = η i := by field_simp [hL0.ne']
      linarith
    · have : (L : ℝ) * ((L : ℝ)⁻¹ * η i) = η i := by field_simp [hL0.ne']
      linarith

private lemma restrict_halfOpen_eq_smul_scaleMap {L : ℕ} (hL : 1 ≤ L) (j : Fin 3 → Fin L) :
    (volume : Measure (Fin 3 → ℝ)).restrict (halfOpenCube (fun i => (j i : ℤ))) =
      ENNReal.ofReal ((L : ℝ) ^ 3) •
        Measure.map (scaleEquiv L hL) ((volume : Measure (Fin 3 → ℝ)).restrict (gridCube L j)) := by
  have hc : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (by exact_mod_cast (by omega : 0 < L)) 3
  rw [← scale_image_gridCube hL j]
  exact restrict_image_eq_smul_map (scaleEquiv L hL) hc (scaleMap_eq_smul_volume hL)
    (measurableSet_gridCube L j)

private lemma integrableOn_piece_reduced {L : ℕ} (hL : 1 ≤ L) (j : Fin 3 → Fin L)
    {f : Cell → ℝ} (hf : Integrable f μcell) :
    IntegrableOn (fun θ : Fin 3 → ℝ => f (toCell ((L : ℝ) • θ))) (gridCube L j) volume := by
  have hc : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (by exact_mod_cast (by omega : 0 < L)) 3
  have hf_half := integrableOn_toCell_halfOpenCube (fun i => (j i : ℤ)) hf
  rw [IntegrableOn, restrict_halfOpen_eq_smul_scaleMap hL j] at hf_half
  have hf_map := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp hf_half
  exact ((scaleEquiv L hL).measurableEmbedding.integrable_map_iff).mp hf_map

private lemma setIntegral_piece_reduced {L : ℕ} (hL : 1 ≤ L) (j : Fin 3 → Fin L)
    {f : Cell → ℝ} (hf : Integrable f μcell) :
    (∫ θ in gridCube L j, f (toCell ((L : ℝ) • θ))) =
      ((L : ℝ) ^ 3)⁻¹ * ∫ θ, f θ ∂μcell := by
  have hc : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos (by exact_mod_cast (by omega : 0 < L)) 3
  have hf_half := integrableOn_toCell_halfOpenCube (fun i => (j i : ℤ)) hf
  have hhalf_eq := setIntegral_toCell_halfOpenCube (fun i => (j i : ℤ)) hf
  have h1 : (∫ η in halfOpenCube (fun i => (j i : ℤ)), f (toCell η)) =
      (L : ℝ) ^ 3 * ∫ θ in gridCube L j, f (toCell ((L : ℝ) • θ)) := by
    rw [restrict_halfOpen_eq_smul_scaleMap hL j, integral_smul_measure,
      ENNReal.toReal_ofReal hc.le, smul_eq_mul]
    congr 1
    have hmap : Integrable (fun η => f (toCell η))
        (Measure.map (scaleEquiv L hL) ((volume : Measure (Fin 3 → ℝ)).restrict (gridCube L j))) := by
      have h2 := hf_half
      rw [IntegrableOn, restrict_halfOpen_eq_smul_scaleMap hL j] at h2
      exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne'
        ENNReal.ofReal_ne_top).mp h2
    exact integral_map (scaleEquiv L hL).measurable.aemeasurable hmap.aestronglyMeasurable
  rw [hhalf_eq] at h1
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := hc.ne'
  field_simp [hL0]
  linarith

/-! ## 3. Physical supercell integrability and primitive covering integral -/

private lemma restrict_physPiece_eq_smul_map (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L)
    (j : Fin 3 → Fin L) :
    (volume : Measure Phys).restrict (fromCoord (Λ.supercell L hL) '' gridCube L j) =
      ENNReal.ofReal (Λ.supercell L hL).vol •
        Measure.map (coordMeasurableEquiv (Λ.supercell L hL))
          ((volume : Measure (Fin 3 → ℝ)).restrict (gridCube L j)) := by
  let S := Λ.supercell L hL
  have hS_pos : 0 < S.vol := vol_pos S
  exact restrict_image_eq_smul_map (coordMeasurableEquiv S) hS_pos (map_fromCoord_volume S)
    (measurableSet_gridCube L j)

private lemma integrableOn_lift_gridPiece (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L)
    (j : Fin 3 → Fin L) {f : Cell → ℝ} (hf : Integrable f μcell) :
    IntegrableOn (Λ.lift f) (fromCoord (Λ.supercell L hL) '' gridCube L j) volume := by
  let S := Λ.supercell L hL
  have hred := integrableOn_piece_reduced hL j hf
  have hcomp : IntegrableOn (fun θ => Λ.lift f (fromCoord S θ)) (gridCube L j) volume :=
    hred.congr_fun (fun θ _ => (lift_supercell_fromCoord Λ L hL f θ).symm)
      (measurableSet_gridCube L j)
  have hmap : Integrable (Λ.lift f)
      (Measure.map (coordMeasurableEquiv S) ((volume : Measure (Fin 3 → ℝ)).restrict (gridCube L j))) :=
    ((coordMeasurableEquiv S).measurableEmbedding.integrable_map_iff).mpr hcomp
  rw [IntegrableOn, restrict_physPiece_eq_smul_map Λ L hL j]
  exact hmap.smul_measure ENNReal.ofReal_ne_top

private lemma integrableOn_biUnion_finset_aux {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {t : Finset ι} {s : ι → Set α}
    (h : ∀ i ∈ t, IntegrableOn f (s i) μ) :
    IntegrableOn f (⋃ i ∈ t, s i) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [integrableOn_empty]
  | @insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a t)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_iUnion_fintype {ι α : Type*} [Finite ι] [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {s : ι → Set α} (h : ∀ i, IntegrableOn f (s i) μ) :
    IntegrableOn f (⋃ i, s i) μ := by
  cases nonempty_fintype ι
  have heq : (⋃ i : ι, s i) = ⋃ i ∈ (Finset.univ : Finset ι), s i := by
    ext x; simp
  rw [heq]
  exact integrableOn_biUnion_finset_aux fun i _ => h i

/-- For `hf : Integrable f μcell`, the periodic lift `Λ.lift f` is integrable over the physical
supercell `supercellRegion Λ L hL`. -/
theorem integrableOn_lift_supercell (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L)
    {f : Cell → ℝ} (hf : Integrable f μcell) :
    IntegrableOn (Λ.lift f) (supercellRegion Λ L hL) volume := by
  have hcover : supercellRegion Λ L hL =
      ⋃ j : Fin 3 → Fin L, fromCoord (Λ.supercell L hL) '' gridCube L j := by
    rw [supercellRegion, ← iUnion_gridCube (by omega : 0 < L), Set.image_iUnion]
  rw [hcover]
  exact integrableOn_iUnion_fintype fun j => integrableOn_lift_gridPiece Λ L hL j hf

private lemma setIntegral_lift_gridPiece (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L)
    (j : Fin 3 → Fin L) {f : Cell → ℝ} (hf : Integrable f μcell) :
    (∫ x in fromCoord (Λ.supercell L hL) '' gridCube L j, Λ.lift f x) =
      Λ.vol * ∫ θ, f θ ∂μcell := by
  let S := Λ.supercell L hL
  have hS_pos : 0 < S.vol := vol_pos S
  have hlift_int := integrableOn_lift_gridPiece Λ L hL j hf
  rw [IntegrableOn, restrict_physPiece_eq_smul_map Λ L hL j] at hlift_int
  have hasm : AEStronglyMeasurable (Λ.lift f)
      (Measure.map (coordMeasurableEquiv S)
        ((volume : Measure (Fin 3 → ℝ)).restrict (gridCube L j))) :=
    ((integrable_smul_measure (ENNReal.ofReal_pos.mpr hS_pos).ne'
      ENNReal.ofReal_ne_top).mp hlift_int).aestronglyMeasurable
  rw [restrict_physPiece_eq_smul_map Λ L hL j, integral_smul_measure,
    ENNReal.toReal_ofReal hS_pos.le, smul_eq_mul,
    integral_map (coordMeasurableEquiv S).measurable.aemeasurable hasm]
  have hcongr : (∫ θ in gridCube L j, Λ.lift f (fromCoord S θ)) =
      ∫ θ in gridCube L j, f (toCell ((L : ℝ) • θ)) :=
    setIntegral_congr_fun (measurableSet_gridCube L j) fun θ _ =>
      lift_supercell_fromCoord Λ L hL f θ
  change S.vol * (∫ θ in gridCube L j, Λ.lift f (fromCoord S θ)) = _
  rw [hcongr, setIntegral_piece_reduced hL j hf, supercell_volume Λ L hL]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL0]

/-- **Primitive covering integral**: for any integrable primitive observable
`f : Cell → ℝ` and `1 ≤ L`, the physical supercell integral of `Λ.lift f` equals
`L³ * Λ.vol * (∫ θ, f θ ∂μcell)`. -/
theorem primitive_cover_integral (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L)
    {f : Cell → ℝ} (hf : Integrable f μcell) :
    (∫ x in supercellRegion Λ L hL, Λ.lift f x) =
      (L : ℝ) ^ 3 * Λ.vol * (∫ θ, f θ ∂μcell) := by
  have hcover : supercellRegion Λ L hL =
      ⋃ j : Fin 3 → Fin L, fromCoord (Λ.supercell L hL) '' gridCube L j := by
    rw [supercellRegion, ← iUnion_gridCube (by omega : 0 < L), Set.image_iUnion]
  have hdisj : Pairwise (fun j l : Fin 3 → Fin L =>
      Disjoint (fromCoord (Λ.supercell L hL) '' gridCube L j)
        (fromCoord (Λ.supercell L hL) '' gridCube L l)) := by
    intro j l hjl
    rw [Set.disjoint_left]
    rintro x ⟨θ, hθ, rfl⟩ ⟨η, hη, heq⟩
    have hθeq : η = θ := (coordMeasurableEquiv (Λ.supercell L hL)).injective heq
    subst hθeq
    exact Set.disjoint_left.mp (pairwiseDisjoint_gridCube L hjl) hθ hη
  have hm : ∀ j : Fin 3 → Fin L,
      MeasurableSet (fromCoord (Λ.supercell L hL) '' gridCube L j) := fun j =>
    (coordMeasurableEquiv (Λ.supercell L hL)).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_gridCube L j)
  have hi : IntegrableOn (Λ.lift f)
      (⋃ j : Fin 3 → Fin L, fromCoord (Λ.supercell L hL) '' gridCube L j) volume := by
    rw [← hcover]
    exact integrableOn_lift_supercell Λ L hL hf
  rw [hcover, integral_iUnion hm hdisj hi]
  simp_rw [setIntegral_lift_gridPiece Λ L hL _ hf]
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  ring

end ThermalCrystals
