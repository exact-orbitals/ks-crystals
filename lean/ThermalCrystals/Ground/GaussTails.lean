import ThermalCrystals.Ground.ColumnPeriodic
import ThermalCrystals.Ground.ColumnGaussRellich
import ThermalCrystals.Ground.GroundLocalBudgetKinetic

/-!
# Per-cell tag kinetic energy and Gaussian tails with uniform constants

Helpers for the lower bound on the derivative of the Gaussian frequency.

* `GroundCell.cellKinetic`: the tag kinetic density per primitive cell, `l⁻³ ∫ T`.
* `kinetic_translate`: the tag kinetic density `T = ∑ₐ ‖∂ₐ F‖²` is invariant under the
  primitive translations of the supercell torus, against every nonnegative measurable weight.
  The ground ensemble gives the invariance of the weighted squared gradients on measurable sets
  of configurations (`gradient_lintegral_translate`, from the trace invariance of the ensemble);
  the level-column law turns this into invariance of the measure `T · cellMeasure` on windows of
  tag positions, and the weighted form follows by pushing that measure forward.
* `PrimitiveInvariant`, `setLIntegral_lift_tile_eq`, `setLIntegral_lift_tile_le`: a
  primitive-invariant density on the supercell torus, lifted to physical space, has the same
  integral over every primitive tile, and that integral is at most `l⁻³` times the supercell
  integral.
* `lintegral_gauss_lift_tile_le`, `setLIntegral_gauss_tail_le`: Gaussian weights and Gaussian
  tails of the lift, with constants depending only on the primitive lattice and the widths.

The Gaussian kernel is `gaussKernel r x = exp(-‖x‖²/(2r²))`, without a normalizing power of `r`.
Lebesgue measure on one lattice tile pushes forward to `cellMeasure`, so the lifted column density
has integral `M.q` over each primitive tile.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private eNorm_sq_entry lintegral_slices from ThermalCrystals.Ground.ColumnGraph
open private gradient_lintegral_translate from ThermalCrystals.Ground.GroundLocalBudgetKinetic

section Cell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The tag kinetic density per primitive cell, `l⁻³ ∫ T`. -/
def GroundCell.cellKinetic (E : GroundCell M l hl) : ℝ :=
  ((l : ℝ) ^ 3)⁻¹ * ∫ x, E.rellichKinetic x ∂cellMeasure (Λ.supercell l hl)

end Cell

/-! ## The weighted level-column law and the primitive-translation invariance of `T` -/

section Kinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

namespace GroundCell

section Columns

variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l
local notation "NN" => M.q * l ^ 3

/-- **Weighted level-column law.** For a family `h_k` of `N`-electron vectors and a nonnegative
measurable tag weight `g`,
`∫⁻ g(x) ∫⁻ |levelColumnFun h x|² = ∑ₖ w_k N ∫⁻ g(x_tag) |h_k|²`. -/
theorem lintegral_mul_levelColumnFun (h : ℕ → SpaceSpinL2 S NN) {g : Cell → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g x * ∫⁻ p, ‖uncurry (E.levelColumnFun h) (x, p)‖ₑ ^ 2 ∂columnMeasure S n
        ∂cellMeasure S =
      ∑' k, ENNReal.ofReal (E.weight k) * (NN : ℕ) *
        ∫⁻ c, g (c (tagSlot hN)).1 * ‖h k c‖ₑ ^ 2 ∂fermionConfigMeasure S NN := by
  have hmeas := (E.levelColumnFun_stronglyMeasurable h).measurable.eNorm.pow_const 2
  have hψ (k : ℕ) : Measurable fun c => ‖h k c‖ₑ ^ 2 :=
    (Lp.stronglyMeasurable (h k)).measurable.eNorm.pow_const 2
  have hz (k : ℕ) : Measurable fun p : Cell × (Fin 2 × (Fin n → Cell × Fin 2)) =>
      ‖h k (tagJoin hN ((p.1, p.2.1), p.2.2))‖ₑ ^ 2 :=
    (hψ k).comp ((tagJoin hN).measurable.comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have hzx (k : ℕ) (x : Cell) : Measurable fun z : Fin 2 × (Fin n → Cell × Fin 2) =>
      ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2 :=
    (hψ k).comp ((tagJoin hN).measurable.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hin (x : Cell) : ∫⁻ p, ‖uncurry (E.levelColumnFun h) (x, p)‖ₑ ^ 2 ∂columnMeasure S n =
      ∑' k, ENNReal.ofReal (E.weight k) * (NN : ℕ) *
        ∫⁻ z, ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2
          ∂(Measure.count.prod (fermionConfigMeasure S n)) := by
    have hm : Measurable fun p : ColumnIndex n => ‖uncurry (E.levelColumnFun h) (x, p)‖ₑ ^ 2 :=
      hmeas.comp measurable_prodMk_left
    rw [lintegral_prod _ hm.aemeasurable, lintegral_count]
    refine tsum_congr fun k => ?_
    have hpt (z : Fin 2 × (Fin n → Cell × Fin 2)) :
        ‖uncurry (E.levelColumnFun h) (x, (k, z))‖ₑ ^ 2 = ENNReal.ofReal (E.weight k) *
          (NN : ℕ) * ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2 := eNorm_sq_entry E k _
    rw [lintegral_congr hpt, lintegral_const_mul _ (hzx k x)]
  have hG (k : ℕ) : Measurable fun c : Fin NN → Cell × Fin 2 =>
      g (c (tagSlot hN)).1 * ‖h k c‖ₑ ^ 2 :=
    (hg.comp (measurable_fst.comp (measurable_pi_apply _))).mul (hψ k)
  have hslice (k : ℕ) : ∫⁻ x, g x * ∫⁻ z, ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2
        ∂(Measure.count.prod (fermionConfigMeasure S n)) ∂cellMeasure S =
      ∫⁻ c, g (c (tagSlot hN)).1 * ‖h k c‖ₑ ^ 2 ∂fermionConfigMeasure S NN := by
    rw [← lintegral_slices (hG k)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul _ (hzx k x)]
    refine lintegral_congr fun z => ?_
    rw [tagJoin_tagSlot]
  have hterm (k : ℕ) : Measurable fun x => g x * ∫⁻ z, ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2
      ∂(Measure.count.prod (fermionConfigMeasure S n)) :=
    hg.mul (hz k).lintegral_prod_right'
  calc
    _ = ∫⁻ x, ∑' k, ENNReal.ofReal (E.weight k) * (NN : ℕ) *
          (g x * ∫⁻ z, ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2
            ∂(Measure.count.prod (fermionConfigMeasure S n))) ∂cellMeasure S := by
      refine lintegral_congr fun x => ?_
      rw [hin x, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k => ?_
      ring
    _ = ∑' k, ENNReal.ofReal (E.weight k) * (NN : ℕ) *
          ∫⁻ x, g x * ∫⁻ z, ‖h k (tagJoin hN ((x, z.1), z.2))‖ₑ ^ 2
            ∂(Measure.count.prod (fermionConfigMeasure S n)) ∂cellMeasure S := by
      rw [lintegral_tsum fun k => ((hterm k).const_mul _).aemeasurable]
      refine tsum_congr fun k => ?_
      rw [lintegral_const_mul _ (hterm k)]
    _ = _ := tsum_congr fun k => by rw [hslice k]

/-- The level-column law on a measurable window of tag positions. -/
theorem setLIntegral_levelColumn (h : ℕ → SpaceSpinL2 S NN) {V : Set Cell}
    (hV : MeasurableSet V) :
    ∫⁻ x in V, ‖E.levelColumn h x‖ₑ ^ 2 ∂cellMeasure S =
      ∑' k, ENNReal.ofReal (E.weight k) * (NN : ℕ) *
        ∫⁻ c in {q : SectorConfig NN | (q (tagSlot hN)).1 ∈ V}, ‖h k c‖ₑ ^ 2
          ∂fermionConfigMeasure S NN := by
  have hA : MeasurableSet {q : SectorConfig NN | (q (tagSlot hN)).1 ∈ V} :=
    (measurable_fst.comp (measurable_pi_apply _)) hV
  have hae := ae_eNorm_sq_curryL2 (E.levelColumnFun_stronglyMeasurable h)
    (E.levelColumnFun_lintegral_lt_top h)
  have h1 : ∫⁻ x in V, ‖E.levelColumn h x‖ₑ ^ 2 ∂cellMeasure S =
      ∫⁻ x, V.indicator (fun _ => (1 : ℝ≥0∞)) x *
        ∫⁻ p, ‖uncurry (E.levelColumnFun h) (x, p)‖ₑ ^ 2 ∂columnMeasure S n ∂cellMeasure S := by
    rw [← lintegral_indicator hV]
    refine lintegral_congr_ae (hae.mono fun x hx => ?_)
    change V.indicator (fun x => ‖curryL2 _ (E.levelColumnFun h) x‖ₑ ^ 2) x = _
    by_cases hxV : x ∈ V
    · simp only [indicator_of_mem hxV, one_mul]
      exact hx
    · simp only [indicator_of_notMem hxV, zero_mul]
  rw [h1, E.lintegral_mul_levelColumnFun h (measurable_const.indicator hV)]
  refine tsum_congr fun k => ?_
  congr 1
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun c => ?_
  by_cases hc : (c (tagSlot hN)).1 ∈ V
  · rw [indicator_of_mem hc, one_mul, indicator_of_mem (show c ∈ {q : SectorConfig NN |
      (q (tagSlot hN)).1 ∈ V} from hc)]
  · rw [indicator_of_notMem hc, zero_mul, indicator_of_notMem (show c ∉ {q : SectorConfig NN |
      (q (tagSlot hN)).1 ∈ V} from hc)]

theorem measurable_columnGrad_sq :
    Measurable fun x => ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2 :=
  Finset.measurable_sum _ fun a _ => (E.columnGrad_stronglyMeasurable a).eNorm.pow_const 2

/-- The kinetic density integrated over a window of tag positions, level by level. -/
theorem setLIntegral_columnGrad {V : Set Cell} (hV : MeasurableSet V) :
    ∫⁻ x in V, ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2 ∂cellMeasure S =
      ∑ a : Fin 3, (NN : ℕ) * ∑' k, ENNReal.ofReal (E.weight k) *
        ∫⁻ c in {q : SectorConfig NN | (q (tagSlot hN)).1 ∈ V},
          ENNReal.ofReal (‖hardySectorGradient S (E.cell.ψ k) (tagSlot hN) a c‖ ^ 2)
            ∂fermionConfigMeasure S NN := by
  rw [lintegral_finsetSum _ fun a _ => (E.columnGrad_stronglyMeasurable a).eNorm.pow_const 2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [columnGrad, E.setLIntegral_levelColumn _ hV, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hconv : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [hconv]
  ring

end Columns

end GroundCell

end Kinetic

/-- **Primitive-translation invariance of the tag kinetic density** (the kinetic twin of
`GroundCell.columnDensity_translate`). For a primitive translation `t` of the supercell torus
(`l • t = 0`) and every nonnegative measurable weight `g`,
`∫⁻ g(x + t) T(x) = ∫⁻ g(x) T(x)` with `T = ∑ₐ ‖∂ₐ F‖²`. -/
theorem kinetic_translate {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (t : Cell) (ht : l • t = 0)
    (g : Cell → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (x + t) * ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) =
      ∫⁻ x, g x * ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) := by
  set μ := cellMeasure (Λ.supercell l hl)
  set T : Cell → ℝ≥0∞ := fun x => ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2
  have hρ : Measurable T := E.measurable_columnGrad_sq
  have hadd : Measurable fun x : Cell => x + t := measurable_add_const t
  have hset (U : Set Cell) :
      {q : SectorConfig (M.q * l ^ 3) |
        (q (tagSlot (particles_succ M hl))).1 ∈ (fun θ : Cell => θ + t) ⁻¹' U} =
        translateConfig t ⁻¹' {q : SectorConfig (M.q * l ^ 3) |
          (q (tagSlot (particles_succ M hl))).1 ∈ U} := rfl
  have hmap : Measure.map (fun x : Cell => x + t) (μ.withDensity T) = μ.withDensity T := by
    ext U hU
    rw [Measure.map_apply hadd hU, withDensity_apply _ (hadd hU), withDensity_apply _ hU,
      E.setLIntegral_columnGrad (hadd hU), E.setLIntegral_columnGrad hU]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hset U]
    congr 1
    exact gradient_lintegral_translate E t ht (tagSlot (particles_succ M hl)) a
      ((measurable_fst.comp (measurable_pi_apply _)) hU)
  have hleft := lintegral_withDensity_eq_lintegral_mul μ hρ (hg.comp hadd)
  have hright := lintegral_withDensity_eq_lintegral_mul μ hρ hg
  calc
    ∫⁻ x, g (x + t) * T x ∂μ = ∫⁻ x, g (x + t) ∂μ.withDensity T := by
      rw [show (fun x => g (x + t)) = (g ∘ fun x => x + t) from rfl, hleft]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply, comp_apply, mul_comm]
    _ = ∫⁻ x, g x ∂μ.withDensity T := by
      rw [← lintegral_map hg hadd, hmap]
    _ = ∫⁻ x, g x * T x ∂μ := by
      rw [hright]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply, mul_comm]

/-! ## Primitive tiles of a primitive-invariant density -/

section Tiles

variable (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l)

private theorem toCoord_supercell_smul (y : Phys) :
    toCoord (Λ.supercell l hl) y = ((l : ℝ))⁻¹ • toCoord Λ y := by
  have h := toCoord_supercell_fromCoord Λ l hl (toCoord (Λ.supercell l hl) y)
  rw [fromCoord_toCoord] at h
  rw [h, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

private theorem toCoord_add_vec (L : Lattice) (y v : Phys) :
    toCoord L (y + v) = toCoord L y + toCoord L v :=
  Matrix.mulVec_add _ _ _

private theorem lift_id_add (L : Lattice) (y v : Phys) :
    L.lift id (y + v) = L.lift id y + L.lift id v := by
  funext i
  change ((toCoord L (y + v) i : ℝ) : UnitAddCircle) =
    ((toCoord L y i : ℝ) : UnitAddCircle) + ((toCoord L v i : ℝ) : UnitAddCircle)
  rw [toCoord_add_vec, Pi.add_apply, AddCircle.coe_add]

/-- The primitive lattice vector with integer coordinates `m`. -/
private def primVec (m : Fin 3 → ℤ) : Phys := fromCoord Λ fun i => (m i : ℝ)

private theorem nsmul_lift_primVec (m : Fin 3 → ℤ) :
    l • (Λ.supercell l hl).lift id (primVec Λ m) = 0 := by
  funext i
  change l • ((toCoord (Λ.supercell l hl) (primVec Λ m) i : ℝ) : UnitAddCircle) = 0
  rw [← AddCircle.coe_nsmul, toCoord_supercell_smul, primVec, toCoord_fromCoord,
    AddCircle.coe_eq_zero_iff]
  refine ⟨m i, ?_⟩
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem preimage_tile (m : Fin 3 → ℤ) :
    (fun y : Phys => y + primVec Λ m) ⁻¹' (fromCoord Λ '' cellCube m) =
      fromCoord Λ '' cellCube 0 := by
  rw [fromCoord_image_cellCube_eq, fromCoord_image_cellCube_eq]
  ext y
  simp only [mem_preimage, cellCube, mem_ofPred_eq, mem_Ioc, Pi.zero_apply, Int.cast_zero,
    zero_add]
  rw [toCoord_add_vec, primVec, toCoord_fromCoord]
  simp only [Pi.add_apply]
  constructor
  · intro h i
    exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
  · intro h i
    exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩

private theorem tile_subset_supertile {b : Fin 3 → ℤ} (hb : ∀ i, 0 ≤ b i ∧ b i + 1 ≤ l) :
    fromCoord Λ '' cellCube b ⊆ fromCoord (Λ.supercell l hl) '' cellCube 0 := by
  rw [fromCoord_image_cellCube_eq, fromCoord_image_cellCube_eq]
  intro y hy i
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hyi := hy i
  have hb0 : (0 : ℝ) ≤ b i := by exact_mod_cast (hb i).1
  have hb1 : (b i : ℝ) + 1 ≤ l := by exact_mod_cast (hb i).2
  rw [toCoord_supercell_smul]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc]
  refine ⟨mul_pos (inv_pos.mpr hl0) (by linarith [hyi.1]), ?_⟩
  rw [inv_mul_le_iff₀ hl0, mul_one]
  linarith [hyi.2]

/-- The torus window of the first primitive tile inside the first supercell tile. -/
private def tileWindow : Set Cell :=
  {θ | ∀ i, ((AddCircle.equivIoc (1 : ℝ) 0 (θ i) : Ioc (0 : ℝ) (0 + 1)) : ℝ) ≤ ((l : ℝ))⁻¹}

private theorem measurableSet_tileWindow : MeasurableSet (tileWindow l) := by
  have hm (i : Fin 3) : Measurable fun θ : Cell =>
      ((AddCircle.equivIoc (1 : ℝ) 0 (θ i) : Ioc (0 : ℝ) (0 + 1)) : ℝ) :=
    measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc 1 0).measurable.comp (measurable_pi_apply i))
  simp only [tileWindow, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (hm i) measurable_const

private theorem mem_tile_iff {y : Phys} (hy : y ∈ fromCoord (Λ.supercell l hl) '' cellCube 0) :
    y ∈ fromCoord Λ '' cellCube 0 ↔ (Λ.supercell l hl).lift id y ∈ tileWindow l := by
  rw [fromCoord_image_cellCube_eq] at hy ⊢
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hval (i : Fin 3) :
      ((AddCircle.equivIoc (1 : ℝ) 0 ((Λ.supercell l hl).lift id y i) : Ioc (0 : ℝ) (0 + 1)) :
        ℝ) = toCoord (Λ.supercell l hl) y i := by
    have hi := hy i
    simp only [Pi.zero_apply, Int.cast_zero, zero_add] at hi
    change ((AddCircle.equivIoc (1 : ℝ) 0
      ((toCoord (Λ.supercell l hl) y i : ℝ) : UnitAddCircle) : Ioc (0 : ℝ) (0 + 1)) : ℝ) = _
    rw [AddCircle.equivIoc_coe_eq (by rw [zero_add]; exact hi)]
  simp only [tileWindow, mem_ofPred_eq, hval, mem_preimage, cellCube, Pi.zero_apply,
    Int.cast_zero, zero_add, mem_Ioc]
  have hS := toCoord_supercell_smul Λ l hl y
  have hl' : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.mpr hl0
  constructor
  · intro h i
    rw [hS]
    simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using
      mul_le_mul_of_nonneg_left (h i).2 hl'.le
  · intro h i
    have hi := hy i
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc] at hi
    rw [hS] at hi h
    simp only [Pi.smul_apply, smul_eq_mul] at hi h
    refine ⟨(mul_pos_iff_of_pos_left hl').mp hi.1, ?_⟩
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using h i) hl'

/-- The primitive tile at the origin, written as a weighted integral over the supercell torus. -/
private theorem setLIntegral_tile_eq {G : Cell → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in fromCoord Λ '' cellCube 0, G ((Λ.supercell l hl).lift id y) =
      ∫⁻ θ, (tileWindow l).indicator 1 θ * G θ ∂cellMeasure (Λ.supercell l hl) := by
  have hP := measurableSet_cellImage Λ 0
  have hQ := measurableSet_cellImage (Λ.supercell l hl) 0
  have hsub := tile_subset_supertile Λ l hl (b := 0) fun i => ⟨le_rfl, by simp; omega⟩
  have hW := measurableSet_tileWindow l
  calc
    ∫⁻ y in fromCoord Λ '' cellCube 0, G ((Λ.supercell l hl).lift id y) =
        ∫⁻ y in fromCoord (Λ.supercell l hl) '' cellCube 0,
          (fromCoord Λ '' cellCube 0).indicator (fun y => G ((Λ.supercell l hl).lift id y)) y := by
      rw [setLIntegral_indicator hP, inter_eq_left.mpr hsub]
    _ = ∫⁻ y in fromCoord (Λ.supercell l hl) '' cellCube 0,
          (fun θ => (tileWindow l).indicator 1 θ * G θ) ((Λ.supercell l hl).lift id y) := by
      refine setLIntegral_congr_fun hQ fun y hy => ?_
      by_cases hmem : y ∈ fromCoord Λ '' cellCube 0
      · have hw := (mem_tile_iff Λ l hl hy).mp hmem
        simp only [indicator_of_mem hmem, indicator_of_mem hw, Pi.one_apply, one_mul]
      · have hw : (Λ.supercell l hl).lift id y ∉ tileWindow l :=
          fun h => hmem ((mem_tile_iff Λ l hl hy).mpr h)
        simp only [indicator_of_notMem hmem, indicator_of_notMem hw, zero_mul]
    _ = ENNReal.ofReal |(Λ.supercell l hl).A.det| *
          ∫⁻ θ, (tileWindow l).indicator 1 θ * G θ ∂μcell :=
      setLIntegral_lift_cellImage (Λ.supercell l hl) 0
        ((measurable_one.indicator hW).mul hG)
    _ = _ := by rw [cellMeasure, lintegral_smul_measure, smul_eq_mul, Lattice.vol]

/-- Primitive-translation invariance of a nonnegative density on the supercell torus, in the form
proved for the column density (`GroundCell.columnDensity_translate`) and the tag kinetic density
(`kinetic_translate`). -/
def PrimitiveInvariant (F : Cell → ℝ≥0∞) : Prop :=
  ∀ t : Cell, l • t = 0 → ∀ g : Cell → ℝ≥0∞, Measurable g →
    ∫⁻ x, g (x + t) * F x ∂cellMeasure (Λ.supercell l hl) =
      ∫⁻ x, g x * F x ∂cellMeasure (Λ.supercell l hl)

/-- **Equal tiles.** A primitive-invariant density lifted to physical space has the same integral
over every primitive tile. -/
theorem setLIntegral_lift_tile_eq {F : Cell → ℝ≥0∞} (hF : Measurable F)
    (hinv : PrimitiveInvariant Λ l hl F) (m : Fin 3 → ℤ) :
    ∫⁻ y in fromCoord Λ '' cellCube m, (Λ.supercell l hl).lift F y =
      ∫⁻ y in fromCoord Λ '' cellCube 0, (Λ.supercell l hl).lift F y := by
  let π := (Λ.supercell l hl).lift (id : Cell → Cell)
  let v := primVec Λ m
  let t := π v
  have ht : l • t = 0 := nsmul_lift_primVec Λ l hl m
  have hmp : MeasurePreserving (fun y : Phys => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hlift : Measurable ((Λ.supercell l hl).lift F) :=
    hF.comp (measurable_liftId (Λ.supercell l hl))
  have hW := measurableSet_tileWindow l
  have h1 : ∫⁻ y in fromCoord Λ '' cellCube m, (Λ.supercell l hl).lift F y =
      ∫⁻ y in fromCoord Λ '' cellCube 0, F (π y + t) := by
    rw [← hmp.setLIntegral_comp_preimage (measurableSet_cellImage Λ m) hlift, preimage_tile Λ m]
    refine lintegral_congr fun y => ?_
    exact congrArg F (lift_id_add (Λ.supercell l hl) y v)
  have hG : Measurable fun θ => F (θ + t) := hF.comp (measurable_add_const t)
  rw [h1, setLIntegral_tile_eq Λ l hl hG,
    show (∫⁻ y in fromCoord Λ '' cellCube 0, (Λ.supercell l hl).lift F y) =
      ∫⁻ y in fromCoord Λ '' cellCube 0, F (π y) from rfl,
    setLIntegral_tile_eq Λ l hl hF]
  have hRI : (cellMeasure (Λ.supercell l hl)).IsAddRightInvariant := by
    unfold cellMeasure μcell; infer_instance
  have hshift := hinv t ht (fun θ => (tileWindow l).indicator 1 (θ - t))
    ((measurable_one.indicator hW).comp (measurable_sub_const t))
  simp only [add_sub_cancel_right] at hshift
  rw [hshift, ← lintegral_add_right_eq_self
    (fun θ => (tileWindow l).indicator 1 (θ - t) * F θ) t]
  simp only [add_sub_cancel_right]

/-- **Mass of a primitive tile.** A primitive-invariant density lifted to physical space carries
at most `l⁻³` times its supercell integral on every primitive tile. -/
theorem setLIntegral_lift_tile_le {F : Cell → ℝ≥0∞} (hF : Measurable F)
    (hinv : PrimitiveInvariant Λ l hl F) (m : Fin 3 → ℤ) :
    ∫⁻ y in fromCoord Λ '' cellCube m, (Λ.supercell l hl).lift F y ≤
      ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl) := by
  let P : (Fin 3 → Fin l) → Set Phys := fun b => fromCoord Λ '' cellCube fun i => ((b i : ℕ) : ℤ)
  have hPm (b : Fin 3 → Fin l) : MeasurableSet (P b) := measurableSet_cellImage Λ _
  have hdisj : Pairwise (Disjoint on P) := by
    intro b b' hbb'
    refine pairwiseDisjoint_cellImage Λ fun h => hbb' ?_
    funext i
    exact Fin.ext (by exact_mod_cast congrFun h i)
  have hsub : (⋃ b, P b) ⊆ fromCoord (Λ.supercell l hl) '' cellCube 0 :=
    iUnion_subset fun b => tile_subset_supertile Λ l hl fun i =>
      ⟨Int.natCast_nonneg _, by have := (b i).isLt; omega⟩
  have hlift : Measurable ((Λ.supercell l hl).lift F) :=
    hF.comp (measurable_liftId (Λ.supercell l hl))
  have hQ : ∫⁻ y in fromCoord (Λ.supercell l hl) '' cellCube 0, (Λ.supercell l hl).lift F y =
      ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl) := by
    change ∫⁻ y in fromCoord (Λ.supercell l hl) '' cellCube 0,
      F ((Λ.supercell l hl).lift id y) = _
    rw [setLIntegral_lift_cellImage (Λ.supercell l hl) 0 hF, cellMeasure,
      lintegral_smul_measure, smul_eq_mul, Lattice.vol]
  have hsum : (l : ℝ≥0∞) ^ 3 * ∫⁻ y in fromCoord Λ '' cellCube 0, (Λ.supercell l hl).lift F y ≤
      ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl) := by
    calc
      (l : ℝ≥0∞) ^ 3 * ∫⁻ y in fromCoord Λ '' cellCube 0, (Λ.supercell l hl).lift F y =
          ∑ b, ∫⁻ y in P b, (Λ.supercell l hl).lift F y := by
        simp only [P, setLIntegral_lift_tile_eq Λ l hl hF hinv, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      _ = ∫⁻ y in ⋃ b, P b, (Λ.supercell l hl).lift F y := by
        rw [lintegral_iUnion hPm hdisj, tsum_fintype]
      _ ≤ _ := (lintegral_mono_set hsub).trans_eq hQ
  have hl3 : (l : ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show l ≠ 0 by omega))
  have hl3' : (l : ℝ≥0∞) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top l)
  have hinvl : ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) = ((l : ℝ≥0∞) ^ 3)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg l),
      ENNReal.ofReal_natCast]
  rw [setLIntegral_lift_tile_eq Λ l hl hF hinv m, hinvl]
  calc
    ∫⁻ y in fromCoord Λ '' cellCube 0, (Λ.supercell l hl).lift F y =
        ((l : ℝ≥0∞) ^ 3)⁻¹ * ((l : ℝ≥0∞) ^ 3 *
          ∫⁻ y in fromCoord Λ '' cellCube 0, (Λ.supercell l hl).lift F y) :=
      (ENNReal.inv_mul_cancel_left hl3 hl3').symm
    _ ≤ _ := by gcongr

/-! ### Gaussian weights -/

/-- A majorant of the Gaussian of width `s` on the primitive tile with index `j` relative to the
tile of the centre. It does not depend on the centre. -/
def primitiveGaussMajorant (s : ℝ) (j : Fin 3 → ℤ) : ℝ :=
  ∏ i : Fin 3, Real.exp (-((6 * (invCoordLip Λ + 1) ^ 2 * s ^ 2)⁻¹ * gaussShift 1 (j i) ^ 2))

/-- The lattice sum of `primitiveGaussMajorant`. -/
def primitiveGaussConst (s : ℝ) : ℝ := ∑' j, primitiveGaussMajorant Λ s j

theorem primitiveGaussMajorant_nonneg (s : ℝ) (j : Fin 3 → ℤ) :
    0 ≤ primitiveGaussMajorant Λ s j :=
  Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

theorem primitiveGaussConst_nonneg (s : ℝ) : 0 ≤ primitiveGaussConst Λ s :=
  tsum_nonneg (primitiveGaussMajorant_nonneg Λ s)

theorem summable_primitiveGaussMajorant {s : ℝ} (hs : 0 < s) :
    Summable (primitiveGaussMajorant Λ s) := by
  have hK : 0 < invCoordLip Λ + 1 := by linarith [invCoordLip_nonneg Λ]
  let a := (6 * (invCoordLip Λ + 1) ^ 2 * s ^ 2)⁻¹
  have ha : 0 < a := by positivity
  let f : ℤ → ℝ := fun k => Real.exp (-(a * gaussShift 1 k ^ 2))
  have h1 : Summable f := summable_gaussShift ha zero_le_one
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * f p.2.1 * f p.2.2 := by
    simpa [mul_assoc] using h1.mul_of_nonneg h23 (fun _ => (Real.exp_pos _).le)
      (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hsum : Summable fun n : Fin 3 → ℤ => f (n 0) * f (n 1) * f (n 2) :=
    (fin3IntEquivProd.summable_iff
      (f := fun p : ℤ × (ℤ × ℤ) => f p.1 * f p.2.1 * f p.2.2)).mpr h123
  refine hsum.congr fun n => ?_
  simp only [primitiveGaussMajorant, a, f, Fin.prod_univ_three]

private theorem gaussKernel_le_primitiveGaussMajorant (c : Phys) {s : ℝ} (hs : 0 < s)
    (m : Fin 3 → ℤ) {y : Phys} (hy : y ∈ fromCoord Λ '' cellCube m) :
    gaussKernel s (y - c) ≤
      primitiveGaussMajorant Λ s (m - fun i => ⌈toCoord Λ c i⌉ - 1) := by
  obtain ⟨θ, hθ, rfl⟩ := hy
  have hK : 0 < invCoordLip Λ + 1 := by linarith [invCoordLip_nonneg Λ]
  have hcoord (i : Fin 3) : |θ i - toCoord Λ c i| ≤
      (invCoordLip Λ + 1) * ‖fromCoord Λ θ - c‖ := by
    have h := abs_toCoord_sub_le Λ (fromCoord Λ θ) c i
    rw [toCoord_fromCoord] at h
    simpa [dist_eq_norm] using h.trans (mul_le_mul_of_nonneg_right
      (by linarith [invCoordLip_nonneg Λ]) dist_nonneg)
  have hshift (i : Fin 3) : gaussShift 1 ((m - fun i => ⌈toCoord Λ c i⌉ - 1) i) ≤
      (invCoordLip Λ + 1) * ‖fromCoord Λ θ - c‖ := by
    have hθi := hθ i
    have hc1 : toCoord Λ c i ≤ (⌈toCoord Λ c i⌉ : ℝ) := Int.le_ceil _
    have hc2 : (⌈toCoord Λ c i⌉ : ℝ) < toCoord Λ c i + 1 := Int.ceil_lt_add_one _
    set d : ℝ := (((m - fun i => ⌈toCoord Λ c i⌉ - 1) i : ℤ) : ℝ) with hd
    have hval : d = (m i : ℝ) - ((⌈toCoord Λ c i⌉ : ℝ) - 1) := by
      rw [hd]
      simp only [Pi.sub_apply]
      push_cast
      ring
    have hnear : |d - (θ i - toCoord Λ c i)| ≤ 1 := by
      rw [hval, abs_le]
      constructor <;> linarith [hθi.1, hθi.2]
    have htri := abs_sub_abs_le_abs_sub d (θ i - toCoord Λ c i)
    exact max_le (by linarith [hcoord i]) (mul_nonneg hK.le (norm_nonneg _))
  have hsum : ∑ i : Fin 3, gaussShift 1 ((m - fun i => ⌈toCoord Λ c i⌉ - 1) i) ^ 2 ≤
      3 * (invCoordLip Λ + 1) ^ 2 * ‖fromCoord Λ θ - c‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, ((invCoordLip Λ + 1) * ‖fromCoord Λ θ - c‖) ^ 2 := by
        apply Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (le_max_right _ _) (hshift i) 2
      _ = _ := by simp; ring
  let a := (6 * (invCoordLip Λ + 1) ^ 2 * s ^ 2)⁻¹
  have ha : 0 < a := by positivity
  have hid : a * (3 * (invCoordLip Λ + 1) ^ 2 * ‖fromCoord Λ θ - c‖ ^ 2) =
      ‖fromCoord Λ θ - c‖ ^ 2 / (2 * s ^ 2) := by
    dsimp [a]
    field_simp
    ring
  rw [gaussKernel, primitiveGaussMajorant, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  calc
    -(‖fromCoord Λ θ - c‖ ^ 2) / (2 * s ^ 2) =
        -(a * (3 * (invCoordLip Λ + 1) ^ 2 * ‖fromCoord Λ θ - c‖ ^ 2)) := by rw [hid, neg_div]
    _ ≤ -(a * ∑ i : Fin 3, gaussShift 1 ((m - fun i => ⌈toCoord Λ c i⌉ - 1) i) ^ 2) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hsum ha.le)
    _ = ∑ i : Fin 3, -(a * gaussShift 1 ((m - fun i => ⌈toCoord Λ c i⌉ - 1) i) ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_neg_distrib]

/-- **Gaussian weight of a primitive-invariant density.** The Gaussian of width `s` about any
centre, against the lifted density, is at most `primitiveGaussConst Λ s` times the mass per
primitive tile. The constant does not depend on the centre or the supercell size. -/
theorem lintegral_gauss_lift_tile_le {F : Cell → ℝ≥0∞} (hF : Measurable F)
    (hinv : PrimitiveInvariant Λ l hl F) (c : Phys) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (gaussKernel s x) * (Λ.supercell l hl).lift F (c + x) ≤
      ENNReal.ofReal (primitiveGaussConst Λ s) *
        (ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl)) := by
  let k : Fin 3 → ℤ := fun i => ⌈toCoord Λ c i⌉ - 1
  let G := (Λ.supercell l hl).lift F
  have hG : Measurable G := hF.comp (measurable_liftId (Λ.supercell l hl))
  let f : Phys → ℝ≥0∞ := fun y => ENNReal.ofReal (gaussKernel s (y - c)) * G y
  have htrans : ∫⁻ x, ENNReal.ofReal (gaussKernel s x) * G (c + x) = ∫⁻ y, f y := by
    rw [← lintegral_add_left_eq_self f c]
    refine lintegral_congr fun x => ?_
    simp only [f, add_sub_cancel_left]
  let a := ∫⁻ y in fromCoord Λ '' cellCube 0, G y
  change ∫⁻ x, ENNReal.ofReal (gaussKernel s x) * G (c + x) ≤ _
  rw [htrans, ← setLIntegral_univ, ← iUnion_cellImage Λ,
    lintegral_iUnion (measurableSet_cellImage Λ) (pairwiseDisjoint_cellImage Λ)]
  calc
    ∑' m, ∫⁻ y in fromCoord Λ '' cellCube m, f y ≤
        ∑' m, ENNReal.ofReal (primitiveGaussMajorant Λ s (m - k)) * a := by
      refine tsum_le_tsum fun m => ?_
      calc
        ∫⁻ y in fromCoord Λ '' cellCube m, f y ≤
            ∫⁻ y in fromCoord Λ '' cellCube m,
              ENNReal.ofReal (primitiveGaussMajorant Λ s (m - k)) * G y := by
          refine setLIntegral_mono' (measurableSet_cellImage Λ m) fun y hy => ?_
          simp only [f]
          gcongr
          exact gaussKernel_le_primitiveGaussMajorant Λ c hs m hy
        _ = ENNReal.ofReal (primitiveGaussMajorant Λ s (m - k)) * a := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_lift_tile_eq Λ l hl hF hinv m]
    _ = (∑' m, ENNReal.ofReal (primitiveGaussMajorant Λ s (m - k))) * a :=
      ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (primitiveGaussConst Λ s) * a := by
      congr 1
      have hshift := (Equiv.subRight k).tsum_eq
        (fun j => ENNReal.ofReal (primitiveGaussMajorant Λ s j))
      simp only [Equiv.subRight_apply] at hshift
      rw [hshift, primitiveGaussConst, ENNReal.ofReal_tsum_of_nonneg
        (primitiveGaussMajorant_nonneg Λ s) (summable_primitiveGaussMajorant Λ hs)]
    _ ≤ _ := by
      gcongr
      exact setLIntegral_lift_tile_le Λ l hl hF hinv 0

private theorem gaussKernel_tail_le {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) {x : Phys}
    (hx : R ≤ ‖x‖) :
    gaussKernel r x ≤ Real.exp (-(R ^ 2 / 4) / r ^ 2) * gaussKernel (2 * R) x := by
  have hR : 0 < R := hr.trans_le hrR
  have hr2 : 0 < r ^ 2 := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  have hrR2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  have hX : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR.le hx 2
  rw [gaussKernel, gaussKernel, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have key : R ^ 2 / 4 / r ^ 2 + ‖x‖ ^ 2 / (2 * (2 * R) ^ 2) ≤ ‖x‖ ^ 2 / (2 * r ^ 2) := by
    rw [div_div, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hX hR2.le, mul_le_mul_of_nonneg_left hrR2 hR2.le,
      mul_le_mul_of_nonneg_right hrR2 (sq_nonneg ‖x‖), mul_pos hr2 hR2]
  have e1 : -(‖x‖ ^ 2) / (2 * r ^ 2) = -(‖x‖ ^ 2 / (2 * r ^ 2)) := neg_div _ _
  have e2 : -(R ^ 2 / 4) / r ^ 2 + -(‖x‖ ^ 2) / (2 * (2 * R) ^ 2) =
      -(R ^ 2 / 4 / r ^ 2 + ‖x‖ ^ 2 / (2 * (2 * R) ^ 2)) := by ring
  rw [e1, e2]
  exact neg_le_neg key

/-- **Gaussian tail of a primitive-invariant density.** Outside the ball of radius `R`, the
Gaussian of width `r ≤ R` against the lifted density is at most
`primitiveGaussConst Λ (2R) · exp(-(R²/4)/r²)` times the mass per primitive tile. -/
theorem setLIntegral_gauss_tail_le {F : Cell → ℝ≥0∞} (hF : Measurable F)
    (hinv : PrimitiveInvariant Λ l hl F) (c : Phys) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫⁻ x in {x : Phys | R ≤ ‖x‖},
        ENNReal.ofReal (gaussKernel r x) * (Λ.supercell l hl).lift F (c + x) ≤
      ENNReal.ofReal (primitiveGaussConst Λ (2 * R) * Real.exp (-(R ^ 2 / 4) / r ^ 2)) *
        (ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl)) := by
  have hR : 0 < R := hr.trans_le hrR
  have hA : MeasurableSet {x : Phys | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  set e := Real.exp (-(R ^ 2 / 4) / r ^ 2)
  calc
    ∫⁻ x in {x : Phys | R ≤ ‖x‖},
        ENNReal.ofReal (gaussKernel r x) * (Λ.supercell l hl).lift F (c + x) ≤
        ∫⁻ x in {x : Phys | R ≤ ‖x‖}, ENNReal.ofReal e *
          (ENNReal.ofReal (gaussKernel (2 * R) x) * (Λ.supercell l hl).lift F (c + x)) := by
      refine setLIntegral_mono' hA fun x hx => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      gcongr
      exact gaussKernel_tail_le hr hrR hx
    _ ≤ ∫⁻ x, ENNReal.ofReal e *
          (ENNReal.ofReal (gaussKernel (2 * R) x) * (Λ.supercell l hl).lift F (c + x)) :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal e *
          ∫⁻ x, ENNReal.ofReal (gaussKernel (2 * R) x) * (Λ.supercell l hl).lift F (c + x) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal e * (ENNReal.ofReal (primitiveGaussConst Λ (2 * R)) *
          (ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl))) := by
      gcongr
      exact lintegral_gauss_lift_tile_le Λ l hl hF hinv c (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_mul (primitiveGaussConst_nonneg Λ _), ← mul_assoc,
        mul_comm (ENNReal.ofReal e)]

end Tiles

/-! ## The ground cell -/

namespace GroundCell

section Ground

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

theorem ofReal_rellichDensity (x : Cell) :
    ENNReal.ofReal (E.rellichDensity x) = ‖E.column x‖ₑ ^ 2 := by
  rw [rellichDensity, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem ofReal_rellichKinetic (x : Cell) :
    ENNReal.ofReal (E.rellichKinetic x) = ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2 := by
  rw [rellichKinetic, ENNReal.ofReal_sum_of_nonneg fun a _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem rellichDensity_nonneg (x : Cell) : 0 ≤ E.rellichDensity x := sq_nonneg _

theorem rellichKinetic_nonneg (x : Cell) : 0 ≤ E.rellichKinetic x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_rellichDensity : Measurable E.rellichDensity :=
  E.column_stronglyMeasurable.norm.measurable.pow_const 2

theorem measurable_rellichKinetic : Measurable E.rellichKinetic :=
  Finset.measurable_sum _ fun a _ => (E.columnGrad_stronglyMeasurable a).norm.measurable.pow_const 2

theorem ofReal_lift_rellichDensity (y : Phys) :
    ENNReal.ofReal ((Λ.supercell l hl).lift E.rellichDensity y) =
      (Λ.supercell l hl).lift (fun x => ‖E.column x‖ₑ ^ 2) y :=
  E.ofReal_rellichDensity _

theorem cellKinetic_nonneg : 0 ≤ E.cellKinetic :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg E.rellichKinetic_nonneg)

theorem primitiveInvariant_density :
    PrimitiveInvariant Λ l hl fun x => ‖E.column x‖ₑ ^ 2 :=
  fun t ht _ hg => E.columnDensity_translate t ht hg

theorem primitiveInvariant_kinetic :
    PrimitiveInvariant Λ l hl fun x => ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2 :=
  fun t ht g hg => kinetic_translate E t ht g hg

/-- The column density per primitive cell is the electron number of the motif. -/
theorem density_tile_mass :
    ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) *
        ∫⁻ θ, ‖E.column θ‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) = ENNReal.ofReal M.q := by
  rw [E.lintegral_column_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

/-- The tag kinetic density per primitive cell is `cellKinetic`. -/
theorem kinetic_tile_mass :
    ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) *
        ∫⁻ θ, ∑ a : Fin 3, ‖E.columnGrad a θ‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) =
      ENNReal.ofReal E.cellKinetic := by
  have h : ∫⁻ θ, ∑ a : Fin 3, ‖E.columnGrad a θ‖ₑ ^ 2 ∂cellMeasure (Λ.supercell l hl) =
      ENNReal.ofReal (∫ θ, E.rellichKinetic θ ∂cellMeasure (Λ.supercell l hl)) := by
    rw [ofReal_integral_eq_lintegral_ofReal E.integrable_rellichKinetic
      (ae_of_all _ E.rellichKinetic_nonneg)]
    simp only [ofReal_rellichKinetic]
  rw [h, ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), cellKinetic]

/-- Integrability of the Gaussian tail integrand on all of physical space. -/
theorem integrable_gauss_lift_tail (c : Phys) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x)) :=
  integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one (φ := gaussKernel r)
    (by unfold gaussKernel; fun_prop)
    (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul])
    ((E.rellich_isLaplacian).1.add E.integrable_rellichKinetic_μcell)

end Ground

end GroundCell

end ThermalCrystals.Ground
