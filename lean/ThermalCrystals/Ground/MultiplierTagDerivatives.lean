module

public import ThermalCrystals.Ground.TwoColumnGraph
public import ThermalCrystals.Ground.ColumnChartKernel

/-!
# Chart gradients in either tagged position

The other position is held and its coordinates belong to the fibre measure.
For each tag, the scalar weak identity and the square-integrable slices
supply `ColumnChart.weakGradient_of_entries`. Multiplication by the cutoff
of the held position gives the corresponding product-chart result.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate

namespace ThermalCrystals.Ground

open Interacting
open ForceBalance

/-! ## Configurations with two tags -/

private theorem tagJoin_rfl_eq_cons {n : ℕ} (p : (Cell × Fin 2) × (Fin n → Cell × Fin 2)) :
    tagJoin (N := n + 1) (n := n) rfl p = Fin.cons p.1 p.2 := by
  funext i
  rw [tagJoin_apply]
  rfl

private theorem twoTagJoin_rfl_eq_cons {m : ℕ}
    (w : ((Cell × Fin 2) × (Cell × Fin 2)) × (Fin m → Cell × Fin 2)) :
    twoTagJoin (N := m + 2) (n := m) rfl w = Fin.cons w.1.1 (Fin.cons w.1.2 w.2) := by
  funext i
  simp only [twoTagJoin, MeasurableEquiv.coe_trans, Function.comp_apply, tagJoin_apply]
  change (Fin.cons (α := fun _ => Cell × Fin 2) w.1.1
    (tagJoin (N := m + 1) (n := m) rfl (w.1.2, w.2))) (Fin.cast _ i) = _
  rw [tagJoin_rfl_eq_cons]
  rfl

/-- The first tag of a two-tag configuration is electron `0` of a configuration of the other
electrons. -/
theorem chartTag_zero_twoTagJoin (S : Lattice) {m : ℕ} (x : Phys) (y : Cell) (σ τ : Fin 2)
    (q : Fin m → Cell × Fin 2) :
    chartTag S 0 ((σ, tagJoin (N := m + 1) (n := m) rfl ((y, τ), q)), x) =
      twoTagJoin (N := m + 2) (n := m) rfl (((S.lift id x, σ), (y, τ)), q) := by
  rw [twoTagJoin_rfl_eq_cons, tagJoin_rfl_eq_cons]
  simp only [chartTag, placeTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_zero' _ _

/-- The second tag of a two-tag configuration is electron `1` of a configuration of the other
electrons. -/
theorem chartTag_one_twoTagJoin (S : Lattice) {m : ℕ} (y : Phys) (x : Cell) (σ τ : Fin 2)
    (q : Fin m → Cell × Fin 2) :
    chartTag S 1 ((τ, tagJoin (N := m + 1) (n := m) rfl ((x, σ), q)), y) =
      twoTagJoin (N := m + 2) (n := m) rfl (((x, σ), (S.lift id y, τ)), q) := by
  rw [twoTagJoin_rfl_eq_cons, tagJoin_rfl_eq_cons]
  simp only [chartTag, placeTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α := fun _ => Cell × Fin 2) (Fin.succ (0 : Fin (m + 1)))
    (S.lift id y, τ) (Fin.cons (x, σ) q) = _
  rw [Fin.insertNth_succ_cons, Fin.insertNth_zero']

/-- A tag position and the fibre of two tags give a
configuration of the electrons other than the second tag. -/
private def placeSecondTag (m : ℕ) :
    Cell × (Fin 2 × (Fin 2 × (Fin m → Cell × Fin 2))) → TagFibre (m + 1) :=
  fun w => (w.2.1, tagJoin (N := m + 1) (n := m) rfl ((w.1, w.2.2.1), w.2.2.2))

private theorem measurePreserving_placeSecondTag (S : Lattice) (m : ℕ) :
    MeasurePreserving (placeSecondTag m)
      ((cellMeasure S).prod ((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S m))))
      (tagFibreMeasure S (m + 1)) := by
  let μ := cellMeasure S
  let c := (Measure.count : Measure (Fin 2))
  let ν := fermionConfigMeasure S m
  have h₁ := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ c (c.prod ν))
  have h₂ := (Measure.measurePreserving_swap (μ := μ) (ν := c)).prod (MeasurePreserving.id (c.prod ν))
  have h₃ := measurePreserving_prodAssoc c μ (c.prod ν)
  have h₄ := (MeasurePreserving.id c).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μ c ν))
  have h₅ := (MeasurePreserving.id c).prod
    ((measurePreserving_tagJoin S (N := m + 1) (n := m) rfl))
  have h := h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  unfold tagFibreMeasure
  exact h

private theorem ae_placeSecondTag (S : Lattice) (m : ℕ) {P : TagFibre (m + 1) → Prop}
    (h : ∀ᵐ z ∂tagFibreMeasure S (m + 1), P z) :
    ∀ᵐ u ∂cellMeasure S, ∀ᵐ w ∂((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S m))),
      P (placeSecondTag m (u, w)) :=
  Measure.ae_ae_of_ae_prod ((measurePreserving_placeSecondTag S m).quasiMeasurePreserving.ae h)

/-- Swapping the two tag spins preserves the two-tag fibre measure. -/
private theorem ae_swapSpins (S : Lattice) (m : ℕ)
    {P : Fin 2 × (Fin 2 × (Fin m → Cell × Fin 2)) → Prop}
    (h : ∀ᵐ w ∂((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S m))), P w) :
    ∀ᵐ w ∂((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S m))),
      P (w.2.1, w.1, w.2.2) := by
  let c := (Measure.count : Measure (Fin 2))
  let ν := fermionConfigMeasure S m
  have h₁ := MeasurePreserving.symm _ (measurePreserving_prodAssoc c c ν)
  have h₂ := (Measure.measurePreserving_swap (μ := c) (ν := c)).prod (MeasurePreserving.id ν)
  have h₃ := measurePreserving_prodAssoc c c ν
  have hmp := h₃.comp (h₂.comp h₁)
  exact hmp.quasiMeasurePreserving.ae h

/-! ## The entries at one electron -/

/-- The complex entry identity, for any electron. -/
private theorem chart_complex_entry_coordinate {S : Lattice} {n : ℕ} (b : Fin 3 → ℝ) (i : Fin (n + 1))
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (c : ℂ)
    (v : SpaceSpinL2 S (n + 1)) (hv : sectorMemH1 S v) :
    ∀ᵐ z ∂tagFibreMeasure S n, ∀ φ : Phys → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ w : Phys,
      ∫ y, (fderiv ℝ φ y w : ℂ) * (χ y * (c * v (chartTag S i (z, y)))) =
        -∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) *
          (gradient χ y a * (c * v (chartTag S i (z, y))) + χ y *
            (c * hardySectorGradient S v i a (chartTag S i (z, y)))) := by
  filter_upwards [chart_column_H1 S b i χ smooth compact inside Complex.reCLM v hv,
    chart_column_H1 S b i χ smooth compact inside Complex.imCLM v hv] with z hre him
  intro φ hφ hcs w
  let T : Phys → SectorConfig (n + 1) := fun y => chartTag S i (z, y)
  let u : Phys → ℂ := fun y => χ y * v (T y)
  let d : Fin 3 → Phys → ℂ := fun a y =>
    gradient χ y a * v (T y) + χ y * hardySectorGradient S v i a (T y)
  have hre' : RealAnalysis.H1.IsH1Gradient (fun y => (u y).re)
      (fun y => WithLp.toLp 2 (fun a => (d a y).re)) := by
    have hfun : (fun y => (u y).re) = (fun y => χ y * (v (T y)).re) := by
      funext y; simp [u]
    have hgrad : (fun y => WithLp.toLp 2 (fun a => (d a y).re)) =
        (fun y => WithLp.toLp 2 (fun a => gradient χ y a * (v (T y)).re + χ y *
          (hardySectorGradient S v i a (T y)).re)) := by
      funext y; congr 1; funext a; simp [d]
    rw [hfun, hgrad]; exact hre
  have him' : RealAnalysis.H1.IsH1Gradient (fun y => (u y).im)
      (fun y => WithLp.toLp 2 (fun a => (d a y).im)) := by
    have hfun : (fun y => (u y).im) = (fun y => χ y * (v (T y)).im) := by
      funext y; simp [u]
    have hgrad : (fun y => WithLp.toLp 2 (fun a => (d a y).im)) =
        (fun y => WithLp.toLp 2 (fun a => gradient χ y a * (v (T y)).im + χ y *
          (hardySectorGradient S v i a (T y)).im)) := by
      funext y; congr 1; funext a; simp [d]
    rw [hfun, hgrad]; exact him
  have base : (∫ y, (fderiv ℝ φ y w : ℂ) * u y) =
      -∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) * d a y :=
    ColumnChart.complex_weak_of_re_im hre' him' φ hφ hcs w
  calc
    (∫ y, (fderiv ℝ φ y w : ℂ) * (χ y * (c * v (chartTag S i (z, y))))) =
        c * ∫ y, (fderiv ℝ φ y w : ℂ) * u y := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp only [u, T]; ring
    _ = c * (-∫ y, (φ y : ℂ) * ∑ a, (w a : ℂ) * d a y) := by rw [base]
    _ = _ := by
      rw [mul_neg, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [d, T, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring

/-- Entry identity in the first tag, for almost every second-tag position. -/
private theorem twoTag_entry_first {S : Lattice} {N m : ℕ} (hN : N = m + 2) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (c : ℂ)
    (v : SpaceSpinL2 S N) (hv : sectorMemH1 S v) :
    ∀ᵐ y ∂cellMeasure S, ∀ᵐ w ∂((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S m))),
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ e : Phys,
      ∫ x, (fderiv ℝ φ x e : ℂ) *
          (χ x * (c * v (twoTagJoin hN (((S.lift id x, w.1), (y, w.2.1)), w.2.2)))) =
        -∫ x, (φ x : ℂ) * ∑ a, (e a : ℂ) *
          (gradient χ x a * (c * v (twoTagJoin hN (((S.lift id x, w.1), (y, w.2.1)), w.2.2))) +
            χ x * (c * hardySectorGradient S v (firstTagIndex hN) a
              (twoTagJoin hN (((S.lift id x, w.1), (y, w.2.1)), w.2.2)))) := by
  subst hN
  filter_upwards [ae_placeSecondTag S m
    (chart_complex_entry_coordinate (n := m + 1) b 0 χ smooth compact inside c v hv)] with y hy
  filter_upwards [hy] with w hw
  simp only [placeSecondTag, chartTag_zero_twoTagJoin] at hw
  exact hw

/-- Entry identity in the second tag, for almost every first-tag position. -/
private theorem twoTag_entry_second {S : Lattice} {N m : ℕ} (hN : N = m + 2) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (c : ℂ)
    (v : SpaceSpinL2 S N) (hv : sectorMemH1 S v) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ w ∂((Measure.count : Measure (Fin 2)).prod
        ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S m))),
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ e : Phys,
      ∫ y, (fderiv ℝ φ y e : ℂ) *
          (χ y * (c * v (twoTagJoin hN (((x, w.1), (S.lift id y, w.2.1)), w.2.2)))) =
        -∫ y, (φ y : ℂ) * ∑ a, (e a : ℂ) *
          (gradient χ y a * (c * v (twoTagJoin hN (((x, w.1), (S.lift id y, w.2.1)), w.2.2))) +
            χ y * (c * hardySectorGradient S v (secondTagIndex hN) a
              (twoTagJoin hN (((x, w.1), (S.lift id y, w.2.1)), w.2.2)))) := by
  subst hN
  filter_upwards [ae_placeSecondTag S m
    (chart_complex_entry_coordinate (n := m + 1) b 1 χ smooth compact inside c v hv)] with x hx
  filter_upwards [ae_swapSpins S m hx] with w hw
  simp only [placeSecondTag, chartTag_one_twoTagJoin] at hw
  exact hw

/-! ## Slices of jointly square-integrable two-variable kernels -/

private theorem ae_slice_memLp_second {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] {μ : Measure Cell} [SFinite μ] (F : Cell × Cell → Y → ℂ)
    (hF : StronglyMeasurable (uncurry F))
    (hfin : ∫⁻ p, ‖uncurry F p‖ₑ ^ 2 ∂((μ.prod μ).prod ν) < ⊤) :
    ∀ᵐ y ∂μ, MemLp (uncurry fun x p => F (x, y) p) 2 (μ.prod ν) := by
  have hm : Measurable fun p : (Cell × Cell) × Y => ‖uncurry F p‖ₑ ^ 2 :=
    hF.measurable.eNorm.pow_const 2
  let G : Cell → Cell → ℝ≥0∞ := fun x y => ∫⁻ p, ‖F (x, y) p‖ₑ ^ 2 ∂ν
  have hG : Measurable (uncurry G) := hm.lintegral_prod_right'
  have heq : ∫⁻ p, ‖uncurry F p‖ₑ ^ 2 ∂((μ.prod μ).prod ν) = ∫⁻ y, ∫⁻ x, G x y ∂μ ∂μ := by
    rw [lintegral_prod _ hm.aemeasurable]
    change ∫⁻ xy, uncurry G xy ∂(μ.prod μ) = _
    rw [lintegral_prod _ hG.aemeasurable]
    exact lintegral_lintegral_swap hG.aemeasurable
  rw [heq] at hfin
  have hGy : Measurable fun y => ∫⁻ x, G x y ∂μ :=
    (hG.comp measurable_swap).lintegral_prod_right'
  filter_upwards [ae_lt_top hGy hfin.ne] with y hy
  have hs : StronglyMeasurable (uncurry fun x p => F (x, y) p) :=
    hF.comp_measurable ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine (memLp_two_iff_lintegral hs.aestronglyMeasurable).2 ?_
  rw [lintegral_prod _ (hs.measurable.eNorm.pow_const 2).aemeasurable]
  exact hy

private theorem ae_slice_memLp_first {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SFinite ν] {μ : Measure Cell} [SFinite μ] (F : Cell × Cell → Y → ℂ)
    (hF : StronglyMeasurable (uncurry F))
    (hfin : ∫⁻ p, ‖uncurry F p‖ₑ ^ 2 ∂((μ.prod μ).prod ν) < ⊤) :
    ∀ᵐ x ∂μ, MemLp (uncurry fun y p => F (x, y) p) 2 (μ.prod ν) := by
  have hm : Measurable fun p : (Cell × Cell) × Y => ‖uncurry F p‖ₑ ^ 2 :=
    hF.measurable.eNorm.pow_const 2
  let G : Cell → Cell → ℝ≥0∞ := fun x y => ∫⁻ p, ‖F (x, y) p‖ₑ ^ 2 ∂ν
  have hG : Measurable (uncurry G) := hm.lintegral_prod_right'
  have heq : ∫⁻ p, ‖uncurry F p‖ₑ ^ 2 ∂((μ.prod μ).prod ν) = ∫⁻ x, ∫⁻ y, G x y ∂μ ∂μ := by
    rw [lintegral_prod _ hm.aemeasurable]
    change ∫⁻ xy, uncurry G xy ∂(μ.prod μ) = _
    rw [lintegral_prod _ hG.aemeasurable]
    rfl
  rw [heq] at hfin
  have hGx : Measurable fun x => ∫⁻ y, G x y ∂μ := hG.lintegral_prod_right'
  filter_upwards [ae_lt_top hGx hfin.ne] with x hx
  have hs : StronglyMeasurable (uncurry fun y p => F (x, y) p) :=
    hF.comp_measurable ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  refine (memLp_two_iff_lintegral hs.aestronglyMeasurable).2 ?_
  rw [lintegral_prod _ (hs.measurable.eNorm.pow_const 2).aemeasurable]
  exact hx

private theorem sm_slice_second {Y : Type*} [MeasurableSpace Y] {F : Cell × Cell → Y → ℂ}
    (hF : StronglyMeasurable (uncurry F)) (y : Cell) :
    StronglyMeasurable (uncurry fun x p => F (x, y) p) :=
  hF.comp_measurable ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

private theorem sm_slice_first {Y : Type*} [MeasurableSpace Y] {F : Cell × Cell → Y → ℂ}
    (hF : StronglyMeasurable (uncurry F)) (x : Cell) :
    StronglyMeasurable (uncurry fun y p => F (x, y) p) :=
  hF.comp_measurable ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

/-- Hilbert weak gradients scale with real constants. -/
theorem HasHilbertWeakGradient.real_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : Phys → H} {g : Fin 3 → Phys → H}
    (hw : HasHilbertWeakGradient f g) (c : ℝ) :
    HasHilbertWeakGradient (fun x => c • f x) (fun a x => c • g a x) := by
  intro φ hφ hcs v
  have h := hw φ hφ hcs v
  calc (∫ x, fderiv ℝ φ x v • c • f x) = c • ∫ x, fderiv ℝ φ x v • f x := by
        rw [← integral_smul]
        congr 1; funext x; rw [smul_comm]
    _ = c • -∫ x, φ x • ∑ a, v a • g a x := by rw [h]
    _ = -∫ x, φ x • ∑ a, v a • c • g a x := by
        rw [smul_neg, ← integral_smul]
        congr 2; funext x
        rw [smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_comm]

theorem hasHilbertWeakGradient_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    HasHilbertWeakGradient (fun _ => (0 : H)) (fun _ _ => (0 : H)) := by
  intro φ _ _ v
  simp

/-! ## Slices of a ground-weighted family -/

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "NN" => M.q * l ^ 3

private theorem family_entry_first (hN : 2 ≤ NN) (f : ℕ → SpaceSpinL2 S NN)
    (hf : ∀ k, sectorMemH1 S (f k)) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) :
    ∀ᵐ y ∂cellMeasure S, ∀ᵐ p ∂twoTagColumnMeasure S (NN - 2),
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ e : Phys,
      ∫ x, (fderiv ℝ φ x e : ℂ) * (χ x * E.twoLevelColumnFun hN f ((Λ.supercell l hl).lift id x, y) p) =
        -∫ x, (φ x : ℂ) * ∑ a, (e a : ℂ) *
          (gradient χ x a * E.twoLevelColumnFun hN f ((Λ.supercell l hl).lift id x, y) p +
            χ x * E.twoLevelColumnFun hN (fun k => hardySectorGradient S (f k)
              (firstTagIndex (n := NN - 2) (by omega)) a) ((Λ.supercell l hl).lift id x, y) p) := by
  have hk (k : ℕ) := twoTag_entry_first (m := NN - 2) (by omega) b χ smooth compact
    inside (Real.sqrt (E.weight k * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) (f k)
    (hf k)
  filter_upwards [ae_all_iff.2 hk] with y hy
  exact ae_columnMeasure' fun k => hy k

private theorem family_entry_second (hN : 2 ≤ NN) (f : ℕ → SpaceSpinL2 S NN)
    (hf : ∀ k, sectorMemH1 S (f k)) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) :
    ∀ᵐ x ∂cellMeasure S, ∀ᵐ p ∂twoTagColumnMeasure S (NN - 2),
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ e : Phys,
      ∫ y, (fderiv ℝ φ y e : ℂ) * (χ y * E.twoLevelColumnFun hN f (x, (Λ.supercell l hl).lift id y) p) =
        -∫ y, (φ y : ℂ) * ∑ a, (e a : ℂ) *
          (gradient χ y a * E.twoLevelColumnFun hN f (x, (Λ.supercell l hl).lift id y) p +
            χ y * E.twoLevelColumnFun hN (fun k => hardySectorGradient S (f k)
              (secondTagIndex (n := NN - 2) (by omega)) a) (x, (Λ.supercell l hl).lift id y) p) := by
  have hk (k : ℕ) := twoTag_entry_second (m := NN - 2) (by omega) b χ smooth compact
    inside (Real.sqrt (E.weight k * (NN : ℕ) * (NN - 1 : ℕ)) : ℂ) (f k)
    (hf k)
  filter_upwards [ae_all_iff.2 hk] with x hx
  exact ae_columnMeasure' fun k => hx k

/-- The first chart derivative of any family of sector H¹ columns weighted by Γ. -/
theorem family_chart_gradient_first (hN : 2 ≤ NN) (f : ℕ → SpaceSpinL2 S NN)
    (hf : ∀ k, sectorMemH1 S (f k)) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) :
    ∀ᵐ y ∂cellMeasure S,
      HasHilbertWeakGradient (fun x => χ x • E.twoLevelColumn hN f ((Λ.supercell l hl).lift id x, y))
        (fun a x => gradient χ x a • E.twoLevelColumn hN f ((Λ.supercell l hl).lift id x, y) +
          χ x • E.twoLevelColumn hN (fun k => hardySectorGradient S (f k) (firstTagIndex (n := NN-2) (by omega)) a) ((Λ.supercell l hl).lift id x, y)) := by
  have fmem := ae_slice_memLp_second (E.twoLevelColumnFun hN f)
    (E.twoLevelColumnFun_stronglyMeasurable hN _) (E.twoLevelColumnFun_lintegral_lt_top hN _)
  have hg (a : Fin 3) := ae_slice_memLp_second (E.twoLevelColumnFun hN fun k =>
      hardySectorGradient S (f k) (firstTagIndex (n := NN - 2) (by omega)) a)
    (E.twoLevelColumnFun_stronglyMeasurable hN _) (E.twoLevelColumnFun_lintegral_lt_top hN _)
  filter_upwards [fmem, ae_all_iff.2 hg, E.family_entry_first hN f hf b χ smooth compact inside]
    with y hfy hgy hey
  exact ColumnChart.weakGradient_of_entries (ν := twoTagColumnMeasure (Λ.supercell l hl) (NN - 2))
    (Λ.supercell l hl) b χ smooth compact inside
    (fun x p => E.twoLevelColumnFun hN f (x, y) p)
    (fun a x p => E.twoLevelColumnFun hN (fun k => hardySectorGradient S (f k)
      (firstTagIndex (n := NN - 2) (by omega)) a) (x, y) p)
    (sm_slice_second (E.twoLevelColumnFun_stronglyMeasurable hN _) y)
    (fun a => sm_slice_second (E.twoLevelColumnFun_stronglyMeasurable hN fun k =>
      hardySectorGradient (Λ.supercell l hl) (f k) (firstTagIndex (n := NN - 2) (by omega)) a)
      y)
    hfy hgy hey

/-- The second chart derivative of any family of sector H¹ columns weighted by Γ. -/
theorem family_chart_gradient_second (hN : 2 ≤ NN) (f : ℕ → SpaceSpinL2 S NN)
    (hf : ∀ k, sectorMemH1 S (f k)) (b : Fin 3 → ℝ) (χ : Phys → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) :
    ∀ᵐ x ∂cellMeasure S,
      HasHilbertWeakGradient (fun y => χ y • E.twoLevelColumn hN f (x, (Λ.supercell l hl).lift id y))
        (fun a y => gradient χ y a • E.twoLevelColumn hN f (x, (Λ.supercell l hl).lift id y) +
          χ y • E.twoLevelColumn hN (fun k => hardySectorGradient S (f k) (secondTagIndex (n := NN-2) (by omega)) a) (x, (Λ.supercell l hl).lift id y)) := by
  have fmem := ae_slice_memLp_first (E.twoLevelColumnFun hN f)
    (E.twoLevelColumnFun_stronglyMeasurable hN _) (E.twoLevelColumnFun_lintegral_lt_top hN _)
  have hg (a : Fin 3) := ae_slice_memLp_first (E.twoLevelColumnFun hN fun k =>
      hardySectorGradient S (f k) (secondTagIndex (n := NN - 2) (by omega)) a)
    (E.twoLevelColumnFun_stronglyMeasurable hN _) (E.twoLevelColumnFun_lintegral_lt_top hN _)
  filter_upwards [fmem, ae_all_iff.2 hg, E.family_entry_second hN f hf b χ smooth compact inside]
    with x hfx hgx hex
  exact ColumnChart.weakGradient_of_entries (ν := twoTagColumnMeasure (Λ.supercell l hl) (NN - 2))
    (Λ.supercell l hl) b χ smooth compact inside
    (fun y p => E.twoLevelColumnFun hN f (x, y) p)
    (fun a y p => E.twoLevelColumnFun hN (fun k => hardySectorGradient S (f k)
      (secondTagIndex (n := NN - 2) (by omega)) a) (x, y) p)
    (sm_slice_first (E.twoLevelColumnFun_stronglyMeasurable hN _) x)
    (fun a => sm_slice_first (E.twoLevelColumnFun_stronglyMeasurable hN fun k =>
      hardySectorGradient (Λ.supercell l hl) (f k) (secondTagIndex (n := NN - 2) (by omega)) a)
      x)
    hfx hgx hex

/-! ## Restoring the cutoff of the held position -/

/-- Transfer an almost-everywhere statement on the cell to almost every physical point, for a
statement that holds trivially off the chart. -/
private theorem ae_phys_of_ae_cell (b : Fin 3 → ℝ) {P : Cell → Prop} {Q : Phys → Prop}
    (h : ∀ᵐ u ∂cellMeasure S, P u)
    (hin : ∀ y ∈ hardyChartRegion (Λ.supercell l hl) b, P ((Λ.supercell l hl).lift id y) → Q y)
    (hout : ∀ y ∉ hardyChartRegion (Λ.supercell l hl) b, Q y) : ∀ᵐ y ∂(volume : Measure Phys), Q y := by
  have hD := measurableSet_hardyChartRegion (Λ.supercell l hl) b
  have h1 := (project_chart_preserving (Λ.supercell l hl) b).quasiMeasurePreserving.ae h
  rw [ae_restrict_iff' hD] at h1
  filter_upwards [h1] with y hy
  by_cases hyD : y ∈ hardyChartRegion (Λ.supercell l hl) b
  · exact hin y hyD (hy hyD)
  · exact hout y hyD

private theorem eq_zero_off_chart {b : Fin 3 → ℝ} {ψ : Phys → ℝ}
    (inside : tsupport ψ ⊆ hardyChartRegion (Λ.supercell l hl) b) {y : Phys}
    (hy : y ∉ hardyChartRegion (Λ.supercell l hl) b) : ψ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (inside h)

/-- Product rule in the first position for an arbitrary weighted family. -/
theorem family_productChart_first (hN : 2 ≤ NN) (f : ℕ → SpaceSpinL2 S NN)
    (hf : ∀ k, sectorMemH1 S (f k)) (b b' : Fin 3 → ℝ)
    (χ ψ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (inside' : tsupport ψ ⊆ hardyChartRegion (Λ.supercell l hl) b') :
    ∀ᵐ y ∂(volume : Measure Phys),
      HasHilbertWeakGradient
        (fun x => (χ x * ψ y) • E.twoLevelColumn hN f ((Λ.supercell l hl).lift id x,
          (Λ.supercell l hl).lift id y))
        (fun a x => (gradient χ x a * ψ y) • E.twoLevelColumn hN f ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y) +
          (χ x * ψ y) • E.twoLevelColumn hN (fun k => hardySectorGradient S (f k) (firstTagIndex (n := NN-2) (by omega)) a) ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y)) := by
  refine ae_phys_of_ae_cell b' (E.family_chart_gradient_first hN f hf b χ smooth compact inside)
    (fun y _ hy => ?_) (fun y hy => ?_)
  · have := hy.real_smul (ψ y)
    convert this using 2 with x a
    · module
    · funext x
      module
  · have h0 := eq_zero_off_chart inside' hy
    simp only [h0, mul_zero, zero_smul, add_zero]
    exact hasHilbertWeakGradient_zero

/-- Product rule in the second position for an arbitrary weighted family. -/
theorem family_productChart_second (hN : 2 ≤ NN) (f : ℕ → SpaceSpinL2 S NN)
    (hf : ∀ k, sectorMemH1 S (f k)) (b b' : Fin 3 → ℝ)
    (χ ψ : Phys → ℝ) (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (inside' : tsupport ψ ⊆ hardyChartRegion (Λ.supercell l hl) b') :
    ∀ᵐ x ∂(volume : Measure Phys),
      HasHilbertWeakGradient
        (fun y => (χ x * ψ y) • E.twoLevelColumn hN f ((Λ.supercell l hl).lift id x,
          (Λ.supercell l hl).lift id y))
        (fun a y => (χ x * gradient ψ y a) • E.twoLevelColumn hN f ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y) +
          (χ x * ψ y) • E.twoLevelColumn hN (fun k => hardySectorGradient S (f k) (secondTagIndex (n := NN-2) (by omega)) a) ((Λ.supercell l hl).lift id x,
            (Λ.supercell l hl).lift id y)) := by
  refine ae_phys_of_ae_cell b (E.family_chart_gradient_second hN f hf b' ψ smooth compact
    inside') (fun x _ hx => ?_) (fun x hx => ?_)
  · have := hx.real_smul (χ x)
    convert this using 2 with y a
    · module
    · funext y
      module
  · have h0 := eq_zero_off_chart inside hx
    simp only [h0, zero_mul, zero_smul, add_zero]
    exact hasHilbertWeakGradient_zero

end GroundCell
end ThermalCrystals.Ground
