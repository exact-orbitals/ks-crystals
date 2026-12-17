import ThermalCrystals.Ground.ReceiverDomain
import ThermalCrystals.Ground.ChartCentre
import ThermalCrystals.Ground.EmptyShellColumn
import ThermalCrystals.Uniqueness.CellCover

/-!
# Averaging the spectator form over receivers

Props N, SH and R average the spectator form of one fixed column vector `v` over the receivers
`greenProjection S (y + t)` against a weight `w t`, and then treat the tag part of the Coulomb
energy pointwise in the spectators. This file supplies the averaging step. Throughout,
`S = Λ.supercell l hl`, `n = spectators M l` and `G = E.cell.green`.

* `GroundCell.integrable_spectatorCoulomb_column`, `GroundCell.integrable_tagPotential_column`,
  `GroundCell.columnCoulombForm_eq_tagPotential_add`: on the form domain the Coulomb form splits
  into the tag part `∫ tagPotential G z · |v|²` and the receiver-independent spectator part
  `∫ spectatorCoulomb G · |v|²`, both integrable.
* `integrable_receiverAverage_tagPotential`: for a measurable, bounded weight `w` vanishing outside
  a ball, `(t, p) ↦ w t · tagPotential G (greenProjection S (y + t)) p.2.2 · |v p|²` is integrable
  on `volume × columnMeasure S n`, for every `v` of the column space.
* `GroundCell.integral_receiverAverage_columnCoulombForm`,
  `GroundCell.integral_receiverAverage_spectatorForm` (with the integrability statements next to
  them): the weighted receiver average of the Coulomb form, and of the spectator form, is the
  integral of the averaged tag potential against `|v|²` plus `∫ w` times the receiver-independent
  terms.

Proof of the joint integrability. No Hardy inequality is used. The weight is bounded by `B` and
supported in a ball, which meets finitely many lattice cells (`Uniqueness.compact_subset_cells`),
so `∫ |w t| F(greenProjection S (y + t)) dt ≤ C ∫ F dμcell` for every measurable `F ≥ 0`
(`exists_lintegral_weight_greenProjection_le`). With `F θ = |G'(x - θ)|` this bounds the inner
integral of Tonelli uniformly in the spectator position `x`, and `∫ |v|² < ∞` finishes. Here `G'`
is the measurable even representative `evenGreen` of the Green class `G`; the passage from `G'`
back to the raw kernel uses that `t ↦ x - greenProjection S (y + t)` is quasi-measure-preserving.
The spectator part is integrable because it is the difference of the Coulomb integrand at one
receiver (integrable by the receiver independence of the form domain) and the tag part at that
receiver (integrable for almost every receiver by Fubini).
-/

noncomputable section

open MeasureTheory Set Function Filter Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

private local instance receiverAverage_cellHaar : μcell.IsAddHaarMeasure := by
  unfold μcell; infer_instance

private local instance receiverAverage_cellNeg : μcell.IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-! ## Weights on physical space and the projection to the cell -/

section Weight

/-- A measurable weight that is bounded and vanishes outside a ball is integrable. -/
theorem integrable_receiverWeight {w : Phys → ℝ} (hw : Measurable w)
    (hB : ∃ B, ∀ t, |w t| ≤ B) (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) : Integrable w := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨R, hR⟩ := hR
  have hsupp : support w ⊆ closedBall 0 R := fun t ht => by
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact ht (hR t (not_le.1 h).le)
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
  exact Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hw.aestronglyMeasurable
    (M := B) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hB t)

variable (S : Lattice)

/-- The projection `Phys → Cell` is quasi-measure-preserving from Lebesgue measure to the cell
measure: a null set of the cell has a null preimage. -/
theorem quasiMeasurePreserving_greenProjection :
    QuasiMeasurePreserving (greenProjection S) volume μcell := by
  have hπ : Measurable (greenProjection S) := measurable_liftId S
  refine ⟨hπ.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hπ hs]
  have h1 : ∀ᵐ z ∂μcell, z ∉ s := measure_eq_zero_iff_ae_notMem.1 h0
  have hae : ∀ᵐ z ∂cellMeasure S, z ∉ s := (ae_cellMeasure_iff S).2 h1
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_greenProjection_of_ae_cellMeasure S hae] with a ha
  rwa [Set.mem_preimage]

/-- `t ↦ x - greenProjection S (y + t)` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_sub_greenProjection (x : Cell) (y : Phys) :
    QuasiMeasurePreserving (fun t : Phys => x - greenProjection S (y + t)) volume μcell := by
  have h1 : MeasurePreserving (fun t : Phys => y + t) volume volume :=
    measurePreserving_add_left volume y
  have h2 : MeasurePreserving (fun θ : Cell => x + -θ) μcell μcell :=
    (measurePreserving_add_left μcell x).comp (Measure.measurePreserving_neg μcell)
  have h := h2.quasiMeasurePreserving.comp
    ((quasiMeasurePreserving_greenProjection S).comp h1.quasiMeasurePreserving)
  simpa only [sub_eq_add_neg, Function.comp_def] using h

/-- `t ↦ greenProjection S (y + t) - c` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_greenProjection_sub (y : Phys) (c : Cell) :
    QuasiMeasurePreserving (fun t : Phys => greenProjection S (y + t) - c) volume μcell := by
  have h1 : MeasurePreserving (fun t : Phys => y + t) volume volume :=
    measurePreserving_add_left volume y
  have h2 : MeasurePreserving (fun θ : Cell => θ + -c) μcell μcell :=
    measurePreserving_add_right μcell (-c)
  have h := h2.quasiMeasurePreserving.comp
    ((quasiMeasurePreserving_greenProjection S).comp h1.quasiMeasurePreserving)
  simpa only [sub_eq_add_neg, Function.comp_def] using h

/-- **The weighted lift bound.** For a weight bounded by `B` and vanishing outside the ball of
radius `R`, there is a finite constant `C` (depending on `S`, `y`, `B`, `R`) with
`∫ |w t| F(greenProjection S (y + t)) dt ≤ C ∫ F dμcell` for every measurable `F ≥ 0`: the ball
about `y` meets finitely many lattice cells. -/
theorem exists_lintegral_weight_greenProjection_le (y : Phys) {w : Phys → ℝ}
    (hB : ∃ B, ∀ t, |w t| ≤ B) (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ F : Cell → ℝ≥0∞, Measurable F →
      ∫⁻ t, ‖w t‖ₑ * F (greenProjection S (y + t)) ≤ C * ∫⁻ θ, F θ ∂μcell := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨R, hR⟩ := hR
  obtain ⟨s, hs⟩ := Uniqueness.compact_subset_cells S (isCompact_closedBall y R)
  refine ⟨ENNReal.ofReal B * ((s.card : ℝ≥0∞) * ENNReal.ofReal S.vol),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top), fun F hF => ?_⟩
  have hpt : ∀ t, ‖w t‖ₑ * F (greenProjection S (y + t)) ≤
      (closedBall y R).indicator (fun x => ENNReal.ofReal B * F (greenProjection S x)) (y + t) := by
    intro t
    by_cases ht : R ≤ ‖t‖
    · rw [hR t ht]
      simp
    · have hmem : y + t ∈ closedBall y R := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (not_le.1 ht).le
      rw [indicator_of_mem hmem]
      gcongr
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hB t)
  calc ∫⁻ t, ‖w t‖ₑ * F (greenProjection S (y + t))
      ≤ ∫⁻ t, (closedBall y R).indicator
          (fun x => ENNReal.ofReal B * F (greenProjection S x)) (y + t) := lintegral_mono hpt
    _ = ∫⁻ x, (closedBall y R).indicator
          (fun x => ENNReal.ofReal B * F (greenProjection S x)) x :=
        lintegral_add_left_eq_self _ y
    _ = ∫⁻ x in closedBall y R, ENNReal.ofReal B * F (greenProjection S x) :=
        lintegral_indicator measurableSet_closedBall _
    _ = ENNReal.ofReal B * ∫⁻ x in closedBall y R, F (S.lift id x) :=
        lintegral_const_mul _ (hF.comp (measurable_liftId S))
    _ ≤ ENNReal.ofReal B * ((s.card : ℝ≥0∞) * (ENNReal.ofReal S.vol * ∫⁻ θ, F θ ∂μcell)) := by
        gcongr
        exact Uniqueness.setLIntegral_lift_cover_le S s hs hF
    _ = ENNReal.ofReal B * ((s.card : ℝ≥0∞) * ENNReal.ofReal S.vol) * ∫⁻ θ, F θ ∂μcell := by
        ring

/-- **Joint integrability for one kernel.** For a measurable kernel `H` integrable on the cell, a
measurable position `X` on the column index and every column vector `v`,
`(t, p) ↦ w t · H(X p - greenProjection S (y + t)) · |v p|²` is integrable on
`volume × columnMeasure S n`. -/
theorem integrable_weight_kernel_greenProjection {n : ℕ} (y : Phys) {w : Phys → ℝ}
    (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B) (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0)
    {H : Cell → ℝ} (hHm : Measurable H) (hH : Integrable H μcell)
    {X : ColumnIndex n → Cell} (hX : Measurable X) (v : ColumnSpace S n) :
    Integrable (fun tp : Phys × ColumnIndex n =>
      w tp.1 * H (X tp.2 - greenProjection S (y + tp.1)) * ‖v tp.2‖ ^ 2)
      ((volume : Measure Phys).prod (columnMeasure S n)) := by
  obtain ⟨C, hC, hCF⟩ := exists_lintegral_weight_greenProjection_le S y hB hR
  have hπ : Measurable (greenProjection S) := measurable_liftId S
  have hv : Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hvm : Measurable fun p : ColumnIndex n => ‖v p‖ ^ 2 :=
    (Lp.stronglyMeasurable v).measurable.norm.pow_const 2
  have hm : Measurable fun tp : Phys × ColumnIndex n =>
      w tp.1 * H (X tp.2 - greenProjection S (y + tp.1)) * ‖v tp.2‖ ^ 2 :=
    ((hw.comp measurable_fst).mul (hHm.comp ((hX.comp measurable_snd).sub
      (hπ.comp (measurable_const.add measurable_fst))))).mul (hvm.comp measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm' _ hm.eNorm]
  have hin : ∀ p : ColumnIndex n,
      ∫⁻ t, ‖w t * H (X p - greenProjection S (y + t)) * ‖v p‖ ^ 2‖ₑ ≤
        C * (∫⁻ θ, ‖H θ‖ₑ ∂μcell) * ‖‖v p‖ ^ 2‖ₑ := by
    intro p
    simp only [eNorm_mul]
    rw [lintegral_mul_const' _ _ eNorm_ne_top]
    gcongr
    calc ∫⁻ t, ‖w t‖ₑ * ‖H (X p - greenProjection S (y + t))‖ₑ
        ≤ C * ∫⁻ θ, ‖H (X p - θ)‖ₑ ∂μcell :=
          hCF (fun θ => ‖H (X p - θ)‖ₑ) (hHm.comp (measurable_const.sub measurable_id)).eNorm
      _ = C * ∫⁻ θ, ‖H θ‖ₑ ∂μcell := by
          rw [lintegral_sub_left_eq_self (fun θ => ‖H θ‖ₑ) (X p)]
  calc ∫⁻ p, ∫⁻ t, ‖w t * H (X p - greenProjection S (y + t)) * ‖v p‖ ^ 2‖ₑ
        ∂volume ∂columnMeasure S n
      ≤ ∫⁻ p, C * (∫⁻ θ, ‖H θ‖ₑ ∂μcell) * ‖‖v p‖ ^ 2‖ₑ ∂columnMeasure S n :=
        lintegral_mono hin
    _ = C * (∫⁻ θ, ‖H θ‖ₑ ∂μcell) * ∫⁻ p, ‖‖v p‖ ^ 2‖ₑ ∂columnMeasure S n :=
        lintegral_const_mul _ hvm.eNorm
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top hH.2) hv.2

end Weight

/-! ## The tag potential averaged over receivers -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

section Average

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The joint integrability for a measurable, integrable and even kernel `H`. -/
private theorem integrable_receiverAverage_tagPotential_of_even (y : Phys) {w : Phys → ℝ}
    (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B) (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0)
    {H : Cell → ℝ} (hHm : Measurable H) (hH : Integrable H μcell) (heven : ∀ θ, H (-θ) = H θ)
    (v : ColumnSpace S n) :
    Integrable (fun tp : Phys × ColumnIndex n =>
      w tp.1 * tagPotential M l hl H (greenProjection S (y + tp.1)) tp.2.2.2 * ‖v tp.2‖ ^ 2)
      ((volume : Measure Phys).prod (columnMeasure S n)) := by
  let _ := M.fintypeSite
  have h1 : ∀ k : Fin n, Integrable (fun tp : Phys × ColumnIndex n =>
      w tp.1 * H ((tp.2.2.2 k).1 - greenProjection S (y + tp.1)) * ‖v tp.2‖ ^ 2)
      ((volume : Measure Phys).prod (columnMeasure S n)) := fun k =>
    integrable_weight_kernel_greenProjection S y hw hB hR hHm hH
      (X := fun p : ColumnIndex n => (p.2.2 k).1) (by fun_prop) v
  have h2 : ∀ (j : Fin 3 → Fin l) (s : M.Site), Integrable (fun tp : Phys × ColumnIndex n =>
      w tp.1 * H (nucleusCell M l hl j s - greenProjection S (y + tp.1)) * ‖v tp.2‖ ^ 2)
      ((volume : Measure Phys).prod (columnMeasure S n)) := fun j s =>
    integrable_weight_kernel_greenProjection S y hw hB hR hHm hH
      (X := fun _ => nucleusCell M l hl j s) measurable_const v
  refine ((integrable_finsetSum Finset.univ fun k _ => h1 k).sub
    (integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun s _ => (h2 j s).const_mul (M.charge s))).congr
    (ae_of_all _ fun tp => ?_)
  have he : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      H (greenProjection S (y + tp.1) - nucleusCell M l hl j s) =
        H (nucleusCell M l hl j s - greenProjection S (y + tp.1)) := fun j s => by
    rw [← neg_sub, heven]
  simp only [Pi.sub_apply]
  unfold tagPotential
  simp only [he, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  ring

/-- **Joint integrability of the averaged tag potential.** For a measurable weight `w` that is
bounded and vanishes outside a ball, every `y : Phys` and every column vector `v`,
`(t, p) ↦ w t · tagPotential G (greenProjection S (y + t)) p.2.2 · |v p|²` is integrable on
`volume × columnMeasure S n`, with the raw kernel `G = E.cell.green`. No form-domain hypothesis
is needed. -/
theorem integrable_receiverAverage_tagPotential (E : GroundCell M l hl) (y : Phys)
    {w : Phys → ℝ} (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B)
    (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) (v : ColumnSpace S n) :
    Integrable (fun tp : Phys × ColumnIndex n =>
      w tp.1 * tagPotential M l hl E.cell.green (greenProjection S (y + tp.1)) tp.2.2.2 *
        ‖v tp.2‖ ^ 2)
      ((volume : Measure Phys).prod (columnMeasure S n)) := by
  let _ := M.fintypeSite
  have hG := E.cell.green_eq
  have hπ : Measurable (greenProjection S) := measurable_liftId S
  have h' := integrable_receiverAverage_tagPotential_of_even y hw hB hR (evenGreen_measurable hG)
    (hG.1.congr (evenGreen_ae hG).symm) (evenGreen_neg hG) v
  have hk : ∀ k : Fin n, ∀ᵐ tp ∂((volume : Measure Phys).prod (columnMeasure S n)),
      evenGreen hG ((tp.2.2.2 k).1 - greenProjection S (y + tp.1)) =
        E.cell.green ((tp.2.2.2 k).1 - greenProjection S (y + tp.1)) := fun k =>
    (QuasiMeasurePreserving.prod_of_left
      (f := fun tp : Phys × ColumnIndex n => (tp.2.2.2 k).1 - greenProjection S (y + tp.1))
      (by fun_prop) (ae_of_all _ fun p =>
        quasiMeasurePreserving_sub_greenProjection S (p.2.2 k).1 y)).ae_eq_comp
      (evenGreen_ae hG)
  have hj : ∀ (j : Fin 3 → Fin l) (s : M.Site),
      ∀ᵐ tp ∂((volume : Measure Phys).prod (columnMeasure S n)),
        evenGreen hG (greenProjection S (y + tp.1) - nucleusCell M l hl j s) =
          E.cell.green (greenProjection S (y + tp.1) - nucleusCell M l hl j s) := fun j s =>
    ((quasiMeasurePreserving_greenProjection_sub S y (nucleusCell M l hl j s)).comp
      Measure.quasiMeasurePreserving_fst).ae_eq_comp (evenGreen_ae hG)
  refine h'.congr ?_
  filter_upwards [ae_all_iff.2 hk, ae_all_iff.2 fun j => ae_all_iff.2 (hj j)] with tp h1 h2
  rw [tagPotential_congr M hl h1 h2]

/-- The averaged tag potential against `|v|²` is integrable on the column index, for every
column vector `v`. -/
theorem integrable_receiverAverage_tagPotential_column (E : GroundCell M l hl) (y : Phys)
    {w : Phys → ℝ} (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B)
    (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) (v : ColumnSpace S n) :
    Integrable (fun p : ColumnIndex n =>
      (∫ t, w t * tagPotential M l hl E.cell.green (greenProjection S (y + t)) p.2.2) *
        ‖v p‖ ^ 2) (columnMeasure S n) :=
  (integrable_receiverAverage_tagPotential E y hw hB hR v).integral_prod_right.congr
    (ae_of_all _ fun p => by dsimp only; exact integral_mul_const _ _)

/-- Some receiver has an integrable tag part: Fubini over the receivers of a ball. -/
private theorem exists_integrable_tagPotential (E : GroundCell M l hl) (v : ColumnSpace S n) :
    ∃ z₀ : Cell, Integrable (fun p : ColumnIndex n =>
      tagPotential M l hl E.cell.green z₀ p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n) := by
  have hw : Measurable ((ball (0 : Phys) 1).indicator fun _ => (1 : ℝ)) :=
    measurable_const.indicator measurableSet_ball
  have hB : ∃ B, ∀ t, |(ball (0 : Phys) 1).indicator (fun _ => (1 : ℝ)) t| ≤ B :=
    ⟨1, fun t => by by_cases ht : t ∈ ball (0 : Phys) 1 <;> simp [ht]⟩
  have hR : ∃ R, ∀ t, R ≤ ‖t‖ → (ball (0 : Phys) 1).indicator (fun _ => (1 : ℝ)) t = 0 :=
    ⟨1, fun t ht => indicator_of_notMem (by rw [mem_ball_zero_iff]; exact not_lt.2 ht) _⟩
  have hj := (integrable_receiverAverage_tagPotential E 0 hw hB hR v).prod_right_ae
  obtain ⟨t, ht, hint⟩ : ∃ t ∈ ball (0 : Phys) 1, Integrable (fun p : ColumnIndex n =>
      (ball (0 : Phys) 1).indicator (fun _ => (1 : ℝ)) t *
        tagPotential M l hl E.cell.green (greenProjection S (0 + t)) p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure S n) := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    exact (measure_ball_pos volume (0 : Phys) one_pos).ne'
      (measure_mono_null (fun t ht => hcon t ht) (ae_iff.1 hj))
  refine ⟨greenProjection S (0 + t), hint.congr (ae_of_all _ fun p => ?_)⟩
  simp only [indicator_of_mem ht, one_mul]

end Average

/-! ## Splitting the Coulomb form -/

section Split

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l

/-- The Coulomb energy with the tag at `z` (any spin) is the tag potential plus the
spectator-only part. -/
private theorem coulomb_tagJoin_eq_tagPotential_add (G : Cell → ℝ) (z : Cell) (σ : Fin 2)
    (q : Fin n → Cell × Fin 2) :
    coulomb M l hl G (tagJoin hN ((z, σ), q)) =
      tagPotential M l hl G z q + spectatorCoulomb M l hl G q := by
  rw [coulomb_tagJoin_eq_taggedCoulomb, taggedCoulomb_eq_tagPotential_add]

/-- **The spectator part is integrable.** On the form domain at any receiver,
`spectatorCoulomb G · |v|²` is integrable on the column index. It does not name the receiver. -/
theorem GroundCell.integrable_spectatorCoulomb_column (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) :
    Integrable (fun p : ColumnIndex n =>
      spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n) := by
  obtain ⟨z₀, h₀⟩ := exists_integrable_tagPotential E v
  have hC := (spectatorFormDomain_receiver E z z₀ v hv).coulomb_integrable
  refine (hC.sub h₀).congr (ae_of_all _ fun p => ?_)
  simp only [Pi.sub_apply]
  rw [coulomb_tagJoin_eq_tagPotential_add]
  ring

/-- **The tag part at the receiver is integrable.** On the form domain at `z`,
`tagPotential G z · |v|²` is integrable on the column index. -/
theorem GroundCell.integrable_tagPotential_column (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) :
    Integrable (fun p : ColumnIndex n =>
      tagPotential M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n) := by
  refine (hv.coulomb_integrable.sub (E.integrable_spectatorCoulomb_column hv)).congr
    (ae_of_all _ fun p => ?_)
  simp only [Pi.sub_apply]
  rw [coulomb_tagJoin_eq_tagPotential_add]
  ring

/-- **Splitting the Coulomb form.** On the form domain at `z` the Coulomb form is the integral of
the tag potential at `z` plus the integral of the spectator-only part, both against `|v|²`. -/
theorem GroundCell.columnCoulombForm_eq_tagPotential_add (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) :
    E.columnCoulombForm z v =
      (∫ p, tagPotential M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n) +
        ∫ p, spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  rw [← integral_add (E.integrable_tagPotential_column hv)
    (E.integrable_spectatorCoulomb_column hv)]
  unfold GroundCell.columnCoulombForm
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  rw [coulomb_tagJoin_eq_tagPotential_add]
  ring

end Split

/-! ## Averaging the Coulomb form and the spectator form over receivers -/

section Receivers

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The weighted Coulomb form at the receiver `greenProjection S (y + t)` as the slice of the
joint integrand plus the weighted spectator part. -/
private theorem receiverAverage_columnCoulombForm_eq (E : GroundCell M l hl) {z : Cell}
    {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) (y : Phys) (w : Phys → ℝ)
    (t : Phys) :
    w t * E.columnCoulombForm (greenProjection S (y + t)) v =
      (∫ p, w t * tagPotential M l hl E.cell.green (greenProjection S (y + t)) p.2.2 *
          ‖v p‖ ^ 2 ∂columnMeasure S n) +
        w t * ∫ p, spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2
          ∂columnMeasure S n := by
  rw [E.columnCoulombForm_eq_tagPotential_add (spectatorFormDomain_receiver E z _ v hv),
    mul_add, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  ring

/-- **The receiver average of the Coulomb form is integrable**, for `v` in the form domain at
some receiver and a measurable, bounded weight vanishing outside a ball. -/
theorem GroundCell.integrable_receiverAverage_columnCoulombForm (E : GroundCell M l hl)
    {z : Cell} {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) (y : Phys)
    {w : Phys → ℝ} (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B)
    (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) :
    Integrable (fun t => w t * E.columnCoulombForm (greenProjection S (y + t)) v) := by
  have hF := integrable_receiverAverage_tagPotential E y hw hB hR v
  refine (hF.integral_prod_left.add
    ((integrable_receiverWeight hw hB hR).mul_const
      (∫ p, spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n))).congr
    (ae_of_all _ fun t => ?_)
  exact (receiverAverage_columnCoulombForm_eq E hv y w t).symm

/-- **Receiver average of the Coulomb form.** For `v` in the form domain at some receiver and a
measurable, bounded weight `w` vanishing outside a ball, the weighted average over `t` of the
Coulomb form at the receiver `greenProjection S (y + t)` is the integral over the column index of
`(∫ w t · tagPotential G (greenProjection S (y + t)) dt) · |v|²` plus `∫ w` times the spectator
part `∫ spectatorCoulomb G · |v|²`. -/
theorem GroundCell.integral_receiverAverage_columnCoulombForm (E : GroundCell M l hl)
    {z : Cell} {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) (y : Phys)
    {w : Phys → ℝ} (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B)
    (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) :
    ∫ t, w t * E.columnCoulombForm (greenProjection S (y + t)) v =
      (∫ p, (∫ t, w t * tagPotential M l hl E.cell.green (greenProjection S (y + t)) p.2.2) *
          ‖v p‖ ^ 2 ∂columnMeasure S n) +
        (∫ t, w t) * ∫ p, spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2
          ∂columnMeasure S n := by
  have hF := integrable_receiverAverage_tagPotential E y hw hB hR v
  have hwi := integrable_receiverWeight hw hB hR
  rw [integral_congr_ae (ae_of_all _ (receiverAverage_columnCoulombForm_eq E hv y w)),
    integral_add hF.integral_prod_left (hwi.mul_const _), integral_mul_const]
  congr 1
  rw [integral_integral_swap (f := fun t (p : ColumnIndex n) =>
    w t * tagPotential M l hl E.cell.green (greenProjection S (y + t)) p.2.2 * ‖v p‖ ^ 2) hF]
  exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; exact integral_mul_const _ _)

/-- **The receiver average of the spectator form is integrable.** -/
theorem GroundCell.integrable_receiverAverage_spectatorForm (E : GroundCell M l hl)
    {z : Cell} {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) (y : Phys)
    {w : Phys → ℝ} (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B)
    (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) :
    Integrable (fun t => w t * E.spectatorForm (greenProjection S (y + t)) v) := by
  refine (((integrable_receiverWeight hw hB hR).mul_const
    (columnKinForm v - E.groundEnergy * ‖v‖ ^ 2)).add
    (E.integrable_receiverAverage_columnCoulombForm hv y hw hB hR)).congr
    (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply, GroundCell.spectatorForm]
  ring

/-- **Receiver average of the spectator form.** For `v` in the form domain at some receiver and a
measurable, bounded weight `w` vanishing outside a ball, the weighted average of the spectator
form over the receivers `greenProjection S (y + t)` is `∫ w` times the receiver-independent part
`columnKinForm v - E₀ ‖v‖²` plus the receiver average of the Coulomb form
(`GroundCell.integral_receiverAverage_columnCoulombForm`). -/
theorem GroundCell.integral_receiverAverage_spectatorForm (E : GroundCell M l hl)
    {z : Cell} {v : ColumnSpace S n} (hv : SpectatorFormDomain E z v) (y : Phys)
    {w : Phys → ℝ} (hw : Measurable w) (hB : ∃ B, ∀ t, |w t| ≤ B)
    (hR : ∃ R, ∀ t, R ≤ ‖t‖ → w t = 0) :
    ∫ t, w t * E.spectatorForm (greenProjection S (y + t)) v =
      (∫ t, w t) * (columnKinForm v - E.groundEnergy * ‖v‖ ^ 2) +
        ((∫ p, (∫ t, w t * tagPotential M l hl E.cell.green (greenProjection S (y + t)) p.2.2) *
            ‖v p‖ ^ 2 ∂columnMeasure S n) +
          (∫ t, w t) * ∫ p, spectatorCoulomb M l hl E.cell.green p.2.2 * ‖v p‖ ^ 2
            ∂columnMeasure S n) := by
  rw [← E.integral_receiverAverage_columnCoulombForm hv y hw hB hR, ← integral_mul_const,
    ← integral_add ((integrable_receiverWeight hw hB hR).mul_const _)
      (E.integrable_receiverAverage_columnCoulombForm hv y hw hB hR)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [GroundCell.spectatorForm]
  ring

end Receivers

end ThermalCrystals.Ground
