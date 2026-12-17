import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TwoHolePotentialIncrement

/-!
# Theorem J (R-inst): the frozen pair at receiver displacement

The form term of (I-eq) is the regular pair at tag displacement `(0, y)`. On the frozen form
domain it splits as the pair at `(0, 0)`, the second-tag multiplier `u_R(y; q)` and the selected
pair increment `p(0, y)` (`twoHolePotentialIncrement_split`; the first-tag increment vanishes at
`x = 0`).

* `twoHoleOneTagIncrement_zero`: `u(0; q) = 0`.
* `GroundCell.regularPair_zero_split`:
  `q_{(0,y)}[u, w] = q_{(0,0)}[u, w] + ∫ u_R(y; q) ū w + p(0, y) ⟨u, w⟩` for `u`, `w` in the form
  domain, when `u_R(y; ·)` is bounded on the support of `u`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary PhysicalSpectator
open private columnPair_integrable from ThermalCrystals.Ground.TwoHoleFormPolarization
open private greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

/-- The one-tag increment vanishes at zero displacement. -/
theorem twoHoleOneTagIncrement_zero {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c : Cell) {n : ℕ}
    (q : SectorConfig n) : twoHoleOneTagIncrement M l hl g c 0 q = 0 := by
  simp [twoHoleOneTagIncrement, greenProjection_zero]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- Measurability of the regular potential at any displacement. -/
theorem measurable_regularPotential (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (Z ζ : ℝ)
    (x y : Phys) : Measurable (Γ.twoHoleRegularPotential hN g c R Z ζ x y) := by
  have Gm := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have Cq : Measurable (fun q => twoHoleFrozenCoulomb M l hl hN g.value
      (c + greenProjection (Λ.supercell l hl) x) (R + greenProjection (Λ.supercell l hl) y) q) :=
    (coulomb_measurable_of M l hl Gm).comp
      ((twoTagJoin hN).measurable.comp (measurable_const.prodMk measurable_id))
  exact ((Cq.add_const _).add_const _).sub_const _

/-- **The pair at receiver displacement.** -/
theorem regularPair_zero_split (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (y : Phys)
    {δ : ℝ} (hδ : 0 < δ) {u w : ColumnSpace' (Λ.supercell l hl) n}
    (hu : TwoHoleFormDomain c R δ u) (hw : TwoHoleFormDomain c R δ w) {Bd : ℝ}
    (hB : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, u p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g R y p.2.2.2| ≤ Bd) :
    Γ.twoHoleRegularFormPair hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R)
        0 y u w =
      Γ.twoHoleRegularFormPair hN g c R (twoHoleSiteCharge M l hl c)
          (twoHoleSiteCharge M l hl R) 0 0 u w +
        (∫ p, (twoHoleOneTagIncrement M l hl g R y p.2.2.2 : ℂ) * (conj (u p) * w p)
          ∂columnMeasure' (Λ.supercell l hl) n) +
        (twoHoleSelectedPairIncrement g c R 0 y : ℂ) * inner ℂ u w := by
  let S := Λ.supercell l hl
  let μ := columnMeasure' S n
  let P : Phys → Phys → SectorConfig n → ℝ := fun x y => Γ.twoHoleRegularPotential hN g c R
    (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R) x y
  let uR : ColumnIndex' n → ℝ := fun p => twoHoleOneTagIncrement M l hl g R y p.2.2.2
  let s : ℝ := twoHoleSelectedPairIncrement g c R 0 y
  have hq : Measurable (fun p : ColumnIndex' n => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  -- pointwise split of the potential
  have hsplit : ∀ p : ColumnIndex' n, P 0 y p.2.2.2 = P 0 0 p.2.2.2 + uR p + s := by
    intro p
    have h := Γ.twoHolePotentialIncrement_split hN g c R (0, y) p.2.2.2
    simp only [twoHolePotentialIncrement] at h
    rw [twoHoleOneTagIncrement_zero, zero_add] at h
    change P 0 y p.2.2.2 - P 0 0 p.2.2.2 = uR p + s at h
    linarith
  have hP0 : Measurable fun p : ColumnIndex' n => P 0 0 p.2.2.2 :=
    (Γ.measurable_regularPotential hN g c R _ _ 0 0).comp hq
  have hPy : Measurable fun p : ColumnIndex' n => P 0 y p.2.2.2 :=
    (Γ.measurable_regularPotential hN g c R _ _ 0 y).comp hq
  have huR : Measurable uR := by
    have e : uR = fun p => P 0 y p.2.2.2 - P 0 0 p.2.2.2 - s := by
      funext p; rw [hsplit p]; ring
    rw [e]
    exact (hPy.sub hP0).sub_const _
  -- integrability of the three pieces
  obtain ⟨_, _, _, _, _, _, bounds⟩ := Γ.exterior_reference_column_bounds hN g c R hδ
  have hi0 : Integrable (fun p => (P 0 0 p.2.2.2 : ℂ) * (conj (u p) * w p)) μ :=
    columnPair_integrable (fun p => P 0 0 p.2.2.2) hP0 u w (bounds u hu).1 (bounds w hw).1
  have huw : Integrable (fun p => conj (u p) * w p) μ := by
    have h := L2.integrable_inner (𝕜 := ℂ) u w
    refine h.congr ?_
    filter_upwards with p
    simp only [RCLike.inner_apply]
    ring
  have hiR : Integrable (fun p => (uR p : ℂ) * (conj (u p) * w p)) μ := by
    refine (huw.norm.const_mul Bd).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable huR.aestronglyMeasurable).mul
        huw.aestronglyMeasurable) ?_
    filter_upwards [hB] with p hp
    by_cases h0 : u p = 0
    · simp [h0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hp h0) (norm_nonneg _)
  have hinner : inner ℂ u w = ∫ p, conj (u p) * w p ∂μ := by
    rw [L2.inner_def]
    congr 1
    funext p
    simp only [RCLike.inner_apply]
    ring
  unfold twoHoleRegularFormPair
  change twoHoleKineticPair u w + ∫ p, (P 0 y p.2.2.2 : ℂ) * (conj (u p) * w p) ∂μ =
    twoHoleKineticPair u w + (∫ p, (P 0 0 p.2.2.2 : ℂ) * (conj (u p) * w p) ∂μ) +
      (∫ p, (uR p : ℂ) * (conj (u p) * w p) ∂μ) + (s : ℂ) * inner ℂ u w
  have e : (fun p => (P 0 y p.2.2.2 : ℂ) * (conj (u p) * w p)) =
      fun p => ((P 0 0 p.2.2.2 : ℂ) * (conj (u p) * w p) + (uR p : ℂ) * (conj (u p) * w p)) +
        (s : ℂ) * (conj (u p) * w p) := by
    funext p
    rw [hsplit p]
    push_cast
    ring
  have hA : Integrable (fun p => (P 0 0 p.2.2.2 : ℂ) * (conj (u p) * w p) +
      (uR p : ℂ) * (conj (u p) * w p)) μ := hi0.add hiR
  rw [e, integral_add hA (huw.const_mul (s : ℂ)), integral_add hi0 hiR, integral_const_mul,
    hinner]
  ring

/-- The regular pair is linear in its second argument. -/
theorem regularFormPair_smul_right (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (Z ζ : ℝ)
    (x y : Phys) (u w : ColumnSpace' (Λ.supercell l hl) n) (b : ℂ) :
    Γ.twoHoleRegularFormPair hN g c R Z ζ x y u (b • w) =
      b * Γ.twoHoleRegularFormPair hN g c R Z ζ x y u w := by
  unfold twoHoleRegularFormPair
  rw [twoHoleKineticPair_smul_right, mul_add, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul b w] with p hp
  rw [hp, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The pair at receiver displacement, multiplier as a vector**: for `t = (u_R(y; ·) + p(0, y)) u`,
`q_{(0,y)}[u, w] = q_{(0,0)}[u, w] + ⟨t, w⟩`. -/
theorem regularPair_zero_split_vec (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green) (c R : Cell) (y : Phys)
    {δ : ℝ} (hδ : 0 < δ) {u w : ColumnSpace' (Λ.supercell l hl) n}
    (hu : TwoHoleFormDomain c R δ u) (hw : TwoHoleFormDomain c R δ w) {Bd : ℝ}
    (hB : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, u p ≠ 0 →
      |twoHoleOneTagIncrement M l hl g R y p.2.2.2| ≤ Bd)
    (t : ColumnSpace' (Λ.supercell l hl) n)
    (ht : t =ᵐ[columnMeasure' (Λ.supercell l hl) n] fun p =>
      ((twoHoleOneTagIncrement M l hl g R y p.2.2.2 + twoHoleSelectedPairIncrement g c R 0 y : ℝ)
        : ℂ) * u p) :
    Γ.twoHoleRegularFormPair hN g c R (twoHoleSiteCharge M l hl c) (twoHoleSiteCharge M l hl R)
        0 y u w =
      Γ.twoHoleRegularFormPair hN g c R (twoHoleSiteCharge M l hl c)
          (twoHoleSiteCharge M l hl R) 0 0 u w + inner ℂ t w := by
  rw [Γ.regularPair_zero_split hN g c R y hδ hu hw hB]
  set s : ℝ := twoHoleSelectedPairIncrement g c R 0 y
  have h1 : (∫ p, (twoHoleOneTagIncrement M l hl g R y p.2.2.2 : ℂ) * (conj (u p) * w p)
      ∂columnMeasure' (Λ.supercell l hl) n) = inner ℂ (t - (s : ℂ) • u) w := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub t ((s : ℂ) • u), Lp.coeFn_smul (s : ℂ) u, ht] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
    simp only [RCLike.inner_apply, map_sub, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [h1, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  ring

end GroundCell

end ThermalCrystals.Ground
