import ThermalCrystals.Ground.TheoremJTestedEqFormIntegrable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Measurable receiver tests and integrability under uniform bounds

The integrability theorem `testedPair_chart_integrableOn` takes a family of receiver tests
`t(y) = (u_R(y; ·) + p(0, y)) Θ` that is a.e. strongly measurable in `y`. This file builds such a
family when `u_R` and the selected pair increment are bounded on the receiver ball, which lies in
the injectivity ball.

* `measurable_of_measurable_dist`: measurability through distances in a second countable space.
* `secondCountable_columnSpace`: the column space is second countable.
* `measurable_spectatorMul_family`: a jointly measurable bounded multiplier acting on a fixed
  column is a strongly measurable family of columns.
* `GroundCell.exists_measurable_receiverMultiplier`: the receiver multiplier is jointly measurable
  on the injectivity ball.
* `GroundCell.exists_measurable_receiverTests`: the receiver tests as a strongly measurable family.
* `GroundCell.testedPair_chart_integrableOn_of_uniform`: integrability of the tested form term on
  the chart ball (4c) from the uniform bounds alone.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

/-- In a second countable pseudometric space with its Borel σ-algebra, a map is measurable when
its distance to every point is measurable. -/
theorem measurable_of_measurable_dist {α E : Type*} [MeasurableSpace α] [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {f : α → E}
    (h : ∀ v : E, Measurable fun x => dist (f x) v) : Measurable f := by
  refine measurable_of_isOpen fun U hU => ?_
  let ι := {p : E × ℝ // 0 < p.2 ∧ ball p.1 p.2 ⊆ U}
  let s : ι → Set E := fun i => ball i.1.1 i.1.2
  have hU' : U = ⋃ i, s i := by
    ext x
    constructor
    · intro hx
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU x hx
      exact mem_iUnion.2 ⟨⟨(x, ε), hε, hb⟩, mem_ball_self hε⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact i.2.2 hi
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable s (fun _ => isOpen_ball)
  rw [hU', ← hTU, preimage_iUnion₂]
  exact MeasurableSet.biUnion hT fun i _ => measurableSet_lt (h i.1.1) measurable_const

/-- The column space is second countable. -/
theorem secondCountable_columnSpace (S : Lattice) (n : ℕ) :
    SecondCountableTopology (ColumnSpace' S n) := by
  have : IsSeparable (columnMeasure' S n) :=
    MeasureTheory.instIsSeparableOfCountablyGeneratedOfSFinite (columnMeasure' S n)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact Lp.SecondCountableTopology

/-- **Measurable multiplier families.** A jointly measurable bounded real multiplier `a(y, p)`
acting on a fixed column gives a strongly measurable family of columns. -/
theorem measurable_spectatorMul_family {Y : Type*} [MeasurableSpace Y] {S : Lattice} {n : ℕ}
    (a : Y × ColumnIndex' n → ℝ) (ha : Measurable a) {B : ℝ} (hB : ∀ y p, |a (y, p)| ≤ B)
    (Θ : ColumnSpace' S n) :
    StronglyMeasurable fun y => spectatorMul' S n (fun p => a (y, p)) Θ := by
  let _ : MeasurableSpace (ColumnSpace' S n) := borel _
  have _ : BorelSpace (ColumnSpace' S n) := ⟨rfl⟩
  have _ := secondCountable_columnSpace S n
  refine Measurable.stronglyMeasurable ?_
  have hay (y : Y) : Measurable fun p => a (y, p) := ha.comp measurable_prodMk_left
  refine measurable_of_measurable_dist fun v => ?_
  have hΘ := (Lp.stronglyMeasurable Θ).measurable
  have hv := (Lp.stronglyMeasurable v).measurable
  have e (y : Y) : dist (spectatorMul' S n (fun p => a (y, p)) Θ) v =
      ((∫⁻ p, ‖(a (y, p) : ℂ) * Θ p - v p‖ₑ ^ (2 : ℝ) ∂columnMeasure' S n) ^ (1 / (2 : ℝ))).toReal := by
    have hae : ⇑(spectatorMul' S n (fun p => a (y, p)) Θ - v) =ᵐ[columnMeasure' S n]
        fun p => (a (y, p) : ℂ) * Θ p - v p := by
      filter_upwards [Lp.coeFn_sub (spectatorMul' S n (fun p => a (y, p)) Θ) v,
        spectatorMul'_coe (hay y) (hB y) Θ] with p h1 h2
      rw [h1, Pi.sub_apply, h2]
    have hm : Measurable fun p => (a (y, p) : ℂ) * Θ p - v p :=
      ((Complex.measurable_ofReal.comp (hay y)).mul hΘ).sub hv
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm.aestronglyMeasurable]
    norm_num
  simp only [e]
  refine ENNReal.measurable_toReal.comp (Measurable.pow_const ?_ _)
  refine Measurable.lintegral_prod_right' (f := fun q : Y × ColumnIndex' n =>
    ‖(a q : ℂ) * Θ q.2 - v q.2‖ₑ ^ (2 : ℝ)) ?_
  exact ((((Complex.measurable_ofReal.comp ha).mul (hΘ.comp measurable_snd)).sub
    (hv.comp measurable_snd)).eNorm).pow_const _

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **A jointly measurable receiver multiplier.** On the injectivity ball of receiver displacements
the receiver multiplier `u_R(y; q) + p(0, y)` agrees with a jointly measurable function of
`(y, p)`; the regular part of the own interaction is replaced by zero outside that ball. -/
theorem exists_measurable_receiverMultiplier {n : ℕ}
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (X Y : Cell) :
    ∃ a : Phys × ColumnIndex' n → ℝ, Measurable a ∧
      ∀ y ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)), ∀ p,
        a (y, p) = twoHoleOneTagIncrement M l hl g Y y p.2.2.2 +
          twoHoleSelectedPairIncrement g X Y 0 y := by
  classical
  let own : Phys → ℝ := (ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl))).piecewise
    (twoHoleOwnRegular g) 0
  have hown : Measurable own :=
    (twoHoleOwnRegular_smooth g).continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have Gm : Measurable g.value := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hp : Measurable (greenProjection (Λ.supercell l hl)) :=
    (greenProjection_openQuotient _).continuous.measurable
  refine ⟨fun w => twoHoleTaggedPotential M l hl g.value w.2.2.2.2 (Y + greenProjection (Λ.supercell l hl) w.1) -
      twoHoleTaggedPotential M l hl g.value w.2.2.2.2 Y +
      twoHoleSiteCharge M l hl Y * ((g.value (greenProjection (Λ.supercell l hl) w.1) - own w.1) -
        twoHolePoleCorrection g 0) + twoHoleSelectedPairIncrement g X Y 0 w.1, ?_, ?_⟩
  · unfold twoHoleTaggedPotential twoHoleSelectedPairIncrement
    let _ := M.fintypeSite
    fun_prop
  · intro y hy p
    simp only [twoHoleOneTagIncrement, twoHolePoleCorrection, own, Set.piecewise_eq_of_mem _ _ _ hy]
    rfl

/-- **Measurable receiver tests.** For receiver displacements in a ball inside the injectivity ball
there is a strongly measurable family `t(y)` of columns with `‖t(y)‖ ≤ max B 0 ‖Θ‖`, equal to
`(u_R(y; ·) + p(0, y)) Θ` at every `y` of the ball at which the receiver multiplier is bounded by
`B` on the support of `Θ`. -/
theorem exists_measurable_receiverTests {n : ℕ}
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (X Y : Cell)
    (Θ : ColumnSpace' (Λ.supercell l hl) n) {ρ : ℝ}
    (hρ : ρ ≤ greenInjectivityRadius (Λ.supercell l hl)) (B : ℝ) :
    ∃ t : Phys → ColumnSpace' (Λ.supercell l hl) n, StronglyMeasurable t ∧
      (∀ y, ‖t y‖ ≤ max B 0 * ‖Θ‖) ∧
      ∀ y ∈ ball (0 : Phys) ρ,
        (∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, Θ p ≠ 0 →
          |twoHoleOneTagIncrement M l hl g Y y p.2.2.2 + twoHoleSelectedPairIncrement g X Y 0 y| ≤ B) →
        t y =ᵐ[columnMeasure' (Λ.supercell l hl) n] fun p =>
          ((twoHoleOneTagIncrement M l hl g Y y p.2.2.2 + twoHoleSelectedPairIncrement g X Y 0 y : ℝ)
            : ℂ) * Θ p := by
  obtain ⟨a, ha, hay⟩ := E.exists_measurable_receiverMultiplier (n := n) g X Y
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  let m : Phys × ColumnIndex' n → ℝ := fun w => clampAbs B' (a w)
  have hm : Measurable m := measurable_const.max (measurable_const.min ha)
  have hmB : ∀ y p, |m (y, p)| ≤ B' := fun y p => abs_clampAbs_le hB' _
  have hmy (y : Phys) : Measurable fun p => m (y, p) := hm.comp measurable_prodMk_left
  refine ⟨fun y => spectatorMul' (Λ.supercell l hl) n (fun p => m (y, p)) Θ,
    measurable_spectatorMul_family m hm hmB Θ, fun y => ?_, fun y hy hb => ?_⟩
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [spectatorMul'_coe (hmy y) (hmB y) Θ] with p hp
    rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hmB y p) (norm_nonneg _)
  · have hyi : y ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)) :=
      ball_subset_ball hρ hy
    filter_upwards [spectatorMul'_coe (hmy y) (hmB y) Θ, hb] with p hp hbp
    rw [hp]
    by_cases h0 : Θ p = 0
    · rw [h0, mul_zero, mul_zero]
    · have e : m (y, p) = twoHoleOneTagIncrement M l hl g Y y p.2.2.2 +
          twoHoleSelectedPairIncrement g X Y 0 y := by
        change clampAbs B' (a (y, p)) = _
        rw [hay y hyi p]
        exact clampAbs_of_abs_le ((hbp h0).trans (le_max_left _ _))
      rw [e]

/-- **Integrability of the tested form term (4c) from uniform bounds.** Let the chart ball of
radius `ρ` lie in the injectivity ball, let `W` be a carrier section of the masked chart column on
it, and let `u_R(y; ·)` be bounded by `Bd` on the support of `Θ = ev θ` and the selected pair
increment by `Bs`, for every `y` with `‖y‖ < ρ`. Then the tested form term is integrable on the
chart ball, and almost everywhere there it is `⟨θ, W⟩ − C ⟨Θ, ev W⟩ + ⟨t(y), ev W⟩` for a strongly
measurable family of receiver tests `t`. -/
theorem testedPair_chart_integrableOn_of_uniform (hN : 2 ≤ M.q * l ^ 3)
    {hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
    {g g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} (c R : Phys) {δJ C : ℝ}
    (hcR : cellPoint (Λ.supercell l hl) R - cellPoint (Λ.supercell l hl) c ≠ 0) (hδ : 0 < δJ)
    (Q : E.NormingExteriorForm hN' g' (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δJ C) (θ : Q.Carrier) {ρ : ℝ}
    (hρ : ρ ≤ greenInjectivityRadius (Λ.supercell l hl))
    (W : Lp Q.Carrier 2 (volume : Measure (Phys × Phys)))
    (hW : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys × Phys) ρ)),
      Q.evaluation (W z) =
        twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) δJ (E.twoHoleChartColumn hN c R z))
    {Bd Bs : ℝ}
    (hB : ∀ y ∈ ball (0 : Phys) ρ,
      ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2), Q.evaluation θ p ≠ 0 →
        |twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) y p.2.2.2| ≤ Bd)
    (hs : ∀ y ∈ ball (0 : Phys) ρ, |twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) 0 y| ≤ Bs) :
    IntegrableOn (fun z : Phys × Phys =>
      E.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
          (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 z.2 (Q.evaluation θ)
          (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) δJ (E.twoHoleChartColumn hN c R z)))
      (ball (0 : Phys × Phys) ρ) ∧
    ∃ t : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2), StronglyMeasurable t ∧
      (∀ y ∈ ball (0 : Phys) ρ,
        t y =ᵐ[columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2)] fun p =>
          ((twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) y p.2.2.2 +
            twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
              (cellPoint (Λ.supercell l hl) R) 0 y : ℝ) : ℂ) * Q.evaluation θ p) ∧
      ∀ᵐ z ∂(volume.restrict (ball (0 : Phys × Phys) ρ)),
        E.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R)
            (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
            (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 z.2 (Q.evaluation θ)
            (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2)
              (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) δJ
              (E.twoHoleChartColumn hN c R z)) =
          inner ℂ θ (W z) - C * inner ℂ (Q.evaluation θ) (Q.evaluation (W z)) +
            inner ℂ (t z.2) (Q.evaluation (W z)) := by
  obtain ⟨t, htm, htb, ht⟩ := E.exists_measurable_receiverTests g (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) R) (Q.evaluation θ) hρ (max Bd 0 + Bs)
  have ht' : ∀ y ∈ ball (0 : Phys) ρ,
      t y =ᵐ[columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2)] fun p =>
        ((twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) y p.2.2.2 +
          twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) 0 y : ℝ) : ℂ) * Q.evaluation θ p := fun y hy =>
    ht y hy (by
      filter_upwards [hB y hy] with p hp hne
      exact (abs_add_le _ _).trans (add_le_add ((hp hne).trans (le_max_left _ _)) (hs y hy)))
  have hmain := E.testedPair_chart_integrableOn hN c R hcR hδ Q θ W hW t
    htm.aestronglyMeasurable (fun y _ => htb y) (fun y hy => ⟨Bd, hB y hy⟩) ht'
  exact ⟨hmain.2, t, htm, ht', hmain.1⟩

end GroundCell
end ThermalCrystals.Ground
