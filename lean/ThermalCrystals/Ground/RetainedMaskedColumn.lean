module

public import ThermalCrystals.Ground.ColumnTest
public import ThermalCrystals.Ground.FirstTagSourceLimit
public import ThermalCrystals.Ground.FirstTagSourceColumn
public import ThermalCrystals.Ground.LocalSobolevBound
public import ThermalCrystals.Ground.TwoTagTailSlice

/-! # The masked column on the spheres of the first tag

Near the origin the masked column is the sum of its parts of degree at most `q + 2` in the first
tag, which are the modes of the chart (`masked_coefficient`), and of a part that is at most
`C ‖x‖ ^ (q + 3)` (`masked_tail`). Both statements hold on almost every sphere of the first tag.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground
open Interacting Transport ColumnRegularity LiftRegularity

section Transfer

variable {K : Type*} [NormedAddCommGroup K]

theorem stronglyMeasurable_angCoeff_prod [InnerProductSpace ℂ K] (k : SphIdx) {f : Phys × Phys → K}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun p : ℝ × Phys => angCoeff k (fun x => f (x, p.2)) p.1 := by
  have point : Measurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      ((q.1.1 • (q.2 : Phys), q.1.2) : Phys × Phys) :=
    (measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk
      measurable_fst.snd
  have harm : StronglyMeasurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 => Yk k q.2 :=
    ((continuous_Yk k).comp (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable
  exact (harm.smul (hf.comp_measurable point)).integral_prod_right'

private theorem stronglyMeasurable_tail [InnerProductSpace ℂ K] {f : Phys × Phys → K}
    (hf : StronglyMeasurable f) (k : ℕ) : StronglyMeasurable fun z : Phys × Phys =>
      f z - ∑ e ∈ Finset.range k, partialWave e (fun x => f (x, z.2)) z.1 := by
  refine hf.sub (Finset.stronglyMeasurable_fun_sum _ fun e _ => ?_)
  unfold partialWave
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  have direction : StronglyMeasurable fun z : Phys × Phys => Yk ⟨e, i⟩ (‖z.1‖⁻¹ • z.1) :=
    (((continuous_Yk ⟨e, i⟩).measurable.comp measurable_unitDir).comp
      measurable_fst).stronglyMeasurable
  have coefficient : StronglyMeasurable fun z : Phys × Phys =>
      angCoeff ⟨e, i⟩ (fun x => f (x, z.2)) ‖z.1‖ :=
    (stronglyMeasurable_angCoeff_prod ⟨e, i⟩ hf).comp_measurable
      (g := fun z : Phys × Phys => (‖z.1‖, z.2)) (measurable_fst.norm.prodMk measurable_snd)
  exact direction.smul coefficient

/-- An equation between functions of the radius and the second tag passes from the chart of one
degree to the chart of any other degree. -/
theorem ae_chart_transfer {f g : ℝ × Phys → K} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) {e : ℕ} (d : ℕ) {T : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace e × Phys)), z.1 ∈ ball 0 T → z.2 ∈ ball 0 T →
      f (‖z.1‖, z.2) = g (‖z.1‖, z.2)) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), ‖z.1‖ < T → ‖z.2‖ < T →
      f (‖z.1‖, z.2) = g (‖z.1‖, z.2) := by
  let A : Set (ℝ × Phys) := {p | T ≤ p.1} ∪ ({p | T ≤ ‖p.2‖} ∪ {p | f p = g p})
  have hA : MeasurableSet A := (measurableSet_le measurable_const measurable_fst).union
    ((measurableSet_le measurable_const measurable_snd.norm).union
      (hf.measurableSet_eq_fun hg))
  have key := ae_radial_transfer (volume : Measure (MixedSobolev.PartialWaveSpace e))
    (volume : Measure (MixedSobolev.PartialWaveSpace d)) hA (by
      rw [← Measure.volume_eq_prod]
      filter_upwards [h] with z hz
      by_cases h1 : T ≤ ‖z.1‖
      · exact Or.inl h1
      by_cases h2 : T ≤ ‖z.2‖
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hz (mem_ball_zero_iff.mpr (not_le.mp h1))
        (mem_ball_zero_iff.mpr (not_le.mp h2)))))
  rw [← Measure.volume_eq_prod] at key
  filter_upwards [key] with z hz h1 h2
  rcases hz with h | h | h
  · exact absurd h (not_le.mpr h1)
  · exact absurd h (not_le.mpr h2)
  · exact h

/-- A bound that holds for almost every position of the two tags holds on almost every sphere of
the first tag. -/
theorem ae_sphere_bound {t : Phys × Phys → K} (ht : StronglyMeasurable t) {b : ℝ → ℝ}
    (hb : Measurable b) (d : ℕ) {r s : ℝ}
    (h : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball (0 : Phys) r →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball (0 : Phys) s → ‖t (x, y)‖ ≤ b ‖x‖) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), 0 < ‖z.1‖ → ‖z.1‖ < r → ‖z.2‖ < s →
      ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, ‖t (‖z.1‖ • (ω : Phys), z.2)‖ ≤ b ‖z.1‖ := by
  let Q : Set (Phys × Phys) := {p | r ≤ ‖p.1‖} ∪ ({p | s ≤ ‖p.2‖} ∪ {p | ‖t p‖ ≤ b ‖p.1‖})
  have hQ : MeasurableSet Q := (measurableSet_le measurable_const measurable_fst.norm).union
    ((measurableSet_le measurable_const measurable_snd.norm).union
      (measurableSet_le ht.norm.measurable (hb.comp measurable_fst.norm)))
  have full : ∀ᵐ p ∂(volume : Measure (Phys × Phys)), p ∈ Q := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_mem_iff_ae_ae_mem hQ]
    filter_upwards [h] with x hx
    by_cases h1 : r ≤ ‖x‖
    · exact ae_of_all _ fun y => Or.inl h1
    filter_upwards [hx (mem_ball_zero_iff.mpr (not_le.mp h1))] with y hy
    by_cases h2 : s ≤ ‖y‖
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hy (mem_ball_zero_iff.mpr (not_le.mp h2))))
  have pull := ae_lift d (ae_spheres (P := fun z => jointTagCoords z ∈ Q)
    (jointTagCoords_preserving.quasiMeasurePreserving.ae full))
  filter_upwards [pull] with z hz h0 h1 h2
  filter_upwards [hz] with ω hω
  rw [ContinuousLinearEquiv.apply_symm_apply] at hω
  have norm : ‖‖z.1‖ • (ω : Phys)‖ = ‖z.1‖ := by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, norm_norm]
  rcases hω with h | h | h
  · exact absurd (h.trans_eq norm) (not_le.mpr h1)
  · exact absurd h (not_le.mpr h2)
  · exact h.trans_eq (congrArg b norm)

end Transfer

namespace RetainedSequence.RetainedChart
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- All modes of degree at most `q + 2` have one bound. -/
theorem modeValue_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ n, ∀ e ≤ U.q + 2, ∀ (i : Fin (2 * e + 1)) z,
    ‖P.toModeChart.modeValue n e i z‖ ≤ A := by
  have one (e : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ (e ≤ U.q + 2 → ∀ n (i : Fin (2 * e + 1)) z,
      ‖P.toModeChart.modeValue n e i z‖ ≤ A) := by
    obtain ⟨A, hA, embed⟩ := mixed_pointValue (2 * e + 3) 3 (e + 4) 2 (by omega) (by decide)
    refine ⟨Real.sqrt (A * P.C ^ 2), Real.sqrt_nonneg _, fun he n i z => ?_⟩
    have J := P.jets n e he i
    exact Real.le_sqrt_of_sq_le (((embed _ _ J.mode_jet).2.2 z.1 z.2).trans
      (mul_le_mul_of_nonneg_left J.mode_bound hA))
  choose A hA bound using one
  refine ⟨∑ e ∈ Finset.range (U.q + 3), A e, Finset.sum_nonneg fun e _ => hA e, ?_⟩
  intro n e he i z
  exact (bound e he n i z).trans (Finset.single_le_sum (fun e _ => hA e)
    (Finset.mem_range.mpr (by omega)))

theorem modeValue_continuous (n : ℕ) {e : ℕ} (he : e ≤ U.q + 2) (i : Fin (2 * e + 1)) :
    Continuous (P.toModeChart.modeValue n e i) := by
  obtain ⟨_, _, embed⟩ := mixed_pointValue (2 * e + 3) 3 (e + 4) 2 (by omega) (by decide)
  exact (embed _ _ (P.jets n e he i).mode_jet).1

theorem modeValue_radial (n : ℕ) {e : ℕ} (he : e ≤ U.q + 2) (i : Fin (2 * e + 1))
    {X X' : MixedSobolev.PartialWaveSpace e} (h : ‖X‖ = ‖X'‖) (y : Phys) :
    P.toModeChart.modeValue n e i (X, y) = P.toModeChart.modeValue n e i (X', y) := by
  have J := P.jets n e he i
  obtain ⟨p, hp⟩ := J.mode_radial
  obtain ⟨_, _, embed⟩ := mixed_pointValue (2 * e + 3) 3 (e + 4) 2 (by omega) (by decide)
  refine eq_of_norm_eq_of_ae_radial (m := 2 * e + 3) (a := ‖X‖ + 1) (b := ‖y‖ + 1)
    (z := (X, y)) (z' := (X', y)) (P.modeValue_continuous n he i).continuousOn p ?_
    ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩ h rfl
  filter_upwards [(embed _ _ J.mode_jet).2.1, hp] with z hz hr _
  exact hz.trans hr

/-- The two-tag column of the cell `n` behind the mask. -/
def maskedColumn (n : ℕ) (z : Phys × Phys) : U.Column (P.index n) :=
  symbolMult _ (P.mask n)
    ((U.seq.ensemble (P.index n)).twoHoleChartColumn (U.two (P.index n)) c U.nucleus z)

private theorem chartColumn_measurable (n : ℕ) : StronglyMeasurable
    ((U.seq.ensemble (P.index n)).twoHoleChartColumn (U.two (P.index n)) c U.nucleus) :=
  (U.seq.ensemble (P.index n)).twoHoleChartColumn_stronglyMeasurable (U.two (P.index n)) c U.nucleus

/-- The masked angular coefficients of degree at most `q + 2` are the modes without their gauge. -/
theorem masked_coefficient (n : ℕ) {e : ℕ} (he : e ≤ U.q + 2) (i : Fin (2 * e + 1)) (d : ℕ) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), ‖z.1‖ < P.r → ‖z.2‖ < P.r →
      symbolMult _ (P.mask n) ((U.seq.ensemble (P.index n)).twoHoleHarmonicCoeff
          (U.two (P.index n)) c U.nucleus e i ‖z.1‖ z.2) =
        P.gauge e ‖z.1‖ z.2 •
          P.toModeChart.modeValue n e i (EuclideanSpace.single 0 ‖z.1‖, z.2) := by
  let T := symbolMult (U.cell (P.index n)) (P.mask n)
  let A := fun p : ℝ × Phys => (U.seq.ensemble (P.index n)).twoHoleHarmonicCoeff
    (U.two (P.index n)) c U.nucleus e i p.1 p.2
  have mA : StronglyMeasurable A :=
    (measurable_fst.inv.pow_const e).stronglyMeasurable.smul
      (stronglyMeasurable_angCoeff_prod ⟨e, i⟩ (P.chartColumn_measurable n))
  have axis : Continuous fun r : ℝ => (EuclideanSpace.single 0 r : MixedSobolev.PartialWaveSpace e) :=
    (PiLp.continuous_toLp 2 fun _ => ℝ).comp
      (continuous_single (A := fun _ => ℝ) (0 : Fin (2 * e + 3)))
  have point : Continuous fun p : ℝ × Phys =>
      ((EuclideanSpace.single 0 p.1 : MixedSobolev.PartialWaveSpace e), p.2) :=
    (axis.comp continuous_fst).prodMk continuous_snd
  have mg : Continuous fun p : ℝ × Phys => P.gauge e p.1 p.2 :=
    Real.continuous_exp.comp (((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd.norm)).neg)
  refine ae_chart_transfer (f := fun p => T (A p))
    (g := fun p => P.gauge e p.1 p.2 •
      P.toModeChart.modeValue n e i (EuclideanSpace.single 0 p.1, p.2))
    (T.continuous.comp_stronglyMeasurable mA)
    ((mg.smul ((P.modeValue_continuous n he i).comp point)).stronglyMeasurable) d (e := e) ?_
  have J := P.jets n e he i
  obtain ⟨_, _, embed⟩ := mixed_pointValue (2 * e + 3) 3 (e + 4) 2 (by omega) (by decide)
  filter_upwards [(embed _ _ J.mode_jet).2.1, J.mode_eq] with z hz he' h1 h2
  have radial := P.modeValue_radial n he i (X := EuclideanSpace.single 0 ‖z.1‖) (X' := z.1)
    (by rw [PiLp.norm_single, norm_norm]) z.2
  have value : P.toModeChart.modeValue n e i z =
      Real.exp (twoHoleKappa (centreCharge M c) e * ‖z.1‖ + centreCharge M U.nucleus * ‖z.2‖) •
        T (A (‖z.1‖, z.2)) := (hz.trans (he' h1 h2)).trans (map_smul T _ _)
  change T (A (‖z.1‖, z.2)) = P.gauge e ‖z.1‖ z.2 • _
  rw [radial, value, smul_smul, gauge, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- The masked part of degree at least `q + 3` in the first tag. -/
theorem masked_tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ n d,
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), 0 < ‖z.1‖ → ‖z.1‖ < P.r →
      ‖z.2‖ < P.r / 2 → ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
        ‖symbolMult _ (P.mask n) ((U.seq.ensemble (P.index n)).twoHoleAngularTail
          (U.two (P.index n)) c U.nucleus (U.q + 3) (‖z.1‖ • (ω : Phys), z.2))‖ ≤
            C * ‖z.1‖ ^ (U.q + 3) := by
  obtain ⟨A, hA, holder⟩ := local_sobolev_bound P.r P.r_pos
  refine ⟨Real.sqrt A * P.C, mul_nonneg (Real.sqrt_nonneg _) P.C_nonneg, fun n d => ?_⟩
  let T := symbolMult (U.cell (P.index n)) (P.mask n)
  let t := (U.seq.ensemble (P.index n)).twoHoleAngularTail (U.two (P.index n)) c U.nucleus (U.q + 3)
  have mt : StronglyMeasurable t := stronglyMeasurable_tail (P.chartColumn_measurable n) (U.q + 3)
  refine ae_sphere_bound (t := fun p => T (t p)) (T.continuous.comp_stronglyMeasurable mt)
    (b := fun r => Real.sqrt A * P.C * r ^ (U.q + 3)) (by fun_prop)
    d ?_
  obtain ⟨J, hJ⟩ := P.high_degree n
  filter_upwards [hJ] with x hx inside
  obtain ⟨jet, value, small⟩ := hx inside
  have bound := holder _ (J x) jet
  rw [ae_restrict_iff' measurableSet_ball] at bound
  filter_upwards [bound, value] with y hy hv near
  have big : y ∈ ball (0 : Phys) P.r := ball_subset_ball (half_le_self P.r_pos.le) near
  have sq := (hy near).trans (mul_le_mul_of_nonneg_left small hA)
  change ‖T (t (x, y))‖ ≤ _
  rw [← hv big]
  refine (Real.le_sqrt_of_sq_le sq).trans (le_of_eq ?_)
  rw [Real.sqrt_mul hA, Real.sqrt_sq (by have := P.C_nonneg; positivity), mul_assoc]

end RetainedSequence.RetainedChart
end ThermalCrystals.Ground
