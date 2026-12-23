module

public import ThermalCrystals.Ground.RetainedChart

/-! # The limits of the lower modes near the origin

The limits of the pairings of the modes of degree at most `q` vanish at `X = 0`. They are
`o(‖z‖ ^ (3 / 2))`, and their odd parts in `y` are `o(‖z‖²)`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- The limits of the pairings of the lower modes vanish at `X = 0`, for every test. -/
theorem value_axis (d : ℕ) (hd : d ≤ U.q) (a : Fin (2*d+1)) (τ : TestIndex)
    (y : Phys) (hy : y ∈ ball (0 : Phys) P.r) : P.value d a τ (0,y) = 0 := by
  obtain ⟨B,bound⟩ := P.test_bound τ
  have h := (tendstoLocallyUniformlyOn_univ.mpr (P.value_tendsto d (by omega) a τ)).tendsto_at
    (mem_univ (0,y))
  have zero : Tendsto (fun n => ‖P.toModeChart.modeValue n d a (0,y)‖) atTop (𝓝 0) :=
    (P.trace_tendsto d hd a).tendsto_at hy
  apply tendsto_nhds_unique h
  refine squeeze_zero_norm (fun n => ?_) (show Tendsto
    (fun n => B * ‖P.toModeChart.modeValue n d a (0,y)‖) atTop (𝓝 0) from
      by simpa only [mul_zero] using zero.const_mul B)
  have ev : ‖(P.space n).evaluation (P.test n τ)‖ ≤ B := calc
    _ ≤ ‖(P.space n).evaluation‖ * ‖P.test n τ‖ :=
      (P.space n).evaluation.le_opNorm _
    _ ≤ 1 * ‖P.test n τ‖ := mul_le_mul_of_nonneg_right (P.space n).contractive (norm_nonneg _)
    _ ≤ B := by rw [one_mul]; exact bound n
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ev (norm_nonneg _))

/-- The value of a mode in the form space, evaluated as a column, is its value in the column space,
also at `X = 0` and at `y = 0`. -/
theorem form_evaluation (n d : ℕ) (hd : d ≤ U.q+2) (a : Fin (2*d+1))
    (z : MixedSobolev.PartialWaveSpace d × Phys) :
    (P.space n).evaluation (P.toModeChart.formValue n d a z) =
      P.toModeChart.modeValue n d a z := by
  have J := P.jets n d hd a
  obtain ⟨_,_,form⟩ := mixed_pointValue (2*d+3) 3 (d+3) 2 (by omega) (by decide)
  obtain ⟨_,_,mode⟩ := mixed_pointValue (2*d+3) 3 (d+4) 2 (by omega) (by decide)
  obtain ⟨cf,af,_⟩ := form _ _ J.form_jet
  obtain ⟨cm,am,_⟩ := mode _ _ J.mode_jet
  have hc : Continuous (fun w => (P.space n).evaluation (P.toModeChart.formValue n d a w)) :=
    (P.space n).evaluation.continuous.comp cf
  have hm : Continuous (P.toModeChart.modeValue n d a) := cm
  refine congrFun ((Continuous.ae_eq_iff_eq volume hc hm).mp ?_) z
  filter_upwards [af,am,J.evaluation [] [] (by simp) (by simp)] with w hf hw he
  exact ((congrArg (P.space n).evaluation hf).trans he).trans hw.symm

/-- The pairing with `Ξ` in the form space is the pairing with `A Ξ` in the column space. -/
theorem energy_image (d : ℕ) (hd : d ≤ U.q) (a : Fin (2*d+1)) :
    P.energy d a ([],false) = P.value d a ([],true) := by
  funext z
  have le : d ≤ U.q+2 := by omega
  apply tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.mpr
    (P.energy_tendsto d le a ([],false))).tendsto_at (mem_univ z))
  apply ((tendstoLocallyUniformlyOn_univ.mpr
    (P.value_tendsto d le a ([],true))).tendsto_at (mem_univ z)).congr
  intro n
  exact (congrArg (fun w => inner ℂ ((P.space n).evaluation (P.test n ([],true))) w)
    (P.form_evaluation n d le a z).symm).trans
      (P.test_image n (P.toModeChart.formValue n d a z)).symm

/-- Both limits are `o(‖X‖ ^ (3 / 2))`, also in the Hölder norm of exponent `1 / 2` in `y`. -/
private theorem lower_rate (d : ℕ) (hd : d ≤ U.q) (a : Fin (2*d+1)) (τ : TestIndex)
    {f : MixedSobolev.PartialWaveSpace d × Phys → ℂ} (hf : f = P.value d a τ ∨ f = P.energy d a τ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X in 𝓝 (0 : MixedSobolev.PartialWaveSpace d), ∀ y ∈ ball (0 : Phys) P.r,
      ‖f (X,y)‖ ≤ ε * ‖X‖ ^ (3/2 : ℝ) ∧
      ‖f (X,y) - f (X,0)‖ ≤ ε * ‖X‖ ^ (3/2 : ℝ) * ‖y‖ ^ (1/2 : ℝ) := by
  have h0 : (0 : Phys) ∈ ball 0 P.r := mem_ball_self P.r_pos
  rcases hf with rfl | rfl
  · obtain ⟨B,rate⟩ := P.value_rate d (by omega) a τ
    have small : Tendsto (fun X : MixedSobolev.PartialWaveSpace d => B * ‖X‖ ^ (1/2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun X : MixedSobolev.PartialWaveSpace d => B * ‖X‖ ^ (1/2 : ℝ)) :=
        continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2)).comp
          continuous_norm)
      simpa only [norm_zero,Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0),mul_zero] using hc.tendsto 0
    filter_upwards [small.eventually_lt_const hε] with X hX y hy
    have cap : B * ‖X‖ ^ 2 ≤ ε * ‖X‖ ^ (3/2 : ℝ) := calc
      _ = B * ‖X‖ ^ (1/2 : ℝ) * ‖X‖ ^ (3/2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num),
          show (1/2 : ℝ) + 3/2 = 2 by norm_num, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right hX.le (by positivity)
    have h := rate X y 0
    simp only [P.value_axis d hd a τ y hy,P.value_axis d hd a τ 0 h0,sub_zero] at h
    exact ⟨h.1.trans cap,h.2.trans (mul_le_mul_of_nonneg_right cap (by positivity))⟩
  · filter_upwards [P.energy_rate d (by omega) a τ ε hε] with X hX y hy
    simpa only [P.energy_axis d hd a τ y hy,P.energy_axis d hd a τ 0 h0,sub_zero] using hX y 0

/-- The limits of the lower modes are `o(‖z‖ ^ (3 / 2))`, and their odd parts in `y` are
`o(‖z‖²)`. -/
theorem lower_source_rates (d : ℕ) (hd : d ≤ U.q) (a : Fin (2*d+1)) (τ : TestIndex)
    {f : MixedSobolev.PartialWaveSpace d × Phys → ℂ} (hf : f = P.value d a τ ∨ f = P.energy d a τ) :
    (f =o[𝓝 0] fun z => ‖z‖ ^ (3/2 : ℝ)) ∧
    ((fun z : MixedSobolev.PartialWaveSpace d × Phys => f z - f (z.1,-z.2)) =o[𝓝 0]
      fun z => ‖z‖ ^ (2 : ℝ)) := by
  have rate (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ z in 𝓝 (0 : MixedSobolev.PartialWaveSpace d × Phys), ∀ y : Phys, ‖y‖ ≤ ‖z‖ →
        ‖f (z.1,y)‖ ≤ ε * ‖z‖ ^ (3/2 : ℝ) ∧
        ‖f (z.1,y) - f (z.1,0)‖ ≤ ε * ‖z‖ ^ (2 : ℝ) := by
    have fst : Tendsto Prod.fst (𝓝 (0 : MixedSobolev.PartialWaveSpace d × Phys)) (𝓝 0) :=
      continuous_fst.tendsto' _ _ rfl
    filter_upwards [fst.eventually (P.lower_rate d hd a τ hf ε hε),ball_mem_nhds (0 : MixedSobolev.PartialWaveSpace d × Phys) P.r_pos]
      with z hz hr y hy
    have h := hz y (mem_ball_zero_iff.mpr (hy.trans_lt (mem_ball_zero_iff.mp hr)))
    have cap := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le z)
      (by norm_num : (0:ℝ) ≤ 3/2)) hε.le
    refine ⟨h.1.trans cap,h.2.trans ?_⟩
    have factor : ‖z‖ ^ (3/2 : ℝ) * ‖z‖ ^ (1/2 : ℝ) = ‖z‖ ^ (2 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
      norm_num
    rw [← factor,← mul_assoc]
    exact mul_le_mul cap (Real.rpow_le_rpow (norm_nonneg _) hy (by norm_num))
      (by positivity) (by positivity)
  constructor
  · apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [rate ε hε] with z hz
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (3/2 : ℝ))]
    exact (hz z.2 (norm_snd_le z)).1
  · apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [rate (ε/2) (half_pos hε)] with z hz
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ (2 : ℝ))]
    have tri := dist_triangle (f z) (f (z.1,0)) (f (z.1,-z.2))
    rw [dist_comm (f (z.1,0)) (f (z.1,-z.2))] at tri
    simp only [dist_eq_norm] at tri
    refine tri.trans ?_
    have hneg : ‖-z.2‖ ≤ ‖z‖ := by rw [norm_neg]; exact norm_snd_le z
    exact (add_le_add (hz z.2 (norm_snd_le z)).2 (hz (-z.2) hneg).2).trans_eq (by ring)

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
