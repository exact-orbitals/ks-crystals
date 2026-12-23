module

public import ThermalCrystals.Ground.EvenFourierEstimate

/-!
# The bound is `o(‖X‖^(3/2))` for a fixed function

The part of `g` in a ball contributes `O(‖X‖²)` to `remainder g X`, and the `L²` norm of the part
outside the ball is small if the ball is large.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Asymptotics
open scoped Topology
namespace ThermalCrystals.Ground.EvenFourier

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The complement of the ball of radius `m`. -/
private def exterior (n m : ℕ) := (closedBall (0:Space n) (m:ℝ))ᶜ

omit [NormedSpace ℝ H] in
private theorem tail_tendsto {g : Space n → H} (hg : MemLp g 2 volume) :
    Tendsto (fun m => l2Size ((exterior n m).indicator g)) atTop (𝓝 0) := by
  have hm (m : ℕ) : MeasurableSet (exterior n m) := measurableSet_closedBall.compl
  have anti : Antitone (exterior n) := fun _ _ h => compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast h))
  have empty : (⋂ m,exterior n m)=∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro ξ all
    obtain ⟨m,hm⟩ := exists_nat_ge ‖ξ‖
    exact mem_iInter.mp all m (mem_closedBall_zero_iff.mpr hm)
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have drop := anti.tendsto_setIntegral hm (hi.integrableOn (s := exterior n 0))
  rw [empty,setIntegral_empty] at drop
  have eq (m : ℕ) : l2Size ((exterior n m).indicator g) = Real.sqrt (∫ ξ in exterior n m, ‖g ξ‖^2) := by
    unfold l2Size
    rw [←integral_indicator (hm m)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases h : ξ ∈ exterior n m <;> simp [h]
  simpa only [eq,Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.tendsto (0:ℝ)).comp drop

private theorem bounded_frequency (g : Space n → H) (hg : MemLp g 2 volume) (m : ℕ) :
    ∃ A≥(0:ℝ), ∀ X, ‖remainder ((closedBall (0:Space n) (m:ℝ)).indicator g) X‖ ≤ A*‖X‖^2 := by
  let s := closedBall (0:Space n) (m:ℝ)
  let low := s.indicator g
  have hl : Integrable low volume := (integrable_indicator_iff measurableSet_closedBall).2
    ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall ..))
  let c := 2*Real.pi^2*(m:ℝ)^2
  have hc : 0≤c := by dsimp [c];positivity
  refine ⟨c*(∫ ξ, ‖low ξ‖),mul_nonneg hc (integral_nonneg fun _ => norm_nonneg _),?_⟩
  intro X
  have pt (ξ : Space n) : ‖(phase X ξ*weight n ξ) • low ξ‖ ≤ (c*‖X‖^2)*‖low ξ‖ := by
    by_cases h : ξ ∈ s
    · have hξ : ‖ξ‖≤(m:ℝ) := mem_closedBall_zero_iff.mp h
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg ..)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc |phase X ξ| *weight n ξ ≤ |phase X ξ| := mul_le_of_le_one_right (abs_nonneg _) (weight_le_one ..)
           _ ≤ (2*Real.pi^2)*(‖X‖*‖ξ‖)^2 := phase_quadratic X ξ
           _ ≤ c*‖X‖^2 := by
             dsimp only [c]
             calc _ = ((2*Real.pi^2)*‖X‖^2)*‖ξ‖^2 := by ring
                  _ ≤ _ := by rw [mul_right_comm (2*Real.pi^2) ((m:ℝ)^2)];gcongr
    · simp only [low,indicator_of_notMem h,smul_zero,norm_zero,mul_zero,le_refl]
  apply (norm_integral_le_of_norm_le (hl.norm.const_mul (c*‖X‖^2)) (.of_forall pt)).trans_eq
  rw [integral_const_mul];ring

/-- For a fixed `g` in `L²`, `remainder g X = o(‖X‖^(3/2))` as `X → 0`. -/
theorem remainder_isLittleO (g : Space n → H) (hg : MemLp g 2 volume) :
    remainder g =o[𝓝 0] (fun X : Space n => ‖X‖^(3/2:ℝ)) := by
  classical
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have tend := (tail_tendsto hg).const_mul (constant n)
  rw [mul_zero] at tend
  obtain ⟨m,hm⟩ := (tend.eventually_lt_const (by linarith : 0<ε/2)).exists
  let s := closedBall (0:Space n) (m:ℝ)
  let low := s.indicator g
  let high := sᶜ.indicator g
  obtain ⟨A,hA,bd⟩ := bounded_frequency g hg m
  have high2 : MemLp high 2 volume := hg.indicator measurableSet_closedBall.compl.nullMeasurableSet
  have low2 : MemLp low 2 volume := hg.indicator measurableSet_closedBall.nullMeasurableSet
  have eq (X : Space n) : remainder g X = remainder low X + remainder high X := by
    rw [remainder,remainder,remainder,←integral_add (remainder_integrable low2 X) (remainder_integrable high2 X)]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases h : ξ ∈ s <;> simp [low,high,h]
  have shrink : Tendsto (fun X : Space n => A*Real.sqrt ‖X‖) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,Real.sqrt_zero,mul_zero] using ((Real.continuous_sqrt.comp (continuous_norm (E := Space n))).tendsto 0).const_mul A
  filter_upwards [shrink.eventually_lt_const (by linarith : 0<ε/2)] with X hx
  have hr := Real.rpow_nonneg (norm_nonneg X) (3/2:ℝ)
  have split : ‖X‖^2 = Real.sqrt ‖X‖*‖X‖^(3/2:ℝ) := by
    by_cases h : X=0
    · simp [h]
    · rw [Real.sqrt_eq_rpow,←Real.rpow_add (norm_pos_iff.mpr h)]
      norm_num
  rw [eq,Real.norm_eq_abs,abs_of_nonneg hr]
  calc ‖remainder low X+remainder high X‖ ≤ A*‖X‖^2+(constant n*l2Size high)*‖X‖^(3/2:ℝ) :=
         (norm_add_le ..).trans (add_le_add (bd X) (remainder_le high high2 X))
       _ = (A*Real.sqrt ‖X‖+constant n*l2Size high)*‖X‖^(3/2:ℝ) := by rw [split];ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by change constant n * l2Size high < ε/2 at hm;linarith) hr

end ThermalCrystals.Ground.EvenFourier
