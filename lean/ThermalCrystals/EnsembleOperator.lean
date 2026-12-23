module

public import ThermalCrystals.LabelSplit

/-! Positive trace-class operators `∫ |w(y)⟩⟨w(y)| dμ(y)` built from a measurable family of
vectors, and their sums. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Interacting
variable {N : ℕ}

/-- The class in `L²` of a function, or zero if the function is not square integrable. -/
def toL2 (S : Lattice) (F : SectorConfig N → ℂ) : SpaceSpinL2 S N := by
  classical
  exact if h : MemLp F 2 (fermionConfigMeasure S N) then h.toLp _ else 0

theorem toL2_eq_of_ae (S : Lattice) {F : SectorConfig N → ℂ} {w : SpaceSpinL2 S N}
    (h : ⇑w =ᵐ[fermionConfigMeasure S N] F) : toL2 S F = w := by
  classical
  have m := MemLp.ae_eq h (Lp.memLp w)
  rw [toL2,dite_eq_left m]
  exact Lp.ext (m.coeFn_toLp.trans h.symm)

/-- For a jointly measurable family of functions, the classes in `L²` depend measurably on the
parameter. -/
theorem toL2_measurable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (S : Lattice) (F : Y → SectorConfig N → ℂ)
    (hm : Measurable (fun q : Y × SectorConfig N => F q.1 q.2))
    (hL : ∀ᵐ y ∂μ, MemLp (F y) 2 (fermionConfigMeasure S N)) :
    AEStronglyMeasurable (fun y => toL2 S (F y)) μ := by
  classical
  let ρ := fermionConfigMeasure S N
  let c := fun s n (y : Y) => ∫ x, inner ℂ ((sectorMode S s n) x) (F y x) ∂ρ
  have hc s n : StronglyMeasurable (c s n) := by
    have hm₁ := ((Lp.stronglyMeasurable (sectorMode S s n)).comp_measurable
      (measurable_snd : Measurable (Prod.snd : Y × SectorConfig N → SectorConfig N)))
    have scalar : StronglyMeasurable (fun q : Y × SectorConfig N => inner ℂ ((sectorMode S s n) q.2) (F q.1 q.2)) :=
      hm₁.inner hm.stronglyMeasurable
    exact scalar.integral_prod_right' (ν:=ρ)
  let P := fun (m : ℕ) (y : Y) => ∑ s : SectorSpin N, ∑ n ∈ sectorCutoff N m, c s n y • sectorMode S s n
  apply aestronglyMeasurable_of_tendsto_ae (f:=P) atTop
  · intro m
    exact ((Finset.stronglyMeasurable_fun_sum Finset.univ (fun s _ => Finset.stronglyMeasurable_fun_sum (sectorCutoff N m)
      (fun n _ => (hc s n).smul (stronglyMeasurable_const (b:=sectorMode S s n))))).aestronglyMeasurable (μ:=μ))
  · filter_upwards [hL] with y hy
    have rep : ⇑(toL2 S (F y)) =ᵐ[ρ] F y := by
      rw [toL2,dite_eq_left hy]; exact hy.coeFn_toLp
    have coeff (s n) : sectorCoeff S (toL2 S (F y)) s n = c s n y := by
      rw [sectorCoeff,L2.inner_def]
      exact integral_congr_ae (rep.mono fun x hx => congrArg (inner ℂ ((sectorMode S s n) x)) hx)
    exact (sectorTruncate_tendsto_L2 S (toL2 S (F y))).congr fun m => by simp only [P,sectorTruncate,coeff]

section Ensemble
variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `∫ |w(y)⟩⟨w(y)| dμ(y)`. -/
def ensembleOperator (μ : Measure Y) (w : Y → H) : H →L[ℂ] H := ∫ y, rankOne ℂ (w y) (w y) ∂μ

omit [CompleteSpace H] in
private theorem ensemble_integrable (μ : Measure Y) (w : Y → H) (hm : AEStronglyMeasurable w μ)
    (hi : Integrable (fun y => ‖w y‖^2) μ) : Integrable (fun y => rankOne ℂ (w y) (w y)) μ := by
  have cont : Continuous (fun u : H => rankOne ℂ u u) := by
    simp only [rankOne_def']
    exact (ContinuousLinearMap.toSpanSingletonLIE ℂ H).continuous.clm_comp (innerSL ℂ (E:=H)).continuous
  exact hi.mono' (cont.comp_aestronglyMeasurable hm) (ae_of_all _ fun y => by simp [pow_two])

/-- Its quadratic form is `∫ |⟨w(y), z⟩|² dμ(y)`. -/
theorem ensembleOperator_quad (μ : Measure Y) (w : Y → H) (hm : AEStronglyMeasurable w μ)
    (hi : Integrable (fun y => ‖w y‖^2) μ) (z : H) :
    inner ℂ z (ensembleOperator μ w z) = ((∫ y, ‖inner ℂ (w y) z‖^2 ∂μ : ℝ):ℂ) := by
  have eval := ((innerSL ℂ z).comp (ContinuousLinearMap.apply ℂ H z)).integral_comp_comm
    (ensemble_integrable μ w hm hi)
  change (∫ y, inner ℂ z ((rankOne ℂ (w y) (w y)) z) ∂μ) = inner ℂ z (ensembleOperator μ w z) at eval
  rw [← eval,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with y
  rw [rankOne_apply,inner_smul_right,← inner_conj_symm (𝕜:=ℂ) z (w y),Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq]

/-- Its trace is `∫ ‖w(y)‖² dμ(y)`. -/
theorem ensembleOperator_trace (μ : Measure Y) (w : Y → H) (hm : AEStronglyMeasurable w μ)
    (hi : Integrable (fun y => ‖w y‖^2) μ) {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ H) :
    HasSum (fun j => (inner ℂ (e j) (ensembleOperator μ w (e j))).re) (∫ y, ‖w y‖^2 ∂μ) := by
  let a := fun (j : ι) (y : Y) => ‖inner ℂ (w y) (e j)‖^2
  have row (y : Y) : HasSum (fun j => a j y) (‖w y‖^2) := by
    have h := Complex.reCLM.hasSum (e.hasSum_inner_mul_inner (w y) (w y))
    convert h using 1
    · funext j
      simp only [Complex.reCLM_apply,a]
      rw [← inner_conj_symm (𝕜:=ℂ) (e j) (w y),Complex.mul_conj]
      simp [Complex.normSq_eq_norm_sq,-Complex.ofReal_pow]
    · simp [Complex.reCLM_apply,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]
  have meas (j : ι) : AEStronglyMeasurable (a j) μ :=
    ((hm.inner (aestronglyMeasurable_const (b:=e j))).norm.pow 2)
  have result := hasSum_integral_of_dominated_convergence a meas
    (fun j => ae_of_all μ fun y => le_of_eq (Real.norm_of_nonneg (sq_nonneg _)))
    (ae_of_all μ fun y => (row y).summable)
    (hi.congr (ae_of_all μ fun y => (row y).tsum_eq.symm)) (ae_of_all μ row)
  simpa only [ensembleOperator_quad μ w hm hi,Complex.ofReal_re,a] using result

/-- If almost every `w(y)` lies in a closed subspace, so does the range of the operator. -/
theorem ensembleOperator_mem (μ : Measure Y) (w : Y → H) (hm : AEStronglyMeasurable w μ)
    (hi : Integrable (fun y => ‖w y‖^2) μ) (U : Submodule ℂ H) (hc : IsClosed (U : Set H))
    (hu : ∀ᵐ y ∂μ, w y ∈ U) (z : H) : ensembleOperator μ w z ∈ U := by
  let : CompleteSpace U := hc.isComplete.completeSpace_coe
  let P := U.starProjection
  have ev := ((ContinuousLinearMap.apply ℂ H z).integral_comp_comm (ensemble_integrable μ w hm hi))
  have pev := ((P.comp (ContinuousLinearMap.apply ℂ H z)).integral_comp_comm (ensemble_integrable μ w hm hi))
  apply (Submodule.starProjection_eq_self_iff (K:=U)).mp
  change P (ensembleOperator μ w z) = ensembleOperator μ w z
  refine pev.symm.trans ((integral_congr_ae ?_).trans ev)
  filter_upwards [hu] with y hy
  exact (Submodule.starProjection_eq_self_iff (K:=U)).mpr (U.smul_mem _ hy)

/-- If the traces of a family of positive operators sum to `totalMass`, the operators sum in norm
to a positive operator with this trace, and a closed subspace that contains all ranges contains
the range of the sum. -/
theorem positive_ensemble_sum {D : Type*} (A : D → H →L[ℂ] H) (d : D → ℝ)
    {totalMass : ℝ} (normLe : ∀ t, ‖A t‖ ≤ d t) (hd : HasSum d totalMass)
    (pos : ∀ t, (A t).IsPositive) (U : Submodule ℂ H) (hc : IsClosed (U : Set H))
    (mem : ∀ t z, A t z ∈ U)
    (tr : ∀ {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ H) t,
      HasSum (fun j => (inner ℂ (e j) (A t (e j))).re) (d t)) :
    let T := ∑' t, A t
    HasSum A T ∧ T.IsPositive ∧ (∀ z, T z ∈ U) ∧
      ∀ {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ H),
        HasSum (fun j => (inner ℂ (e j) (T (e j))).re) totalMass := by
  intro T
  have s := (Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) normLe hd.summable)).hasSum
  have sum_eval (z : H) := ((innerSL ℂ z).comp (ContinuousLinearMap.apply ℂ H z)).hasSum s
  have re (z : H) : HasSum (fun t => (inner ℂ z (A t z)).re) (inner ℂ z (T z)).re :=
    Complex.reCLM.hasSum (sum_eval z)
  refine ⟨s,?_,?_,?_⟩
  · rw [ContinuousLinearMap.isPositive_iff_complex]
    intro z
    have realRight (t) : (((inner ℂ z (A t z)).re : ℝ) : ℂ) = inner ℂ z (A t z) := by
      rw [← (pos t).inner_left_eq_inner_right z z]
      exact ((ContinuousLinearMap.isPositive_iff_complex (A t)).mp (pos t) z).1
    have cast := Complex.ofRealCLM.hasSum (re z)
    have eqn : (((inner ℂ z (T z)).re : ℝ):ℂ) = inner ℂ z (T z) :=
      cast.unique ((sum_eval z).congr_fun fun t => realRight t)
    rw [← inner_conj_symm (𝕜:=ℂ) (T z) z,← eqn,Complex.conj_ofReal]
    refine ⟨rfl,?_⟩
    change 0 ≤ (inner ℂ z (T z)).re
    rw [← (re z).tsum_eq]
    exact tsum_nonneg fun t => (pos t).re_inner_nonneg_right z
  · intro z
    apply hc.mem_of_tendsto ((ContinuousLinearMap.apply ℂ H z).hasSum s)
    exact Eventually.of_forall fun J => U.sum_mem fun t _ => mem t z
  · intro ι _ e
    let f := fun p : D × ι => (inner ℂ (e p.2) (A p.1 (e p.2))).re
    have nn : 0 ≤ f := fun p => (pos p.1).re_inner_nonneg_right _
    have ss : Summable f := (summable_prod_of_nonneg nn).mpr
      ⟨fun t => (tr e t).summable,by simpa only [f,(tr e _).tsum_eq] using hd.summable⟩
    have total : ∑' t, ∑' j, f (t,j) = totalMass := by simpa only [f,(tr e _).tsum_eq] using hd.tsum_eq
    have sc : Summable (Function.uncurry (fun t j => f (t,j))) := ss
    have sw := sc.tsum_comm
    have rows (j) : HasSum (fun t => f (t,j)) (inner ℂ (e j) (T (e j))).re := re (e j)
    rw [← sw] at total
    simp_rw [(rows _).tsum_eq] at total
    have sj : Summable (fun j => ∑' t, f (t,j)) := ss.prod_symm.prod
    simp_rw [(rows _).tsum_eq] at sj
    exact sj.hasSum_iff.mpr total

end Ensemble

end ThermalCrystals.Interacting

