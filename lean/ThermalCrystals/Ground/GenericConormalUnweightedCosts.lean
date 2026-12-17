import ThermalCrystals.Ground.GenericConormalQuotientSection

/-! # Fixed-volume cutoff losses at the first unweighted quotient estimate -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
open private l2_square from ThermalCrystals.Ground.GenericConormalQuotientSection
local notation "μ" => (volume : Measure Phys)
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem sq_integral_le {K : Type*} [NormedAddCommGroup K] (u : Lp H 2 μ) (v : Phys → K)
    {B : ℝ} (bd : ∀ᵐ x ∂μ, ‖v x‖≤B*‖u x‖) (s : Set Phys) :
    (∫ x : Phys in s, ‖v x‖^2)≤B^2*‖u‖^2 := by
  have mi := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).const_mul (B^2)
  have cut := integral_mono_of_nonneg (.of_forall fun x => sq_nonneg ‖v x‖) mi.integrableOn
    ((ae_restrict_of_ae (s:=s) bd).mono fun x hx => (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (mul_pow ..))
  apply cut.trans ((setIntegral_le_integral mi (.of_forall fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_)
  rw [integral_const_mul,l2_square]

private theorem tail_zero (u : Lp H 2 μ) : angularTail 0 u=u := by simp [angularTail]

omit [CompleteSpace F] in
/-- Fixed-volume losses in GE at k=a=0. Every primitive form derivative of the
spectator cutoff is a kinetic multiplier with the indicated finite bound.
All scalar cutoff and transverse-derivative constants are constructed here. -/
theorem fixed_unweighted_costs {n m : ℕ} (G : AngularChartDomain F Q H n) (J : G.Mask)
    {U : Set Phys} {σ C₁ C₂ : ℝ} (A : J.ChartForm U 0 m σ C₁ C₂) (χ : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (bounds : ∀ i, ∃ c : ℝ, 0≤c ∧ ∀ f, ‖A.derivative i f‖≤c*‖G.embed f‖) :
    ∃ B C : ℝ, 0≤B ∧ 0≤C ∧ (∀ x : Phys, |χ ‖x‖|≤B) ∧
      ∀ (u : Lp F 2 μ) (D : AngularEnergySection G.fibre 0 0 1),
      D.u=G.kinetic.compLp u → D.χ=χ → D.J=J.value → ∀ ρ : ℝ,
      A.loss 0 u χ/2+radialTransitionCost (fun x => D.J (D.u x)) 0 1 χ/2+
        angularTransverseCost (fun x => G.kinetic (u x)) χ J.derivative+D.outerMass ρ ≤ C*‖G.kinetic.compLp u‖^2 := by
  let mask := fun x : Phys => χ ‖x‖
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuous smooth.continuous
  have b₀ : 0≤B := (norm_nonneg _).trans (bound (0:Phys))
  let d := fun i (x : Phys) => fderiv ℝ mask x (EuclideanSpace.single i (1:ℝ))
  have has (i : Fin 3) : ∃ b : ℝ, 0≤b ∧ ∀ x, |d i x|≤b := by
    obtain ⟨C,h⟩ := (compact.fderiv_apply ℝ (EuclideanSpace.single i (1:ℝ))).exists_bound_of_continuous
      ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact ⟨C,(norm_nonneg _).trans (h 0),h⟩
  choose cd cd0 gd using has
  choose cs cs0 gs using bounds
  let spec := ∑ i, (B*cs i)^2
  let rad := ∑ i, (cd i*‖J.value‖)^2
  let trans := ∑ i, (B*‖J.derivative i‖)^2
  let outer := (B*‖J.value‖)^2
  refine ⟨B,spec/2+rad/2+trans+outer,b₀,by dsimp [spec,rad,trans,outer];positivity,bound,?_⟩
  intro u D vu cut gate ρ
  let h := G.kinetic.compLp u
  have mass (f : Phys → H) (c : ℝ) (hf : ∀ᵐ x ∂μ, ‖f x‖≤c*‖h x‖) : (∫ x : Phys, ‖f x‖^2)≤c^2*‖h‖^2 := by
    simpa only [setIntegral_univ] using sq_integral_le h f hf univ

  have hm : A.loss 0 u χ≤ spec*‖h‖^2 := by
    unfold AngularChartDomain.Mask.ChartForm.loss
    rw [tail_zero]
    simp only [spec,Finset.sum_mul]
    apply Finset.sum_le_sum fun i _ => mass _ _ ?_
    filter_upwards [G.spectator.coeFn_compLp u,G.kinetic.coeFn_compLp u] with x hx hk
    rw [norm_smul,Real.norm_eq_abs,hx,show h x=G.kinetic (u x) from hk]
    exact (mul_le_mul (bound x) (gs i _) (norm_nonneg _) b₀).trans_eq (mul_assoc ..).symm
  have hr : radialTransitionCost (fun x => D.J (D.u x)) 0 1 χ≤rad*‖h‖^2 := by
    unfold radialTransitionCost
    simp only [angularWeight,neg_zero,zero_div,Real.rpow_zero,one_mul,gate,vu,rad,Finset.sum_mul]
    apply Finset.sum_le_sum fun i _ => mass _ _ ?_
    filter_upwards [] with x
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (gd i x) (J.value.le_opNorm _) (norm_nonneg _) (cd0 i)).trans_eq (mul_assoc ..).symm
  have hy : angularTransverseCost (fun x => G.kinetic (u x)) χ J.derivative≤trans*‖h‖^2 := by
    unfold angularTransverseCost
    simp only [trans,Finset.sum_mul]
    apply Finset.sum_le_sum fun i _ => mass _ _ ?_
    filter_upwards [G.kinetic.coeFn_compLp u] with x hx
    rw [norm_smul,Real.norm_eq_abs,show h x=_ from hx]
    exact (mul_le_mul (bound x) ((J.derivative i).le_opNorm _) (norm_nonneg _) b₀).trans_eq (mul_assoc ..).symm
  have ho : D.outerMass ρ ≤ outer*‖h‖^2 := by
    apply sq_integral_le h _ ?_ _
    filter_upwards [J.value.coeFn_compLp h] with x hx
    change ‖(D.χ ‖x‖:ℂ) • D.J.compLp (angularTail 0 D.u) x‖≤_
    rw [tail_zero,gate,vu,cut,show J.value.compLp (G.kinetic.compLp u) x=J.value (h x) from hx,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (bound x) (J.value.le_opNorm _) (norm_nonneg _) b₀).trans_eq (mul_assoc ..).symm
  change _≤_*‖h‖^2
  linarith only [hm,hr,hy,ho]

end ThermalCrystals.Ground.ColumnEngine
