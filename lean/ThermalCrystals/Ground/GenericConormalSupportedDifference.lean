import ThermalCrystals.Ground.GenericConormalDifferenceMass

/-! # The lower-order difference bound from the original padded H¹ chart alone -/

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
local notation "μ" => (volume : Measure Phys)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "K" => Lp H 2 μ

private theorem native_gradient_off (u : K) (du : Fin 3 → K) (weak : HasHilbertWeakGradient u (fun j => du j))
    {U : Set Phys} (openU : IsOpen U) (off : ∀ᵐ x ∂μ, x∈U → u x=0) (j : Fin 3) :
    ∀ᵐ x ∂μ, x∈U → du j x=0 := by
  apply openU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (((Lp.memLp (du j)).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
  intro φ hs hc inside
  let e := EuclideanSpace.single j (1:ℝ)
  have law := weak φ hs hc e
  have zero : (∫ x : Phys, fderiv ℝ φ x e • u x)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [off] with x hx
    by_cases mem : x∈U
    · simp [hx mem]
    · have far : x∉tsupport φ := fun hi => mem (inside hi)
      simp [fderiv_of_notMem_tsupport ℝ far]
  rw [zero] at law
  simpa only [e,PiLp.single_apply,Pi.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,zero_eq_neg] using law

/-- Bounded support of the original column suffices to put the native conormal
derivative in L²; support of the weak derivative follows from locality. The
constant grows only linearly in the physical radius. -/
theorem supported_generator (V : ConormalGenerator) {R : ℝ} (_hR : 0≤R) (u : K) (du : Fin 3 → K)
    (weak : HasHilbertWeakGradient u (fun j => du j)) (off : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R → u x=0) :
    ∃ d : K, (⇑d =ᵐ[μ] V.ofGradient (fun j => du j)) ∧ ‖d‖≤R*(∑ j, ‖V.coeff j‖*‖du j‖) := by
  let f := fun (j : Fin 3) (x : Phys) => V.coeff j x • du j x
  have bound (j : Fin 3) : ∀ᵐ x ∂μ, ‖f j x‖ ≤ (‖V.coeff j‖*R)*‖du j x‖ := by
    have outside := native_gradient_off u du weak (isClosed_closedBall.isOpen_compl) off j
    filter_upwards [outside] with x hx
    by_cases inside : x∈closedBall (0:Phys) R
    · rw [show ‖f j x‖=‖V.coeff j x‖*‖du j x‖ from norm_smul ..]
      exact mul_le_mul_of_nonneg_right (((V.coeff j).le_opNorm x).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp inside) (norm_nonneg _))) (norm_nonneg _)
    · simp [f,hx inside]
  have mem (j : Fin 3) : MemLp (f j) 2 μ := (Lp.memLp (du j)).of_le_mul
    ((V.coeff j).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (du j))) (bound j)
  let z := fun j => (mem j).toLp _
  have val (j : Fin 3) : ⇑(z j) =ᵐ[μ] f j := (mem j).coeFn_toLp
  have nrm (j : Fin 3) : ‖z j‖≤(‖V.coeff j‖*R)*‖du j‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [val j,bound j] with x v b
    rwa [v]
  refine ⟨∑ j, z j,?_,?_⟩
  · refine (Lp.coeFn_finsetSum _ z).trans ?_
    exact (eventuallyEq_sum (fun j _ => val j))
  · apply (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => nrm j)).trans_eq _)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _;ring

/-- Actual normalized finite difference in the original physical L² fibre. The
input has only its ordinary three H¹ derivatives and the padded chart support;
in particular no conormal successor, derivative-of-gradient or moved equation
is a premise. -/
theorem supported_difference_bound (V : ConormalGenerator) {R t : ℝ} (hR : 0≤R) (ht : |t|≤1)
    (u : K) (du : Fin 3 → K) (weak : HasHilbertWeakGradient u (fun j => du j))
    (off : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R → u x=0) :
    ‖((t:ℂ)⁻¹) • (V.pullColumn t u-u)‖ ≤ Real.sqrt ((Real.exp 1)^3)*R*(∑ j, ‖V.coeff j‖*‖du j‖) := by
  obtain ⟨d,rep,bd⟩ := V.supported_generator hR u du weak off
  have cap := V.difference_mass ht u d du weak rep
  by_cases zero : t=0
  · subst t;simp only [Complex.ofReal_zero,inv_zero,zero_smul,norm_zero];positivity
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left cap (inv_nonneg.mpr (abs_nonneg _))).trans
    rw [←mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr zero),one_mul]
    exact (mul_le_mul_of_nonneg_left bd (Real.sqrt_nonneg _)).trans_eq (by ring)

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
