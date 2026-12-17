import ThermalCrystals.Ground.GenericConormalPhysicalQuotient
import ThermalCrystals.Ground.GenericAngularOriginalAction

/-! # A fixed-volume dual bound for the genuine divided coefficient source -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private norm_pull_unit from ThermalCrystals.Ground.GenericConormalDifferenceMass
open private nonsingular from ThermalCrystals.Ground.GenericConormalFlowProbes
open private scale_change from ThermalCrystals.Ground.GenericConormalMovedCoefficients
open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport
local notation "μ" => (volume : Measure Phys)
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

private theorem flow_norm (V : ConormalGenerator) (t : ℝ) (x : Phys) : ‖V.flow t x‖=V.scale t*‖x‖ := by
  cases V with
  | dilation => simp only [flow,scale,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  | rotation j => simp only [flow,scale,LinearIsometryEquiv.norm_map,one_mul]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The genuine moved bare-pole vector on physical volume, including at zero
radius. Its norm stays bounded by the input Hardy vector for all unit time steps. -/
theorem moved_pole (V : ConormalGenerator) {t : ℝ} (ht : |t|≤1) (u p : Lp H 2 μ)
    (pole : ⇑p =ᵐ[μ] fun x => ‖x‖⁻¹ • u x) :
    ∃ pt : Lp H 2 μ, (⇑pt =ᵐ[μ] fun x => ‖x‖⁻¹ • V.pullColumn t u x) ∧
      ‖pt‖ ≤ Real.exp 1*Real.sqrt ((Real.exp 1)^3)*‖p‖ := by
  let scaleT := V.scale t
  let pt := scaleT • V.pullColumn t p
  refine ⟨pt,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul scaleT (V.pullColumn t p),V.pullColumn_ae t p,(nonsingular V t).ae pole,
      V.pullColumn_ae t u] with x hp hq hr hu
    change (scaleT • V.pullColumn t p) x=_
    rw [hp,Pi.smul_apply,hq,hr,hu,flow_norm,smul_smul]
    congr 1
    change scaleT*(scaleT*‖x‖)⁻¹=_
    rw [mul_inv,←mul_assoc,mul_inv_cancel₀ (V.scale_pos t).ne',one_mul]
  · rw [show ‖pt‖=|scaleT| *‖V.pullColumn t p‖ from norm_smul _ _,abs_of_pos (V.scale_pos _)]
    exact (mul_le_mul (scale_change V ht).1 (norm_pull_unit V ht p) (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] in
private theorem local_integral_form_bound {U : Set Phys} (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    {D : ℝ} (hD : 0≤D) (cap : ∀ x∈U, ‖F x‖ ≤ D) (v w : Lp Q 2 μ)
    (support : ∀ᵐ x ∂μ, x∉U → w x=0) :
    ‖∫ x : Phys, F x (w x) (v x)‖ ≤ D*‖w‖*‖v‖ := by
  have i := ((Lp.memLp w).norm.integrable_mul (Lp.memLp v).norm).const_mul D
  have h : ∀ᵐ x ∂μ, ‖F x (w x) (v x)‖≤D*(‖w x‖*‖v x‖) := by
    filter_upwards [support] with x hx
    by_cases inU : x∈U
    · have op := ((F x (w x)).le_opNorm (v x)).trans (mul_le_mul_of_nonneg_right
        (((F x).le_opNorm (w x)).trans (mul_le_mul_of_nonneg_right (cap _ inU) (norm_nonneg _))) (norm_nonneg _))
      exact op.trans_eq (mul_assoc ..)
    · simp [hx inU]
  have cs := angular_integral_cauchy (Lp.memLp w).norm (Lp.memLp v).norm (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
  change (∫ x : Phys, ‖w x‖*‖v x‖)≤Real.sqrt (∫ x : Phys, ‖w x‖^2)*Real.sqrt (∫ x : Phys, ‖v x‖^2) at cs
  rw [sqrt_integral_sq_lp,sqrt_integral_sq_lp] at cs
  apply (norm_integral_le_of_norm_le i h).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left cs hD).trans_eq (mul_assoc ..).symm

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] in
/-- The moved pole and full varying chart form in the quotient equation together
are bounded on its L² form-fibre test slot by one finite-system constant chosen
before the step and the test. Only the input H¹ column and the original scalar
form jets enter. The estimate also includes the zero-charge case. -/
theorem quotient_coefficient_budget (V : ConormalGenerator) {U : Set Phys} (openU : IsOpen U) (convex : Convex ℝ U)
    (E : Q →L[ℂ] H) (F : ConormalChartForm Q U) (Z R : ℝ) (hR : 0≤R)
    (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j)) :
    ∃ C : ℝ, 0≤C ∧ ∀ {t : ℝ}, |t|≤1 → ∀ w : Lp Q 2 μ,
      (∀ᵐ x ∂μ, x∉(U∩V.flow t ⁻¹' U)∩closedBall (0:Phys) R → w x=0) →
      let v := V.pullColumn t u
      ‖t⁻¹ • ((V.scale t*Z-Z) • (∫ x : Phys, ‖x‖⁻¹ • ⟪E.compLp w x,E.compLp v x⟫_ℂ)-
        ∫ x : Phys, (((((V.scale t)^2:ℝ):ℂ) • F.val (V.flow t x))-F.val x) (w x) (v x))‖ ≤ C*‖w‖ := by
  obtain ⟨D,hD,cap⟩ := V.moved_coefficients openU convex F R Z hR
  obtain ⟨p,pole,_⟩ := angular_original_pole_vector (E.compLp u) du weak
  let b := Real.sqrt ((Real.exp 1)^3)
  let c := Real.exp 1*b*‖p‖
  refine ⟨Real.exp 1*|Z| *‖E.compLpL 2 μ‖*c+D*b*‖u‖,by dsimp [c,b];positivity,?_⟩
  intro t ht w sup v
  by_cases zero : t=0
  · simp only [zero,inv_zero,zero_smul,norm_zero];positivity
  let U' := (U∩V.flow t ⁻¹' U)∩closedBall (0:Phys) R
  let F' := fun x => (((((V.scale t)^2:ℝ):ℂ) • F.val (V.flow t x))-F.val x)
  have bound (x : Phys) (hx : x∈U') := cap t ht x hx.1.1 (mem_closedBall_zero_iff.mp hx.2) hx.1.2
  have fc := local_integral_form_bound F' (mul_nonneg (abs_nonneg t) hD) (fun x hx => (bound x hx).2) v w sup
  have zc : |V.scale t*Z-Z|≤|t| *(Real.exp 1*|Z|) := by
    rw [show V.scale t*Z-Z=(V.scale t-1)*Z by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right (scale_change V ht).2.1 (abs_nonneg Z)).trans_eq (mul_assoc ..)
  obtain ⟨pt,ptv,ptb⟩ := V.moved_pole ht (E.compLp u) p pole
  have pairing : (∫ x : Phys, ‖x‖⁻¹ • ⟪E.compLp w x,E.compLp v x⟫_ℂ)=⟪E.compLp w,pt⟫_ℂ := by
    rw [L2.inner_def,V.pullColumn_comp t E u]
    apply integral_congr_ae
    filter_upwards [ptv] with x hx
    change _=inner ℂ (E.compLp w x) (pt x)
    simp only [hx,←Complex.coe_smul,inner_smul_right,smul_eq_mul]
  have mq : ‖v‖≤b*‖u‖ := norm_pull_unit V ht u
  have eqw : ‖E.compLp w‖≤‖E.compLpL 2 μ‖*‖w‖ := (E.compLpL 2 μ).le_opNorm w
  have pc := (norm_inner_le_norm (𝕜:=ℂ) (E.compLp w) pt).trans (mul_le_mul eqw ptb (norm_nonneg _) (by positivity))
  rw [pairing,norm_smul,Real.norm_eq_abs,abs_inv]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr (abs_nonneg _))).trans
  rw [norm_smul,Real.norm_eq_abs]
  have one := (mul_le_mul zc pc (norm_nonneg _) (by positivity))
  have two := fc.trans (mul_le_mul_of_nonneg_left mq (by positivity))
  have add := mul_le_mul_of_nonneg_left (add_le_add one two) (inv_nonneg.mpr (abs_nonneg t))
  apply add.trans_eq
  dsimp only [c,b,F',v]
  field_simp [abs_ne_zero.mpr zero]

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
