module

public import ThermalCrystals.Ground.ConormalFlowTestVectors

/-! # Uniform kinetic-fibre mass of the x-flow difference quotients -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator
local notation "μ" => (volume : Measure Phys)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "K" => Lp H 2 μ

/-- The elementary compact real scalar tests against Hilbert-valued vectors. -/
def flowProbes (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Set (Lp H 2 μ) :=
  {q | ∃ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : H), q=testVector hs hc a}

theorem flowProbes_dense : Dense (Submodule.span ℂ (flowProbes H) : Set K) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro q hq
  change q=0
  apply Lp.ext
  apply Filter.EventuallyEq.trans _ (Filter.EventuallyEq.symm (Lp.coeFn_zero H 2 μ))
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero ((Lp.memLp q).locallyIntegrable (by norm_num))
  intro φ hs hc
  apply ext_inner_left ℂ
  intro a
  have h := hq (testVector hs hc a) (Submodule.subset_span (show testVector hs hc a∈flowProbes H from ⟨φ,hs,hc,a,rfl⟩))
  rw [inner_zero_right,←inner_testVector q hs.continuous hc a]
  exact h

omit [CompleteSpace H] in
theorem norm_pullColumn_le (V : ConormalGenerator) {t : ℝ} (ht : |t|≤1) (u : K) :
    ‖V.pullColumn t u‖ ≤ Real.sqrt ((Real.exp 1)^3)*‖u‖ := by
  have inv : (V.scale t)⁻¹ ≤ Real.exp 1 := by
    cases V with
    | rotation _ => simp [scale]
    | dilation => simpa only [scale,←Real.exp_neg] using (Real.exp_le_exp.mpr (show -t≤1 by linarith [(abs_le.mp ht).1]))
  have sq := V.moved_norm_sq t u _ (V.pullColumn_ae t u)
  have order := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (V.scale_pos _).le) inv 3) (sq_nonneg ‖u‖)
  rw [←sq] at order
  rw [←Real.sqrt_sq (norm_nonneg (V.pullColumn t u)),←Real.sqrt_sq (norm_nonneg u),←Real.sqrt_mul (by positivity : 0≤(Real.exp 1)^3)]
  exact Real.sqrt_le_sqrt order

/-- A bounded weak derivative on a dense set of test vectors controls
the strong norm of the increment on the whole unit time interval. -/
theorem difference_of_orbit_testVectors {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {t : ℝ} (ht : |t|≤1) (u d : ℝ → X) {M : ℝ} (bound : ∀ s : ℝ, |s|≤1 → ‖d s‖≤M)
    (P : Set X) (dense : Dense (Submodule.span ℂ P : Set X))
    (derive : ∀ q∈P, ∀ s : ℝ, HasDerivAt (fun r : ℝ => inner ℂ q (u r)) (inner ℂ q (d s)) s) :
    ‖u t-u 0‖ ≤ |t| *M := by
  let diff := u t-u 0
  have differentiable (q : X) (hq : q∈Submodule.span ℂ P) (s : ℝ) :
      HasDerivAt (fun r : ℝ => inner ℂ q (u r)) (inner ℂ q (d s)) s := by
    induction hq using Submodule.span_induction with
    | mem a ha => exact derive a ha s
    | zero => simpa only [inner_zero_left] using (hasDerivAt_const s (0:ℂ))
    | add a b _ _ ha hb => simpa only [inner_add_left,Pi.add_def] using ha.add hb
    | smul c a _ ha => simpa only [inner_smul_left] using ha.const_mul (starRingEnd ℂ c)
  have tested (q : X) (hq : q∈Submodule.span ℂ P) : ‖inner ℂ q diff‖ ≤ ‖q‖*(|t| *M) := by
    have derivBound (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) : ‖inner ℂ q (d s)‖ ≤ ‖q‖*M :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (bound s (abs_le.mpr hs)) (norm_nonneg _))
    have m := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (differentiable q hq s).hasDerivWithinAt) derivBound
      (show (0:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num) (abs_le.mp ht)
    change ‖inner ℂ q (u t) - inner ℂ q (u 0)‖ ≤ _ at m
    rw [←inner_sub_right] at m
    exact m.trans_eq (by rw [sub_zero,Real.norm_eq_abs];ring)
  have closed : IsClosed {q : X | ‖inner ℂ q diff‖ ≤ ‖q‖*(|t| *M)} :=
    isClosed_le ((continuous_id.inner continuous_const).norm) (continuous_norm.mul continuous_const)
  have whole : diff∈closure (Submodule.span ℂ P : Set X) := dense diff
  have res := closure_minimal (fun q hq => tested q hq) closed whole
  change ‖inner ℂ diff diff‖ ≤ ‖diff‖*(|t| *M) at res
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at res
  change ‖diff‖ ≤ |t| *M
  by_cases zero : diff=0
  · rw [zero,norm_zero]; exact mul_nonneg (abs_nonneg t) ((norm_nonneg _).trans (bound 0 (by norm_num)))
  · exact le_of_mul_le_mul_left (by simpa only [sq] using res) (norm_pos_iff.mpr zero)

/-- If the original H¹ column has its generator in the kinetic L² fibre
(as it does on every bounded padded chart), the L² mass of its flow
difference quotient is uniformly bounded. This bounds the mass term in the
finite-volume Gårding estimate before any higher energy regularity is known. -/
theorem difference_mass (V : ConormalGenerator) {t : ℝ} (ht : |t|≤1)
    (u d : K) (du : Fin 3 → K) (weak : HasHilbertWeakGradient u (fun j => du j))
    (gen : ⇑d =ᵐ[μ] V.ofGradient (fun j => du j)) :
    ‖V.pullColumn t u-u‖ ≤ |t| *(Real.sqrt ((Real.exp 1)^3)*‖d‖) := by
  have init : V.pullColumn 0 u=u := Lp.ext (by simpa only [flow_zero] using V.pullColumn_ae 0 u)
  conv_lhs => arg 1; arg 2;rw [←init]
  apply difference_of_orbit_testVectors ht (fun r => V.pullColumn r u) (fun r => V.pullColumn r d)
    (fun s hs => V.norm_pullColumn_le hs d) (flowProbes H) flowProbes_dense
  rintro q ⟨φ,hs,hc,v,rfl⟩ s
  exact V.flow_testVector_deriv s u d du weak gen φ hs hc v

end ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator
