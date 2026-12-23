module

public import ThermalCrystals.Ground.ConormalQuotientBound

/-! # The bounded coefficient source for finite conormal differences -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator
local notation "μ" => (volume : Measure Phys)
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- The divided coefficient variation acts on just the L² form value of the test.
The constant is uniform in the finite flow step, the overlap chart and the test. -/
theorem exists_quotient_source (V : ConormalGenerator) {U : Set Phys} (openU : IsOpen U) (convex : Convex ℝ U)
    (E : Q →L[ℂ] H) (F : ConormalChartForm Q U) (Z R : ℝ) (hR : 0≤R)
    (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j)) :
    ∃ C : ℝ, 0≤C ∧ ∀ {t : ℝ}, |t|≤1 → ∀ {O : Set Phys}, IsOpen O → O⊆(U∩V.flow t ⁻¹' U)∩closedBall (0:Phys) R →
      ∃ L : Lp Q 2 μ →L⋆[ℂ] ℂ, ∀ w : Lp Q 2 μ, (∀ᵐ x ∂μ, x∉O → w x=0) →
        let v := V.pullColumn t u
        L w=t⁻¹ • ((V.scale t*Z-Z) • (∫ x : Phys, ‖x‖⁻¹ • ⟪E.compLp w x,E.compLp v x⟫_ℂ)-
          ∫ x : Phys, (((((V.scale t)^2:ℝ):ℂ) • F.val (V.flow t x))-F.val x) (w x) (v x)) ∧ ‖L w‖≤C*‖w‖ := by
  obtain ⟨C,hC,bound⟩ := V.quotient_coefficient_bound openU convex E F Z R hR u du weak
  obtain ⟨D,hD,cap⟩ := V.moved_coefficients openU convex F R Z hR
  obtain ⟨p,pole,_⟩ := angular_original_pole_vector (E.compLp u) du weak
  refine ⟨C,hC,?_⟩
  intro t ht O op sub
  let v := V.pullColumn t u
  let B := fun x => (((((V.scale t)^2:ℝ):ℂ) • F.val (V.flow t x))-F.val x)
  have opBound (x : Phys) (hx : x∈O) := (cap t ht x (sub hx).1.1 (mem_closedBall_zero_iff.mp (sub hx).2) (sub hx).1.2).2
  have smooth : Continuous (V.flow t) := ((V.flowMap t).continuous.congr (V.flowMap_apply t))
  have co (f a : Q) : ContinuousOn (fun x => B x f a) O := by
    change ContinuousOn (fun x => (((V.scale t)^2:ℝ):ℂ)*F.val (V.flow t x) f a-F.val x f a) O
    exact (continuousOn_const.mul ((F.smooth f a).continuousOn.comp smooth.continuousOn (fun _ h => (sub h).1.2))).sub
      ((F.smooth f a).continuousOn.mono (fun _ h => (sub h).1.1))
  have capB (x : Phys) (hx : x∈O) (f a : Q) : ‖B x f a‖≤(|t| *D)*‖f‖*‖a‖ :=
    ((B x f).le_opNorm a).trans (mul_le_mul_of_nonneg_right
      (((B x).le_opNorm f).trans (mul_le_mul_of_nonneg_right (opBound x hx) (norm_nonneg _))) (norm_nonneg _))
  obtain ⟨act,read⟩ := exists_angular_chart_action B op.measurableSet co (mul_nonneg (abs_nonneg t) hD) capB v
  obtain ⟨pt,mp,_⟩ := V.moved_pole ht (E.compLp u) p pole
  let pair := (innerSLFlip ℂ pt).comp (E.compLpL 2 μ)
  let L : Lp Q 2 μ →L⋆[ℂ] ℂ := ((t⁻¹:ℝ):ℂ) • ((((V.scale t*Z-Z:ℝ):ℂ) • pair)-act)
  refine ⟨L,?_⟩
  intro w off
  have value : pair w=(∫ x : Phys, ‖x‖⁻¹ • ⟪E.compLp w x,E.compLp v x⟫_ℂ) := by
    change inner ℂ (E.compLp w) pt=_
    rw [L2.inner_def,V.pullColumn_comp t E u]
    apply integral_congr_ae
    filter_upwards [mp] with x h
    change inner ℂ (E.compLp w x) (pt x)=_
    simp only [h,←Complex.coe_smul,inner_smul_right,smul_eq_mul]
  have eq : L w=t⁻¹ • ((V.scale t*Z-Z) • (∫ x : Phys, ‖x‖⁻¹ • ⟪E.compLp w x,E.compLp v x⟫_ℂ)-
      ∫ x : Phys, B x (w x) (v x)) := by
    simp only [L,smul_apply,sub_apply,read _ off,value,Complex.coe_smul]
  exact ⟨eq,eq ▸ bound ht w (off.mono fun x hx out => hx (fun h => out (sub h)))⟩

end ThermalCrystals.Ground.ColumnRegularity.ConormalGenerator
