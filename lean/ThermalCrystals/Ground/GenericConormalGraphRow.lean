import ThermalCrystals.Ground.GenericConormalOrbitGraph

/-! # Primitive Coulomb and chart form rows as bounded actions of a graph column -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private l2_square from ThermalCrystals.Ground.GenericConormalQuotientSection
open private local_integral_form_bound from ThermalCrystals.Ground.GenericConormalQuotientBudget
open private form_tensor_value from ThermalCrystals.Ground.GenericConormalMaskedAction
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)
local notation "W" => ProductChartGraph 3 F H

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] in
private theorem graph_pole_norm (E : F →L[ℂ] H) (u : X(E)) (p : Lp H 2 μ)
    (val : ⇑p =ᵐ[μ] fun x => ‖x‖⁻¹ • E.compLp u.val.fst x) : ‖p‖≤2*‖u‖ := by
  let g := fun i : Fin 3 => u.val.snd i
  let v := E.compLp u.val.fst
  have weak := (TransverseDomain.mem_graph_iff (E.compLpL 2 μ) u.val).mp u.property
  have h := (angular_hardy_integral 0 (Lp.memLp v) (fun i => Lp.memLp (g i)) weak (fun _ h => by omega)).2
  have integral : ‖p‖^2=∫ x : Phys, ‖v x‖^2/‖x‖^2 := by
    rw [l2_square]
    apply integral_congr_ae
    filter_upwards [val] with x hx
    simp only [hx,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,←div_eq_inv_mul,div_pow,v]
  have ig (i : Fin 3) := (memLp_two_iff_integrable_sq_norm (Lp.memLp (g i)).aestronglyMeasurable).mp (Lp.memLp (g i))
  rw [←integral,integral_finsetSum _ (fun i _ => ig i)] at h
  simp_rw [←l2_square] at h
  have graph : ‖u‖^2=‖u.val.fst‖^2+∑ i, ‖g i‖^2 := by
    change ‖u.val‖^2=_
    rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  norm_num at h
  nlinarith only [h,graph,sq_nonneg ‖u.val.fst‖,norm_nonneg p,norm_nonneg u]

set_option maxHeartbeats 800000 in
/-- The native row of the full scalar-tested operator defines a graph functional
whose action on supported tests is bounded by a common constant times the
graph norm of the original column. The pole uses the three actual weak derivatives. -/
theorem exists_bounded_graph_row {U : Set Phys} (ho : IsOpen U) (E : F →L[ℂ] H) (A : ConormalChartForm F U) (Z : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ u : X(E), ∃ L : W →L⋆[ℂ] ℂ,
      (∀ w : W, (∀ᵐ x ∂μ, x∉U → w.1 x=0) → ‖L w‖≤C*‖u‖*‖w‖) ∧
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ f,
        L (realChartTensor E hs hc f)=tagFormRow E Z A.val u.val.fst φ f := by
  obtain ⟨C,hC,jet⟩ := A.bound 0
  have cap (x : Phys) (hx : x∈U) (f a : F) : ‖A.val x f a‖≤C*‖f‖*‖a‖ := by
    simpa only [norm_iteratedFDeriv_zero] using jet 0 le_rfl x hx f a
  have normA (x : Phys) (hx : x∈U) : ‖A.val x‖≤C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro f
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (cap x hx f)
  let B := E.compLpL 2 μ
  let P := 2*|Z| *‖B‖
  refine ⟨3+C+P,by dsimp [P];positivity,fun u => ?_⟩
  let v := u.val.fst
  let dv := fun i : Fin 3 => u.val.snd i
  let weak := (TransverseDomain.mem_graph_iff B u.val).mp u.property
  obtain ⟨p,pv,pole⟩ := angular_original_pole_vector (E.compLp v) dv weak
  have pb := graph_pole_norm E u p pv
  obtain ⟨act,read⟩ := exists_angular_chart_action A.val ho.measurableSet (fun f a => (A.smooth f a).continuousOn) hC cap v
  let fst : W →L[ℂ] Lp F 2 μ := ContinuousLinearMap.fst ℂ _ _
  let snd : W →L[ℂ] (Fin 3 → Lp H 2 μ) := ContinuousLinearMap.snd ℂ _ _
  let kin : W →L⋆[ℂ] ℂ := (2:ℂ)⁻¹ • ∑ i : Fin 3, (innerSLFlip ℂ (dv i)).comp ((ContinuousLinearMap.proj i).comp snd)
  let po : W →L⋆[ℂ] ℂ := (Z:ℂ) • (innerSLFlip ℂ p).comp (B.comp fst)
  let L := (kin-po)+act.comp fst
  have kinVal (w : W) : kin w=(2:ℂ)⁻¹*(∑ i, ⟪w.2 i,dv i⟫_ℂ) := by simp only [kin,smul_apply,sum_apply,smul_eq_mul];rfl
  have poVal (w : W) : po w=(Z:ℂ)*⟪E.compLp w.1,p⟫_ℂ := rfl
  refine ⟨L,fun w off => ?_,?_⟩
  · have vu : ‖v‖≤‖u‖ := WithLp.norm_fst_le (Lp F 2 μ) u.val
    have deriv (i : Fin 3) : ‖dv i‖≤‖u‖ := (PiLp.norm_apply_le u.val.snd i).trans (WithLp.norm_snd_le (Lp F 2 μ) u.val)
    have wnorm (i : Fin 3) : ‖w.2 i‖≤‖w‖ := (norm_le_pi_norm _ i).trans (norm_snd_le w)
    have k := (norm_sum_le _ _).trans (Finset.sum_le_sum fun (i:Fin 3) (_:i∈Finset.univ) =>
      (norm_inner_le_norm (𝕜:=ℂ) (w.2 i) (dv i)).trans (mul_le_mul (wnorm i) (deriv i) (norm_nonneg _) (norm_nonneg _)))
    have kb : ‖kin w‖≤3*‖u‖*‖w‖ := by
      rw [kinVal,norm_mul,norm_inv,Complex.norm_ofNat]
      simp only [Finset.sum_const,Finset.card_fin, nsmul_eq_mul,Nat.cast_ofNat] at k
      nlinarith only [k,norm_nonneg (∑ i, ⟪w.2 i,dv i⟫_ℂ)]
    have wb : ‖E.compLp w.1‖≤‖B‖*‖w‖ := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le w) B.opNorm_nonneg)
    have wp : ‖po w‖≤P*‖u‖*‖w‖ := by
      rw [poVal,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul wb pb (norm_nonneg p) (by positivity))) (abs_nonneg _)).trans_eq
      dsimp only [P];ring
    have ab : ‖act w.1‖≤C*‖u‖*‖w‖ := by
      rw [read _ off]
      apply (local_integral_form_bound A.val hC normA v w.1 off).trans
      calc C*‖w.1‖*‖v‖ ≤ C*‖w‖*‖u‖ := by gcongr;exact norm_fst_le w
           _ = _ := by ring
    change ‖kin w-po w+act w.1‖≤_
    exact ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add kb wp)) ab)).trans_eq (by ring)
  · intro φ hs hc hi f
    let w := realChartTensor E hs hc f
    have val := (realChartTensor_spec E hs hc f).1
    have off : ∀ᵐ x ∂μ, x∉U → w.1 x=0 := val.mono fun x hx out => by
      rw [show w.1 x=φ x • f from hx,image_eq_zero_of_notMem_tsupport (fun mem => out (hi mem)),zero_smul]
    have weak' := chartWeakGradient_congr_ae weak (E.coeFn_compLp v) (fun _ => .rfl)
    have tag := (conormalTagPair_realChart E Z v dv weak' hs hc f).1
    change kin w-po w+act w.1=_
    rw [kinVal,poVal,pole (E.compLp w.1),read w.1 off,form_tensor_value A.val v w.1 φ f val]
    exact congrArg (·+_) tag.symm

end ThermalCrystals.Ground.ColumnEngine
