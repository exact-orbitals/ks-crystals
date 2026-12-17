import ThermalCrystals.Ground.GenericConormalGraphRow
import ThermalCrystals.Ground.GenericConormalLocalQuotientEnergy

/-! # Transporting a shorter primitive graph row from its known conormal successor -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private pole_tensor_value form_tensor_value from ThermalCrystals.Ground.GenericConormalMaskedAction
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "X(" E ")" => TransverseDomain.graph (ContinuousLinearMap.compLpL 2 μ E)
local notation "W" => ProductChartGraph 3 F H

set_option maxHeartbeats 900000 in
/-- Any primitive tagged operator row carried by a strictly shorter graph column
has bounded finite conormal transport once its immediate successor is in the
graph. This includes its native kinetic, signed nuclear pole and varying form. -/
theorem SourceTransportBound.graph_row (V : ConormalGenerator) {U O : Set Phys} (ho : IsOpen U)
    (convex : Convex ℝ U) (op : IsOpen O) {R : ℝ} (hR : 0≤R) (E : F →L[ℂ] H)
    (inj : Function.Injective E) (A : ConormalChartForm F U) (Z : ℝ) (D : F → Prop)
    (u d : X(E)) (actual : ⇑(E.compLp d.val.fst) =ᵐ[μ] V.ofGradient (fun j => u.val.snd j)) :
    V.SourceTransportBound E U O R D (tagFormRow E Z A.val u.val.fst) := by
  let v := u.val.fst
  let dv := fun i : Fin 3 => u.val.snd i
  have weak := (TransverseDomain.mem_graph_iff (E.compLpL 2 μ) u.val).mp u.property
  obtain ⟨M,hM,orbit⟩ := V.graph_difference_bound E inj u d actual
  obtain ⟨K,hK,primitive⟩ := exists_bounded_graph_row ho E A Z
  obtain ⟨B,hB,comm⟩ := V.exists_quotient_source ho convex E A Z R hR v dv weak
  refine ⟨K*M+B,by positivity,?_⟩
  intro t ht sub
  let q : X(E) := ((t:ℂ)⁻¹) • (V.pullGraph t E u-u)
  have mass : ‖q‖≤M := by
    change ‖((t:ℂ)⁻¹) • (V.pullGraph t E u-u)‖≤M
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    by_cases zero : t=0
    · simpa only [zero,abs_zero,inv_zero,zero_mul] using hM
    apply (mul_le_mul_of_nonneg_left (orbit t ht) (inv_nonneg.mpr (abs_nonneg _))).trans_eq
    field_simp [abs_ne_zero.mpr zero]
  obtain ⟨L,bound,read⟩ := primitive q
  obtain ⟨T,TC⟩ := comm ht op sub
  let fst : W →L[ℂ] Lp F 2 μ := ContinuousLinearMap.fst ℂ _ _
  refine ⟨L-T.comp fst,?_,?_⟩
  · intro w _ off
    have outer : ∀ᵐ x ∂μ, x∉U → w.1 x=0 := off.mono fun x h out => h (fun i => out (sub i).1.1)
    change ‖L w-T w.1‖≤_
    apply (norm_sub_le _ _).trans
    apply (add_le_add (bound w outer) (TC w.1 off).2).trans
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mass hK) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_fst_le w) hB)
  · intro φ hs hc hi f hf
    let w := realChartTensor E hs hc f
    have val := (realChartTensor_spec E hs hc f).1
    have off : ∀ᵐ x ∂μ, x∉O → w.1 x=0 := val.mono fun x hx out => by
      rw [show w.1 x=φ x • f from hx,image_eq_zero_of_notMem_tsupport (fun mem => out (hi mem)),zero_smul]
    have row := (V.physical_quotient_law ho E A t Z v dv weak D (tagFormRow E Z A.val v)
      (fun _ _ _ _ _ _ => rfl)).2 φ hs hc (fun x hx => (sub (hi hx)).1) f hf
    change L w-T w.1=_
    rw [read φ hs hc (fun x hx => (sub (hi hx)).1.1) f,(TC w.1 off).1,
      pole_tensor_value E (V.pullColumn t v) w.1 φ f val,form_tensor_value _ (V.pullColumn t v) w.1 φ f val]
    change tagFormRow E Z A.val (((t:ℂ)⁻¹) • (V.pullColumn t v-v) : Lp F 2 μ) φ f-_=_
    rw [row]
    simp only [smul_add,smul_sub]
    abel

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
