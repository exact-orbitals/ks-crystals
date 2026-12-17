import ThermalCrystals.Ground.GenericConormalLocalQuotientEnergy

/-! # Local linear operations on the transported physical sources -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private flow_test from ThermalCrystals.Ground.GenericConormalFlowEquation
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {V : ConormalGenerator} {U O : Set Phys} {R : ℝ} {E : F →L[ℂ] H} {D : F → Prop}
variable {S T : (Phys → ℝ) → F → ℂ}

/-- Source values outside the physical chart or outside the admissible spectator
tests have no effect on its transported estimate. -/
theorem SourceTransportBound.congr (h : V.SourceTransportBound E U O R D S)
    (eq : ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ f, D f → S φ f=T φ f) :
    V.SourceTransportBound E U O R D T := by
  obtain ⟨B,hB,cap⟩ := h
  refine ⟨B,hB,?_⟩
  intro t ht sub
  obtain ⟨L,bl,atoms⟩ := cap ht sub
  refine ⟨L,bl,?_⟩
  intro φ hs hc hi f hf
  obtain ⟨sm,cp,img⟩ := flow_test V t φ hs hc (fun x hx => (sub (hi hx)).1.2)
  rw [atoms φ hs hc hi f hf,eq φ hs hc (fun x hx => (sub (hi hx)).1.1) f hf,eq _ sm cp img f hf]

theorem SourceTransportBound.add (h : V.SourceTransportBound E U O R D S) (k : V.SourceTransportBound E U O R D T) :
    V.SourceTransportBound E U O R D (fun φ f => S φ f+T φ f) := by
  obtain ⟨B,hB,b⟩ := h
  obtain ⟨C,hC,c⟩ := k
  refine ⟨B+C,add_nonneg hB hC,?_⟩
  intro t ht sub
  obtain ⟨L,bl,al⟩ := b ht sub
  obtain ⟨K,bk,ak⟩ := c ht sub
  refine ⟨L+K,fun w mem off => (norm_add_le _ _).trans ((add_le_add (bl w mem off) (bk w mem off)).trans_eq (add_mul ..).symm),?_⟩
  intro φ hs hc hi f hf
  rw [add_apply,al φ hs hc hi f hf,ak φ hs hc hi f hf]
  simp only [smul_add,smul_sub];abel

theorem SourceTransportBound.smul (h : V.SourceTransportBound E U O R D S) (a : ℝ) :
    V.SourceTransportBound E U O R D (fun φ f => a • S φ f) := by
  obtain ⟨B,hB,b⟩ := h
  refine ⟨|a| *B,mul_nonneg (abs_nonneg _) hB,?_⟩
  intro t ht sub
  obtain ⟨L,bl,al⟩ := b ht sub
  refine ⟨(a:ℂ) • L,fun w mem off => ?_,?_⟩
  · change ‖(a:ℂ) • (L w)‖≤_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (bl w mem off) (abs_nonneg _)).trans_eq (mul_assoc ..).symm
  · intro φ hs hc hi f hf
    rw [smul_apply,Complex.coe_smul,al φ hs hc hi f hf]
    simp only [smul_sub,smul_smul]
    congr 1 <;> ring_nf

theorem SourceTransportBound.sub (h : V.SourceTransportBound E U O R D S) (k : V.SourceTransportBound E U O R D T) :
    V.SourceTransportBound E U O R D (fun φ f => S φ f-T φ f) :=
  (h.add (k.smul (-1))).congr fun _ _ _ _ _ _ => by rw [neg_one_smul,sub_eq_add_neg]

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
