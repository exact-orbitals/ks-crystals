import ThermalCrystals.Ground.GenericConormalSourceKernels

/-! # Scalar-pair regularity of every differentiated chart coefficient -/

noncomputable section
open Set
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.ColumnEngine
open private exists_word_form from ThermalCrystals.Ground.GenericConormalFormWord
open private conormal_word_smooth from ThermalCrystals.Ground.GenericConormalSourceKernels
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- All scalar-pair Cartesian jets of every ordered conormal word remain
bounded on the same bounded physical chart. -/
theorem ConormalChartForm.exists_word {U : Set Phys} (A : ConormalChartForm F U)
    (ho : IsOpen U) {R : ℝ} (bounded : ∀ x∈U, ‖x‖≤R) (w : List ConormalGenerator) :
    ∃ B : ConormalChartForm F U, ∀ x∈U, ∀ f h, B.val x f h=conormalScalarWord w (fun y => A.val y f h) x := by
  obtain ⟨C,hC,b⟩ := A.bound w.length
  obtain ⟨J,row⟩ := exists_word_form w R ho bounded A.val hC (fun f h => (A.smooth f h).of_le (by simp)) b
  refine ⟨⟨J,fun f h => (conormal_word_smooth ho w (A.smooth f h)).congr (fun x hx => row x hx f h),?_⟩,row⟩
  intro m
  obtain ⟨D,hD,op⟩ := conormalScalarWord_jets w m R
  obtain ⟨K,hK,cb⟩ := A.bound (m+w.length)
  refine ⟨D*K,mul_nonneg hD hK,?_⟩
  intro j hj x hx f h
  have near : (fun y => J y f h)=ᶠ[𝓝 x] conormalScalarWord w (fun y => A.val y f h) :=
    Filter.mem_of_superset (ho.mem_nhds hx) fun y hy => row y hy f h
  rw [(near.iteratedFDeriv ℝ j).self_of_nhds]
  have cap := (op ho bounded (fun y => A.val y f h) (mul_nonneg (mul_nonneg hK (norm_nonneg f)) (norm_nonneg h))
    ((A.smooth f h).of_le (by simp)) (fun r hr y hy => cb r hr y hy f h)).2 j hj x hx
  simpa only [mul_assoc] using cap

/-- The zero coefficient leaves the original tagged operator unchanged. -/
def ConormalChartForm.zero (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Set Phys) : ConormalChartForm F U where
  val := 0
  smooth _ _ := contDiffOn_const
  bound m := by
    refine ⟨0,le_rfl,fun j _ x _ f h => ?_⟩
    change ‖iteratedFDeriv ℝ j (0 : Phys → ℂ) x‖≤_
    simp

end ThermalCrystals.Ground.ColumnEngine
