module

public import ThermalCrystals.Ground.AngularTestGradient
public import ThermalCrystals.Ground.AngularChartTest

/-! # The squared angular test belongs to the masked spectator core -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "W" => ProductChartGraph 3 Q H

omit [CompleteSpace Q] [CompleteSpace H] in
/-- Applying a bounded spectator operator in the form and kinetic fibres preserves the
closed graph approximation, now with every approximating vector in its image. -/
theorem productChartCore_map_range (E : Q →L[ℂ] H) (B : Q →L[ℂ] Q) (A : H →L[ℂ] H)
    (rep : ∀ f, E (B f)=A (E f)) {U : Set Phys} {D : Q → Prop} {p : W}
    (hp : p∈productChartCore E U D) :
    (B.compLp p.1,fun j => A.compLp (p.2 j)) ∈ productChartCore E U (fun f => f ∈ Set.range B) := by
  let T : W →L[ℂ] W := ((B.compLpL 2 μ).comp (ContinuousLinearMap.fst ℂ _ _)).prod
    (ContinuousLinearMap.pi fun j => (A.compLpL 2 μ).comp
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _)))
  let V := productChartCore E U (fun f => f ∈ Set.range B)
  have bound : productChartCore E U D ≤ V.comap T.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ _ ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    apply Submodule.span_le.mpr
    rintro w ⟨φ,hs,hc,inside,f,_,val,grad⟩
    apply Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    refine ⟨φ,hs,hc,inside,B f,⟨f,rfl⟩,?_,fun j => ?_⟩
    · change ⇑(B.compLp w.1) =ᵐ[μ] _
      filter_upwards [B.coeFn_compLp w.1,val] with x he hv
      rw [he,hv,map_smul]
    · change ⇑(A.compLp (w.2 j)) =ᵐ[μ] _
      filter_upwards [A.coeFn_compLp (w.2 j),grad j] with x he hv
      rw [he,hv,map_smul,rep]
  exact bound hp

/-- A compact squared angular test can be approximated by product tensors
whose spectator vector has the specified mask. The mask need not have dense range. -/
theorem angularChart_squared_mem_masked_core [TopologicalSpace.SeparableSpace H]
    (E : Q →L[ℂ] H) (B : Q →L[ℂ] Q) (A : H →L[ℂ] H) (rep : ∀ f, E (B f)=A (E f))
    {U : Set Phys} (openU : IsOpen U) {g : Phys → ℝ} (smooth : ContDiff ℝ ∞ g)
    (compact : HasCompactSupport g) (inside : tsupport g ⊆ U) (k : ℕ) (u : Lp Q 2 μ)
    (regular : E.compLp u ∈ spaceH1 H) (w : W) {D : Q → Prop} (mem : w∈productChartCore E U D)
    (value : ⇑w.1 =ᵐ[μ] fun x => (g x)^2 • B (angularTail k u x)) :
    w∈productChartCore E U (fun f => f ∈ Set.range B) := by
  obtain ⟨du,wd⟩ := angularTail_mem_spaceH1 k regular
  let p : W := (angularTail k u,du)
  have link : ⇑(angularTail k (E.compLp u)) =ᵐ[μ] fun x => E (p.1 x) := by
    rw [angularTail_compLp_between]
    exact E.coeFn_compLp _
  have grad : HasHilbertWeakGradientN (fun x => E (p.1 x)) (fun j => p.2 j) :=
    chartWeakGradient_congr_ae wd link (fun _ => .rfl)
  have dense : Dense {f : Q | True} := by simp
  obtain ⟨v,mv,hv,_,_⟩ := productChart_squared_test E (ContinuousLinearMap.id ℂ Q)
    (ContinuousLinearMap.id ℂ H) (fun _ => rfl) openU dense smooth compact inside p grad
  let t : W := (B.compLp v.1,fun j => A.compLp (v.2 j))
  have mt : t∈productChartCore E U (fun f => f ∈ Set.range B) := productChartCore_map_range E B A rep mv
  have same : w.1=t.1 := by
    apply Lp.ext
    filter_upwards [value,B.coeFn_compLp v.1,hv] with x hw ht h
    change w.1 x = B.compLp v.1 x
    rw [hw,ht,h,B.map_smul_of_tower]
    rfl
  have eq : w=t := by
    apply Prod.ext same (funext fun j => Lp.ext ?_)
    exact weakGradientN_unique (show ⇑(E.compLp w.1) =ᵐ[μ] ⇑(E.compLp t.1) by rw [same])
      (fun i => (Lp.memLp (w.2 i)).locallyIntegrable (by norm_num))
      (fun i => (Lp.memLp (t.2 i)).locallyIntegrable (by norm_num))
      (productChartCore_weakGradient E mem) (productChartCore_weakGradient E mt) j
  exact eq ▸ mt

end ThermalCrystals.Ground.ColumnRegularity
