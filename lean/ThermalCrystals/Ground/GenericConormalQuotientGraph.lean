import ThermalCrystals.Ground.GenericConormalMaskedAction

/-! # Uniform coefficient control in the actual finite-quotient energy equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private pole_tensor_value form_tensor_value from ThermalCrystals.Ground.GenericConormalMaskedAction
local notation "μ" => (volume : Measure Phys)
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "W" => ProductChartGraph 3 Q H

/-- On the actual finite difference the full masked-core Hamiltonian action is
the transported original inhomogeneity plus a term uniformly bounded in the
L² norm of the test value. This applies to each genuine squared GE test, with
no time-step energy bound or distributional successor in the assumptions. -/
theorem quotient_graph_equation (V : ConormalGenerator) {U : Set Phys} (openU : IsOpen U) (convex : Convex ℝ U)
    (E : Q →L[ℂ] H) (A : ConormalChartForm Q U) {n : ℕ} (dy : Fin n → Q →L[ℂ] H) (dr : Q →L[ℂ] H)
    (Z ζ κ R : ℝ) (hR : 0≤R) (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (off : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R → E.compLp u x=0)
    (D : Q → Prop) (S : (Phys → ℝ) → Q → ℂ)
    (orig : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ f, D f →
      tagFormRow E Z (A.addConstant openU (angularTransverseForm E dy dr ζ κ)).val u φ f=S φ f) :
    ∃ C : ℝ, 0≤C ∧ ∀ {t : ℝ}, |t|≤1 → ∀ {O : Set Phys}, IsOpen O → O⊆(U∩V.flow t ⁻¹' U)∩closedBall (0:Phys) R →
      let q := ((t:ℂ)⁻¹) • (V.pullColumn t u-u)
      ∃ (dq : Fin 3 → Lp H 2 μ) (L : Lp Q 2 μ →L⋆[ℂ] ℂ), HasHilbertWeakGradient (E.compLp q) (fun j => dq j) ∧
        ‖E.compLp q‖≤Real.sqrt ((Real.exp 1)^3)*R*(∑ j, ‖V.coeff j‖*‖du j‖) ∧
        (∀ w : Lp Q 2 μ, (∀ᵐ x ∂μ, x∉O → w x=0) → ‖L w‖≤C*‖w‖) ∧
        ∀ T : W →L⋆[ℂ] ℂ, (∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆O →
          ∀ f, D f → T (realChartTensor E hs hc f)=t⁻¹ • ((V.scale t)⁻¹ • S (φ ∘ V.flow (-t)) f-S φ f)) →
          ∀ w∈productChartCore E O D, (∀ᵐ x ∂μ, x∉O → w.1 x=0) →
          angularPhysicalAction A.val E dy dr q dq Z ζ κ w=T w+L w.1 := by
  let F := A.addConstant openU (angularTransverseForm E dy dr ζ κ)
  obtain ⟨C,hC,source⟩ := V.exists_quotient_source openU convex E F Z R hR u du weak
  refine ⟨C,hC,?_⟩
  intro t ht O op sub q
  let v := V.pullColumn t u
  obtain ⟨⟨dq,dqweak⟩,mass,row⟩ := V.physical_quotient openU E F ht hR Z u du weak off D S orig
  obtain ⟨L,read⟩ := source ht op sub
  refine ⟨dq,L,dqweak,mass,fun w off => (read w off).2,?_⟩
  intro T transport w mem inside
  let first : W →L[ℂ] Lp Q 2 μ := ContinuousLinearMap.fst ℂ _ _
  change _=(T+L.comp first) w
  apply physicalAction_of_masked_row E openU op (fun _ h => (sub h).1.1) A dy dr Z ζ κ q dq dqweak D _ _ w mem inside
  intro φ hs hc support f hf
  let p := realChartTensor E hs hc f
  have entry := (realChartTensor_spec E hs hc f).1
  have poff : ∀ᵐ x ∂μ, x∉O → p.1 x=0 := by
    filter_upwards [entry] with x hx out
    rw [show p.1 x=_ from hx,image_eq_zero_of_notMem_tsupport (fun h => out (support h)),zero_smul]
  rw [row φ hs hc (fun x hx => (sub (support hx)).1) f hf,add_apply,transport φ hs hc support f hf]
  change _=_+L p.1
  rw [(read p.1 poff).1,pole_tensor_value E v _ φ f entry,form_tensor_value _ v _ φ f entry]
  simp only [smul_sub,smul_add]
  abel

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
