module

public import ThermalCrystals.Ground.ConormalFormProduct

/-! # The differentiated tag and spectator equation on elementary chart tests -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

theorem weakGradient_comp {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : H →L[ℂ] K) {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 (volume : Measure Phys)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient u g) :
    HasHilbertWeakGradient (fun x => L (u x)) (fun j x => L (g j x)) := by
  intro φ hφ hc e
  have h₁ : Integrable (fun x : Phys => fderiv ℝ φ x e • u x) volume :=
    (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ.continuous_fderiv (by simp))) (hc.fderiv_apply ℝ e)
  have hm : MemLp (fun x => ∑ j, e j • g j x) 2 (volume : Measure Phys) :=
    memLp_finsetSum _ fun j _ => (hg j).const_smul (e j)
  have h₂ := (hm.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have h := congrArg L (hw φ hφ hc e)
  rw [←L.integral_comp_comm h₁,map_neg,←L.integral_comp_comm h₂] at h
  simpa only [ContinuousLinearMap.map_smul_of_tower,map_sum] using h

/-- The Lₓ+F equation on a compact scalar test and a spectator form vector.
The right hand side is any functional of those tests, including other chart terms. -/
def TagFormEquation {Q K : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (E : Q →L[ℂ] K)
    (U : Set Phys) (Z : ℝ) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (u : Phys → Q) (S : (Phys → ℝ) → Q → ℂ) : Prop :=
  ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ a : Q,
    (∫ x : Phys, tagCoulombTest Z φ x • ⟪E a,E (u x)⟫_ℂ) + (∫ x : Phys, φ x • F x a (u x)) = S φ a

/-- Starting from the product equation, the conormal successor has the signed
tag commutator 2Lₓ+Z/r for dilation, zero for rotation, and the additional inhomogeneity
−(V F)u. Only the ambient H¹ gradient of the preceding column appears. The successor
in Q is identified by an a.e. ambient representative, as supplied by energy compactness. -/
theorem ConormalGenerator.tagFormEquation_successor {Q K : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : ConormalGenerator) (E : Q →L[ℂ] K) (inj : Function.Injective E) {U : Set Phys} (ho : IsOpen U)
    (Z : ℝ) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) (hs : ∀ a b, ContDiffOn ℝ ∞ (fun x => F x a b) U)
    {C D : ℝ} (hD : 0 ≤ D) (hF : ∀ x ∈ U, ‖F x‖ ≤ C)
    (hd : ∀ x ∈ U, ∀ a b, ‖fderiv ℝ (fun y => F y a b) x‖ ≤ D*‖a‖*‖b‖) :
    ∃ G : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ, (∀ x ∈ U, ‖G x‖ ≤ D*‖V.generatorMap‖*‖x‖ ∧
        ∀ a b, G x a b = fderiv ℝ (fun y => F y a b) x (V.generatorMap x)) ∧
      ∀ {u v : Phys → Q} {g : Fin 3 → Phys → K}, LocallyIntegrable u (volume : Measure Phys) →
        LocallyIntegrable v (volume : Measure Phys) → MemLp (fun x => E (u x)) 2 (volume : Measure Phys) →
        (∀ j, MemLp (g j) 2 (volume : Measure Phys)) → HasHilbertWeakGradient (fun x => E (u x)) g →
        (∀ᵐ x ∂(volume : Measure Phys), E (v x) = V.ofGradient g x) →
        ∀ S, TagFormEquation E U Z F u S → TagFormEquation E U Z F v (fun φ a =>
          -S (V.adjointTest φ) a + V.radialDegree • ((2:ℝ) • (∫ x : Phys, tagCoulombTest Z φ x • ⟪E a,E (u x)⟫_ℂ) +
            Z • ∫ x : Phys, φ x • (‖x‖⁻¹ • ⟪E a,E (u x)⟫_ℂ)) - ∫ x : Phys, φ x • G x a (u x)) := by
  obtain ⟨G,jets,prod⟩ := V.form_product_source F ho hs hD hF hd
  refine ⟨G,jets,?_⟩
  intro u v g hu hv he hg hw rep S base
  have hweak : V.WeakDerivativeOn U (fun x => E (u x)) (fun x => E (v x)) := by
    intro φ hφ hc hU
    have ihn := V.weakDerivative_ofGradient U he hg hw φ hφ hc hU
    refine ihn.trans (congrArg Neg.neg (integral_congr_ae ?_))
    exact rep.mono fun x h => congrArg (φ x • ·) h.symm
  have d := V.weakDerivative_of_inclusion E inj hu hv hweak
  intro φ hφ hc hU a
  let L := innerSL ℂ (E a)
  let f := fun x => L (E (u x))
  let q := fun j x => L (g j x)
  let P := fun (ψ : Phys → ℝ) => ∫ x : Phys, ψ x • F x a (u x)
  let T := fun (ψ : Phys → ℝ) => ∫ x : Phys, tagCoulombTest Z ψ x • f x
  have hh : HasHilbertWeakGradient f q := weakGradient_comp L he hg hw
  have mf : MemLp f 2 (volume : Measure Phys) := L.comp_memLp' he
  have mq (j) : MemLp (q j) 2 (volume : Measure Phys) := L.comp_memLp' (hg j)
  have law := V.coulomb_source U Z mf mq hh
    (fun ψ => S ψ a-P ψ) (fun ψ hψ hcs hsupp => eq_sub_of_add_eq (base ψ hψ hcs hsupp a))
    φ hφ hc hU
  have sphi := base φ hφ hc hU a
  have rhs : S φ a-P φ = T φ := by change T φ+P φ=S φ a at sphi; rw [←sphi,add_sub_cancel_right]
  rw [rhs] at law
  have eval : (∫ x : Phys, tagCoulombTest Z φ x • ⟪E a,E (v x)⟫_ℂ) =
      ∫ x : Phys, tagCoulombTest Z φ x • V.ofGradient q x := by
    apply integral_congr_ae
    filter_upwards [rep] with x h
    rw [h]
    change tagCoulombTest Z φ x • L (V.ofGradient g x) = _
    simp only [ConormalGenerator.ofGradient,map_sum,ContinuousLinearMap.map_smul_of_tower,q]
  rw [eval,law]
  have pe := prod d hu hv φ hφ hc hU a
  change P (V.adjointTest φ) = _ at pe
  rw [pe]
  change -(_-(_-_)) + _ + _ = -_ + _ - _
  abel

end ThermalCrystals.Ground.ColumnRegularity
