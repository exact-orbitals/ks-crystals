import ThermalCrystals.WeakQuotientEquation

/-! Bilinear identity for the ground transform on the bounded H¹ core of a
single fibre. Both arguments of the transformed form carry the same Bloch
connection. The potential cancels using just the real weak Γ equation. -/
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

/-- Multiplication by a bounded H¹ test preserves the ground form domain. -/
theorem nearby_mul_formDom {v : Cell → ℝ} {g f : Cell → ℂ}
    (hg : FormDom v g) (hgB : MemLp g ∞ μcell) (hf : MemH1 f) (hfB : MemLp f ∞ μcell) :
    FormDom v (fun x => g x * f x) := by
  refine ⟨memH1_mul hg.1 hf hgB hfB, ?_⟩
  have hb : MemLp (fun x => ‖f x‖ * ‖f x‖) ∞ μcell := hfB.norm.mul hfB.norm
  convert hg.2.mul_of_top_right hb using 1
  funext x
  simp only [Pi.mul_apply, norm_mul]
  ring

/-- The shifted fibre form pulled back by the actual Γ ground equals the
weighted magnetic gradient form on arbitrary bounded H¹ arguments. -/
theorem nearby_ground_form_core {L : Lattice} {v g : Cell → ℝ} {e : ℝ}
    (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) e)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (κ : Fin 3 → ℝ)
    {f η : Cell → ℂ} (hf : MemH1 f) (hfB : MemLp f ∞ μcell)
    (hη : MemH1 η) (hηB : MemLp η ∞ μcell) :
    form L v κ (fun x => (g x : ℂ)*f x) (fun x => (g x : ℂ)*η x) -
      (e:ℂ)*inner2 (fun x => (g x : ℂ)*f x) (fun x => (g x : ℂ)*η x) =
    (1/2:ℂ) * ∑ i, ∫ x, (g x : ℂ)^2 *
      (conj (covGrad L κ hf i x) * covGrad L κ hη i x) ∂μcell := by
  let u := fun x => (g x : ℂ)
  let φ := fun x => u x * f x
  have hφ := nearby_mul_formDom hg.1 hgB hf hfB
  have hφB : MemLp φ ∞ μcell := hgB.fun_mul (r := ∞) hfB
  have hA := nearby_mul_formDom hg.1 hgB hη hηB
  have hφconj : FormDom v (fun x => conj (φ x)) :=
    ⟨memH1_conj hφ.1,by simpa [φ,u] using hφ.2⟩
  have hB := nearby_mul_formDom hφconj hφB.star hη hηB
  have he := hg.2 _ hB
  have heq (x) : conj (u x) * (conj (φ x) * η x) = conj (φ x) * (u x * η x) := by
    simp only [u,Complex.conj_ofReal]; ring
  change kinForm L 0 u _ + (∫ x, (v x : ℂ)*(conj (u x)*(conj (φ x)*η x)) ∂μcell) =
    (e:ℂ) * (∫ x, conj (u x)*(conj (φ x)*η x) ∂μcell) at he
  simp only [heq] at he
  change kinForm L κ φ _ + (∫ x, (v x:ℂ)*(conj (φ x)*(u x*η x)) ∂μcell) -
    (e:ℂ)*(∫ x, conj (φ x)*(u x*η x) ∂μcell) = _
  rw [← he, kinForm_eq_covGrad L κ hφ.1 hA.1,kinForm_eq_covGrad L 0 hg.1.1 hB.1]
  have hv (i : Fin 3) :
      inner2 (covGrad L κ hφ.1 i) (covGrad L κ hA.1 i) -
      inner2 (covGrad L 0 hg.1.1 i) (covGrad L 0 hB.1 i) =
        ∫ x, (g x : ℂ)^2 * (conj (covGrad L κ hf i x) * covGrad L κ hη i x) ∂μcell := by
    have h₁ := covGrad_mul_add L 0 κ hg.1.1 hη hgB hηB i
    have h₂ := covGrad_mul_add L (-κ) κ hφconj.1 hη hφB.star hηB i
    have h₃ := covGrad_mul_add L 0 κ hg.1.1 hf hgB hfB i
    rw [zero_add] at h₁ h₃
    rw [neg_add_cancel] at h₂
    have hreal := covGrad_zero_conj_ae L hg.1.1 (.of_forall fun x => Complex.conj_ofReal _) i
    unfold inner2
    rw [← integral_sub (Uniqueness.inner2_pair_integrable (Lp.memLp _) (Lp.memLp _))
      (Uniqueness.inner2_pair_integrable (Lp.memLp _) (Lp.memLp _))]
    apply integral_congr_ae
    filter_upwards [h₁,h₂,h₃,covGrad_conj L κ hφ.1 i,hreal] with x h1 h2 h3 hc hr
    change covGrad L κ hφ.1 i x = _ at h3
    change covGrad L 0 hB.1 i x = _ at h2
    change covGrad L (-κ) hφconj.1 i x = _ at hc
    rw [h1,h2,hc,h3]
    simp only [map_add,map_mul,hr,φ,u,Complex.conj_ofReal]
    ring
  simp only [← hv,Finset.sum_sub_distrib]
  ring

end ThermalCrystals.Quotient
