import ThermalCrystals.GroundPowerChain
import ThermalCrystals.Uniqueness.Coercivity

/-! Inverse-power tests in the actual Γ-fibre weak equation. -/
open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.BottomLower
open ThermalCrystals.Quotient

private lemma testDomain {v : Cell → ℝ} (hv : Integrable v μcell) {t : Cell → ℂ}
    (h : MemH1 t) (hB : MemLp t ∞ μcell) : FormDom v t := by
  refine ⟨h,?_⟩
  simp only [sq]
  exact memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hv.abs).fun_mul (r := 1) (hB.norm.fun_mul (r := ∞) hB.norm))

/-- The torus inverse-power test works for positive or negative s<1. The
meshwise bound M and the regularization δ enter the test's admissibility;
neither enters the constant in the resulting energy estimate. -/
theorem ground_inverse_power_energy (L : Lattice) {v g : Cell → ℝ} {ε M δ s : ℝ}
    (hv : Integrable v μcell) (he : IsWeakEigen L v 0 (fun x => (g x:ℂ)) ε)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hr : ∀ᵐ x ∂μcell, g x ∈ Icc 0 M) (_hs : s < 1) :
    ∃ h : MemH1 (fun x => (((g x+δ)^(s/2) : ℝ) : ℂ)),
      4*(1-s)*(∑ i, ∫ x, ‖covGrad L 0 h i x‖^2 ∂μcell) ≤ s^2 *
        ∫ x, 2*(max (v x) 0 + |ε|) * (g x+δ)^s ∂μcell := by
  let z (x : Cell) := g x+δ
  let t (x : Cell) := z x^(s-1)
  let u (x : Cell) := z x^(s/2)
  let c (x : Cell) := 2*(max (v x) 0 + |ε|)
  let d (i : Fin 3) := covGrad L 0 he.1.1 i
  have hz : ∀ᵐ x ∂μcell, 0 < z x := hr.mono fun x hx => add_pos_of_nonneg_of_pos hx.1 hδ
  obtain ⟨ht,htB,htD⟩ := shifted_power_chain L he.1.1 hM hδ hr (s-1)
  obtain ⟨hu,_,huD⟩ := shifted_power_chain L he.1.1 hM hδ hr (s/2)
  obtain ⟨_,hzB,_⟩ := shifted_power_chain L he.1.1 hM hδ hr s
  let I (i : Fin 3) := ∫ x, z x^(s-2)*‖d i x‖^2 ∂μcell
  have hp {x : ℝ} (hx : 0 < x) : (x^(s/2-1))^2 = x^(s-2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    congr 1
    ring
  have huI i : (∫ x, ‖covGrad L 0 hu i x‖^2 ∂μcell) = (s/2)^2 * I i := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [huD i,hz] with x hx hpz
    rw [hx]
    change ‖(((s/2 * z x^(s/2-1) : ℝ):ℂ) * d i x)‖^2 = _
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,hp hpz]
    ring
  have htI i : inner2 (d i) (covGrad L 0 ht i) = (((s-1)*I i : ℝ):ℂ) := by
    unfold I
    rw [←integral_const_mul,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [htD i] with x hx
    rw [hx]
    change conj (d i x) * (((((s-1)* z x^(s-1-1)) : ℝ):ℂ)*d i x) = _
    rw [show s-1-1 = s-2 from by ring]
    push_cast
    rw [←Complex.mul_conj']
    ring
  have eq := he.2 _ (testDomain hv ht htB.ofReal)
  unfold form at eq
  rw [kinForm_eq_covGrad L 0 he.1.1 ht] at eq
  change (1/2:ℂ) * ∑ i, inner2 (d i) (covGrad L 0 ht i) + _ = _ at eq
  simp_rw [htI] at eq
  have hmass : inner2 (fun x => (g x:ℂ)) (fun x => (t x:ℂ)) =
      ((∫ x, g x*t x ∂μcell : ℝ):ℂ) := by
    rw [←integral_complex_ofReal]
    unfold inner2
    simp
  have hpot : (∫ x, (v x:ℂ)*(conj (g x:ℂ)*(t x:ℂ)) ∂μcell) =
      ((∫ x, v x*(g x*t x) ∂μcell : ℝ):ℂ) := by
    rw [←integral_complex_ofReal]
    simp
  change (1/2:ℂ) * (∑ i, (((s-1)*I i : ℝ):ℂ)) +
    (∫ x, (v x:ℂ)*(conj (g x:ℂ)*(t x:ℂ)) ∂μcell) = (ε:ℂ)*inner2 (fun x => (g x:ℂ)) (fun x => (t x:ℂ)) at eq
  rw [hpot,hmass,←Complex.ofReal_sum,←Finset.mul_sum] at eq
  have eqR : (1/2:ℝ)*((s-1)*∑ i, I i) + (∫ x, v x*(g x*t x) ∂μcell) =
      ε*∫ x, g x*t x ∂μcell := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_sum] using eq
  have hm : AEStronglyMeasurable g μcell :=
    Complex.continuous_re.comp_aestronglyMeasurable he.1.1.1.aestronglyMeasurable
  have hgB : MemLp g ∞ μcell := MemLp.of_bound hm M (hr.mono fun x hx => by simpa [Real.norm_of_nonneg hx.1] using hx.2)
  have hgt : MemLp (fun x => g x*t x) ∞ μcell := hgB.fun_mul htB
  have hvgt : Integrable (fun x => v x*(g x*t x)) μcell :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hv).fun_mul (r := 1) hgt)
  have hGt : Integrable (fun x => g x*t x) μcell := hgt.integrable (by simp)
  have hc : Integrable c μcell := ((hv.sup (integrable_const 0)).add (integrable_const |ε|)).const_mul 2
  have hcz : Integrable (fun x => c x * z x^s) μcell :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hc).fun_mul (r := 1) hzB)
  have hbound : 2*(∫ x, v x*(g x*t x) ∂μcell) - 2*ε*(∫ x, g x*t x ∂μcell)
      ≤ ∫ x, c x*z x^s ∂μcell := by
    rw [←integral_const_mul,←integral_const_mul,←integral_sub (hvgt.const_mul 2) (hGt.const_mul (2*ε))]
    apply integral_mono_ae ((hvgt.const_mul 2).sub (hGt.const_mul (2*ε))) hcz
    filter_upwards [hr,hz] with x hx hz'
    have ht0 : 0 ≤ t x := Real.rpow_nonneg hz'.le _
    have hzpow : z x * t x = z x^s := by
      calc
        _ = z x^(s-1) * z x^(1:ℝ) := by rw [Real.rpow_one]; dsimp only [t]; ring
        _ = z x^(s-1+1) := (Real.rpow_add hz' _ _).symm
        _ = _ := by rw [sub_add_cancel]
    have hcv : 2*(v x-ε) ≤ c x := by dsimp [c]; linarith [le_max_left (v x) 0,neg_abs_le ε]
    have hcz0 : 0 ≤ c x := by dsimp [c]; positivity
    change 2*(v x*(g x*t x))-2*ε*(g x*t x) ≤ _
    calc
      _ = (2*(v x-ε))*(g x*t x) := by ring
      _ ≤ c x*(g x*t x) := mul_le_mul_of_nonneg_right hcv (mul_nonneg hx.1 ht0)
      _ ≤ c x*(z x*t x) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by dsimp [z]; linarith) ht0) hcz0
      _ = _ := by rw [hzpow]
  refine ⟨hu,?_⟩
  simp_rw [huI]
  rw [←Finset.mul_sum]
  have h : (1-s)*(∑ i, I i) ≤ ∫ x, c x*z x^s ∂μcell := by linarith
  calc
    _ = s^2*((1-s)*(∑ i, I i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg s)

/-- The fixed-fibre kinetic form carries its original one-half, so its
coefficient in the inverse-power inequality is eight. -/
theorem ground_inverse_power_kinetic (L : Lattice) {v g : Cell → ℝ} {ε M δ s : ℝ}
    (hv : Integrable v μcell) (he : IsWeakEigen L v 0 (fun x => (g x:ℂ)) ε)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hr : ∀ᵐ x ∂μcell, g x ∈ Icc 0 M) (hs : s < 1) :
    let w := fun x => (((g x+δ)^(s/2) : ℝ) : ℂ)
    MemH1 w ∧ 8*(1-s)*(kinForm L 0 w w).re ≤ s^2 *
        ∫ x, 2*(max (v x) 0 + |ε|) * (g x+δ)^s ∂μcell := by
  intro w
  obtain ⟨h,hE⟩ := ground_inverse_power_energy L hv he hM hδ hr hs
  refine ⟨h,?_⟩
  rw [kinForm_eq_covGrad L 0 h h]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) from by norm_num,Complex.re_ofReal_mul,Complex.re_sum]
  simp_rw [Uniqueness.inner2_self_re (Lp.memLp _)]
  linarith only [hE]

end ThermalCrystals.BottomLower
