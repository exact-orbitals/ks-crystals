import ThermalCrystals.QuotientDensityGradient
import ThermalCrystals.QuotientCovProducts

/-! # Ground-state gradient from a prescribed density on the cell -/

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal
namespace ThermalCrystals.Quotient

/-- Differentiate the actual density factorization in the zero-momentum fibre. -/
theorem covGrad_prescribed_density (L : Lattice) {g S ρ : Cell → ℝ}
    (hg : MemH1 (fun x => (g x:ℂ))) (hS : MemH1 (fun x => (S x:ℂ)))
    (hρ : MemH1 (fun x => (ρ x:ℂ)))
    (hgB : MemLp (fun x => (g x:ℂ)) ∞ μcell) (hSB : MemLp (fun x => (S x:ℂ)) ∞ μcell)
    (hid : ∀ᵐ x ∂μcell, g x ^ 2 * S x = L.vol * ρ x) (i : Fin 3) :
    ∀ᵐ x ∂μcell, 2 * (g x:ℂ) * (S x:ℂ) * covGrad L 0 hg i x =
      (L.vol:ℂ) * covGrad L 0 hρ i x - (g x:ℂ)^2 * covGrad L 0 hS i x := by
  let G : Cell → ℂ := fun x => (g x:ℂ)
  let s : Cell → ℂ := fun x => (S x:ℂ)
  let R : Cell → ℂ := fun x => (ρ x:ℂ)
  let F : Cell → ℂ := fun x => G x * G x
  have hF : MemH1 F := memH1_mul hg hg hgB hgB
  have hFB : MemLp F ∞ μcell := hgB.fun_mul hgB
  have hT := memH1_mul hF hS hFB hSB
  have hid' : (fun x => F x * s x) =ᵐ[μcell] (L.vol:ℂ) • R := by
    filter_upwards [hid] with x hx
    change (g x:ℂ)*(g x:ℂ)*(S x:ℂ) = (L.vol:ℂ)*(ρ x:ℂ)
    exact_mod_cast (by simpa only [pow_two] using hx : g x*g x*S x = L.vol*ρ x)
  let d := covGrad L 0 hρ i
  have h := covGrad_eq_of_coeff L 0 hT i ((L.vol:ℂ) • d) (by
    intro n
    rw [coeff_congr_ae (Lp.coeFn_smul (L.vol:ℂ) d), coeff_smul (Lp.memLp d), coeff_congr_ae hid',
      coeff_smul hρ.1]
    dsimp only [d]
    rw [coeff_covGrad]
    ring)
  have hscale : (covGrad L 0 hT i : Cell → ℂ) =ᵐ[μcell] (L.vol:ℂ) • (d : Cell → ℂ) := by
    rw [h]
    exact Lp.coeFn_smul _ _
  filter_upwards [covGrad_mul L 0 hg hg hgB hgB i, covGrad_mul L 0 hF hS hFB hSB i,
    hscale] with x hgg hgs hd
  change covGrad L 0 hT i x = (L.vol:ℂ) * d x at hd
  rw [hgs,hgg] at hd
  change (covGrad L 0 hg i x * (g x:ℂ) + (g x:ℂ) * covGrad L 0 hg i x) * (S x:ℂ) +
    ((g x:ℂ) * (g x:ℂ)) * covGrad L 0 hS i x = (L.vol:ℂ) * covGrad L 0 hρ i x at hd
  linear_combination hd

/-- Every zero-fibre component of the ground-state gradient has the same quantitative
L⁶ bound. The density factorization is assumed only almost everywhere. -/
theorem ground_gradient_L6 :
    ∃ C₆ > (0:ℝ), ∀ (L : Lattice) (g S ρ Δρ : Cell → ℝ)
      (hg : MemH1 (fun x => (g x:ℂ))) (hS : MemH1 (fun x => (S x:ℂ)))
      (_hSB : MemLp (fun x => (S x:ℂ)) ∞ μcell)
      (_hΔ : IsLaplacian L ρ Δρ) (_hρ : MemLp ρ 2 μcell) (_hΔρ : MemLp Δρ 2 μcell)
      (m s₀ M B : ℝ) (_hm : 0 < m) (_hs : 0 < s₀)
      (_hglo : ∀ᵐ x ∂μcell, m ≤ g x) (_hghi : ∀ᵐ x ∂μcell, g x ≤ M)
      (_hSlo : ∀ᵐ x ∂μcell, s₀ ≤ S x)
      (_hdS : ∀ i, ∀ᵐ x ∂μcell, ‖covGrad L 0 hS i x‖ ≤ B)
      (_hid : ∀ᵐ x ∂μcell, g x^2 * S x = L.vol * ρ x) (i : Fin 3),
      MemLp (covGrad L 0 hg i : Cell → ℂ) 6 μcell ∧
      lpNorm (covGrad L 0 hg i : Cell → ℂ) 6 μcell ≤
       (L.vol * (C₆ * Real.sqrt (densityGradFactor L) *
         (lpNorm ρ 2 μcell + lpNorm Δρ 2 μcell)) + M^2 * B) / (2*m*s₀) := by
  obtain ⟨C,hC,hρGrad⟩ := density_gradient_L6
  refine ⟨C,hC,?_⟩
  intro L g S ρ Δρ hg hS hSB hΔ hρ hΔρ m s₀ M B hm hs hglo hghi hSlo hdS hid i
  have hB : 0 ≤ B := by
    obtain ⟨x,hx⟩ := (hdS i).exists
    exact (norm_nonneg _).trans hx
  let R := memH1_of_isLaplacian_L2 L hΔ hρ hΔρ
  let d := covGrad L 0 R i
  obtain ⟨_,hd,hn⟩ := hρGrad L ρ Δρ hΔ hρ hΔρ i
  have hgB : MemLp (fun x => (g x:ℂ)) ∞ μcell := by
    apply memLp_top_of_bound hg.1.aestronglyMeasurable M
    filter_upwards [hglo,hghi] with x hx hM'
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hm.trans_le hx)] using hM'
  let A := (2*m*s₀)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let F : Cell → ℝ := A • (L.vol • (fun x => ‖d x‖) + fun _ => M^2*B)
  have hV := (vol_pos L).le
  have hf₁ : MemLp (L.vol • fun x => ‖d x‖) 6 μcell := hd.norm.const_smul _
  have hf₂ : MemLp (fun _ : Cell => M^2*B) 6 μcell := memLp_const _
  have hf : MemLp F 6 μcell := (hf₁.add hf₂).const_smul _
  have hdom : ∀ᵐ x ∂μcell, ‖covGrad L 0 hg i x‖ ≤ F x := by
    filter_upwards [covGrad_prescribed_density L hg hS R hgB hSB hid i, hglo, hghi, hSlo, hdS i]
      with x hx hgm hgM hSs hxB
    have hgp := hm.trans_le hgm
    have hSp := hs.trans_le hSs
    have hn' := (congrArg norm hx).le.trans (norm_sub_le _ _)
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgp,
      abs_of_pos hSp, abs_of_nonneg hV, Complex.norm_ofNat] at hn'
    change _ ≤ (2*m*s₀)⁻¹ * (L.vol * ‖d x‖ + M^2 * B)
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    have hden := mul_le_mul (mul_le_mul_of_nonneg_left hgm (by norm_num : (0:ℝ) ≤ 2)) hSs hs.le (by positivity)
    calc
      _ ≤ (2*g x*S x) * ‖covGrad L 0 hg i x‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ ≤ L.vol * ‖covGrad L 0 R i x‖ + g x ^ 2 * ‖covGrad L 0 hS i x‖ := hn'
      _ ≤ L.vol * ‖d x‖ + M^2*B := by
        apply add_le_add_right
        exact mul_le_mul (pow_le_pow_left₀ hgp.le hgM 2) hxB (norm_nonneg _) (sq_nonneg M)
  have hmeas := (Lp.memLp (covGrad L 0 hg i)).aestronglyMeasurable
  refine ⟨hf.mono' hmeas hdom, ?_⟩
  have hle : lpNorm (covGrad L 0 hg i : Cell → ℂ) 6 μcell ≤ lpNorm F 6 μcell := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae_real hmeas hdom)
  apply hle.trans
  dsimp only [F]
  rw [lpNorm_const_smul]
  change ‖A‖ * _ ≤ _
  rw [Real.norm_of_nonneg hA, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ hA
  apply (lpNorm_add_le hf₁ (by norm_num)).trans
  rw [lpNorm_const_smul, lpNorm_norm (Lp.memLp d).aestronglyMeasurable, lpNorm_const' (by norm_num) (by norm_num)]
  change ‖L.vol‖ * _ + _ ≤ _
  simp only [Real.norm_of_nonneg hV, Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg M) hB)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hn hV) _

end ThermalCrystals.Quotient
