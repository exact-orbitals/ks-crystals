module

public import ThermalCrystals.ForceBalanceElementaryBounds
public import ThermalCrystals.GibbsForceModes
public import ThermalCrystals.GridCoefficientSeries
public import ThermalCrystals.GridTargetEnergy
public import ThermalCrystals.FoldedDensityWeights
public import ThermalCrystals.FourierCoefficients

/-! # Regularity of a density from its Fourier coefficients -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- If the sum of the squared Fourier coefficients of an integrable density with the squared
weights is at most `E`, then the density has a bounded continuous version and its Laplacian is in
`L²`, with bounds that depend only on `E` and the lattice. -/
theorem folded_density_synthesis (L : Lattice) :
    ∃ C > (0:ℝ), ∀ {d : Cell → ℝ} (_ : Integrable d μcell) {E : ℝ},
      let c n := coeff (fun x => (d x:ℂ)) n
      Summable (fun n => (modeWeight n*‖c n‖)^2) →
      (∑' n, (modeWeight n*‖c n‖)^2) ≤ E →
      ∃ (D : C(Cell,ℝ)) (g : Cell → ℝ), d =ᵐ[μcell] D ∧
        (∀ x, |D x| ≤ (E+(∑' k : Mode, ((modeWeight k)^2)⁻¹))/2) ∧
        IsLaplacian L d g ∧ MemLp g 2 μcell ∧ lpNorm g 2 μcell ≤ C*Real.sqrt E := by
  obtain ⟨B,en⟩ := kin_le L
  let C := 2*(|B|+1)
  have cp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,cp,?_⟩
  intro d hd E c hs he
  have hI := summable_weight_inv_sq
  have sumw : Summable fun n : Mode => ((modeWeight n)^2)⁻¹ := hI
  have hE : 0 ≤ E := (tsum_nonneg (fun n : Mode => sq_nonneg (modeWeight n*‖c n‖))).trans he
  have basic n : ‖c n‖ ≤ ((modeWeight n*‖c n‖)^2 + ((modeWeight n)^2)⁻¹)/2 := by
    let w := modeWeight n
    have hw : w ≠ 0 := (modeWeight_pos _).ne'
    change ‖c n‖ ≤ ((w*‖c n‖)^2 + (w^2)⁻¹)/2
    have id : w*‖c n‖*w⁻¹=‖c n‖ := by field_simp
    rw [←inv_pow]
    nlinarith [sq_nonneg (w*‖c n‖-w⁻¹)]
  have ac := Summable.of_nonneg_of_le (fun n => norm_nonneg (c n)) basic ((hs.add sumw).div_const 2)
  let F x := ∑' n, c n*UnitAddTorus.mFourier n x
  obtain ⟨cont,read⟩ := continuous_fourierSeries ac
  let D : C(Cell,ℝ) := ⟨fun x => (F x).re,Complex.continuous_re.comp cont⟩
  have hF : MemLp F 2 μcell := cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have both (n : Mode) : conj (c (-n)) = c n := by
    dsimp only [c]
    rw [GridMinimizer.coeff_real_neg,Complex.conj_conj]
  have same : d =ᵐ[μcell] D := by
    apply Hydrodynamic.eq_ae_of_mode hd (D.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    intro k
    change c k = coeff (fun x => ((F x).re:ℂ)) k
    rw [coeff_real_part hF, read k,read (-k),both]
    ring
  have bounded (x) : |D x| ≤ (E+(∑' k : Mode, ((modeWeight k)^2)⁻¹))/2 := by
    have ss : Summable fun n => ‖c n*UnitAddTorus.mFourier n x‖ := by
      simpa only [norm_mul,norm_mFourier_apply,mul_one] using ac
    calc
      |D x| ≤ ‖F x‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' n, ‖c n‖ := (norm_tsum_le_tsum_norm ss).trans_eq (by simp only [norm_mul,norm_mFourier_apply,mul_one])
      _ ≤ _ := (ac.tsum_le_tsum basic ((hs.add sumw).div_const 2)).trans (by
        rw [tsum_div_const,hs.tsum_add sumw]; linarith)
  let b (n : Mode) := (L.lapSymbol n:ℂ)*c n
  have blim n : ‖b n‖^2 ≤ C^2*(modeWeight n*‖c n‖)^2 := by
    have upper := en 0 n
    simp only [Pi.zero_apply,add_zero] at upper
    have nonneg := kin_nonneg L 0 n
    have freq : 0 ≤ ∑ i, (n i:ℝ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have symbol : |L.lapSymbol n| ≤ C*modeWeight n := by
      rw [Lattice.lapSymbol,abs_neg,abs_of_nonneg (mul_nonneg (by norm_num) nonneg)]
      dsimp only [C,modeWeight]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) freq, abs_nonneg B]
    have power := pow_le_pow_left₀ (abs_nonneg _) symbol 2
    simpa only [b,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_assoc] using
      mul_le_mul_of_nonneg_right power (sq_nonneg ‖c n‖)
  have sb := Summable.of_nonneg_of_le (fun n => sq_nonneg _) blim (hs.mul_left (C^2))
  let a : lp (fun _ : Mode => ℂ) 2 := ⟨b,(memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    (by simpa using sb)⟩
  let base : HilbertBasis Mode ℂ (Lp ℂ 2 μcell) := UnitAddTorus.mFourierBasis
  let G := base.repr.symm a
  have src n : coeff G n = b n := by
    rw [coeff_coeFn_eq_repr G n]
    change base.repr (base.repr.symm a) n = b n
    rw [LinearIsometryEquiv.apply_symm_apply]
  let g x := (G x).re
  have hg : MemLp g 2 μcell := Complex.reCLM.comp_memLp G
  refine ⟨D,g,same,bounded,⟨hd,hg.integrable (by norm_num),?_⟩,hg,?_⟩
  · intro n
    rw [show (fun x => (g x:ℂ)) = (fun x => ((G x).re:ℂ)) from rfl,
      coeff_real_part (Lp.memLp G),src,src]
    simp only [b,lapSymbol_neg,map_mul,Complex.conj_ofReal,both]
    dsimp only [c]
    ring
  · have av : ‖a‖^2 = ∑' n, ‖b n‖^2 := by simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) a
    have bound := sb.tsum_le_tsum blim (hs.mul_left (C^2))
    rw [tsum_mul_left,←av] at bound
    have pn : ‖a‖ ≤ C*Real.sqrt E := by
      apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (mul_nonneg cp.le (Real.sqrt_nonneg _))
      rw [mul_pow,Real.sq_sqrt hE]
      exact bound.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    apply le_trans _ pn
    rw [← toReal_eLpNorm,←base.repr.symm.norm_map a]
    change (eLpNorm g 2 μcell).toReal ≤ ‖G‖
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp G).ne (eLpNorm_mono hg.aestronglyMeasurable fun x => Complex.abs_re_le_norm (G x))

end ThermalCrystals.Interacting
