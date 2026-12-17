import ThermalCrystals.LatticeSums
import ThermalCrystals.Rellich
import ThermalCrystals.Smooth
import ThermalCrystals.Laplacian

/-! Quantitative Hölder continuity of a prescribed cell density at the H² threshold.
All Fourier coefficients and L² norms below use the normalized Haar cell. -/

open MeasureTheory Set Metric Real Complex
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Quotient

private abbrev Mode := Fin 3 → ℤ
private def weight (L : Lattice) (n : Mode) : ℝ := 1 + L.kin 0 n

private theorem weight_one (L : Lattice) (n : Mode) : 1 ≤ weight L n := by
  unfold weight; linarith [kin_nonneg L 0 n]

private theorem mode_coord (L : Lattice) (n : Mode) (i : Fin 3) :
    |(n i : ℝ)| ≤ √(6+(kinCoercConst L)⁻¹) * √(weight L n) := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hBZ : (0 : Fin 3 → ℝ) ∈ BZ := fun i _ => by simp
  have hk := kin_ge_of_mem_BZ L hBZ n
  have hi : (n i : ℝ)^2 ≤ ∑ j, (n j : ℝ)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
  have hs : (n i : ℝ)^2 ≤ 6 + (L.kin 0 n) / c := by
    have hh : (n i : ℝ)^2 - 6 ≤ L.kin 0 n / c := by
      apply (le_div_iff₀ hc).2
      change c * (∑ j : Fin 3, (n j : ℝ)^2) - 6*c ≤ L.kin 0 n at hk
      nlinarith [mul_le_mul_of_nonneg_left hi hc.le]
    linarith
  have hh : (n i : ℝ)^2 ≤ (6+c⁻¹) * weight L n := by
    unfold weight; rw [div_eq_mul_inv] at hs
    nlinarith [kin_nonneg L 0 n, inv_nonneg.mpr hc.le]
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (show 0 ≤ 6+c⁻¹ by positivity), c] using Real.sqrt_le_sqrt hh

private theorem character_add (n : Mode) (x y : Cell) :
    UnitAddTorus.mFourier n (x+y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp [UnitAddTorus.mFourier, fourier_apply, AddCircle.toCircle_add,
    Finset.prod_mul_distrib]

private theorem character_lipschitz (L : Lattice) (n : Mode) (x y : Cell) :
    ‖UnitAddTorus.mFourier n x - UnitAddTorus.mFourier n y‖ ≤
      (6*Real.pi*√(6+(kinCoercConst L)⁻¹)) * (√(weight L n)*dist x y) := by
  let t := fun i : Fin 3 => ((AddCircle.equivIco 1 (-(1/2)) ((x-y) i)).1 : ℝ)
  have ht (i : Fin 3) : (t i : UnitAddCircle) = (x-y) i := AddCircle.coe_equivIco
  have htB (i : Fin 3) : |t i| ≤ dist x y := by
    have h0 := (AddCircle.equivIco 1 (-(1/2)) ((x-y) i)).2
    have hh : |t i| ≤ |(1:ℝ)|/2 := by
      rw [abs_one, abs_le]; exact ⟨h0.1, by have hh : t i < -(1/2:ℝ)+1 := h0.2; linarith⟩
    rw [← (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr hh, ht, dist_eq_norm]
    exact norm_le_pi_norm (x-y) i
  have hxy : x-y = fun i => (t i : UnitAddCircle) := funext fun i => (ht i).symm
  let s := 2*Real.pi*∑ i, (n i : ℝ)*t i
  have he : UnitAddTorus.mFourier n (x-y) = Complex.exp (Complex.I * (s : ℂ)) := by
    rw [hxy]
    change (∏ i, fourier (n i) (t i : UnitAddCircle)) = _
    simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum]
    congr 1
    dsimp [s]
    push_cast
    simp_rw [Fin.sum_univ_three]
    ring
  have hd : ‖UnitAddTorus.mFourier n x - UnitAddTorus.mFourier n y‖ =
      ‖Complex.exp (Complex.I*(s:ℂ)) - 1‖ := by
    have eq := character_add n (x-y) y
    rw [sub_add_cancel, he] at eq
    rw [eq, ← sub_one_mul, norm_mul, norm_mFourier_apply, mul_one]
  rw [hd]
  have hi (i : Fin 3) : |(n i : ℝ)*t i| ≤
      (√(6+(kinCoercConst L)⁻¹)*√(weight L n))*dist x y := by
    rw [abs_mul]; exact mul_le_mul (mode_coord L n i) (htB i) (abs_nonneg _) (by positivity)
  calc
    _ ≤ |s| := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2*Real.pi*|∑ i, (n i : ℝ)*t i| := by dsimp only [s]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    _ ≤ 2*Real.pi* ∑ i, |(n i : ℝ)*t i| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 2*Real.pi* ∑ _i : Fin 3, (√(6+(kinCoercConst L)⁻¹)*√(weight L n))*dist x y := by
      gcongr with i; exact hi i
    _ = _ := by simp; ring

private def characterConstant (L : Lattice) : ℝ := 2+6*Real.pi*√(6+(kinCoercConst L)⁻¹)

private theorem character_holder (L : Lattice) (n : Mode) (x y : Cell) :
    ‖UnitAddTorus.mFourier n x - UnitAddTorus.mFourier n y‖ ≤
      characterConstant L * (weight L n)^(1/8:ℝ) * (dist x y)^(1/4:ℝ) := by
  let z := √(weight L n)*dist x y
  let K := 6*Real.pi*√(6+(kinCoercConst L)⁻¹)
  have hW : 0 < weight L n := lt_of_lt_of_le zero_lt_one (weight_one L n)
  have hz : 0 ≤ z := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have he : z^(1/4 : ℝ) = (weight L n)^(1/8:ℝ) * (dist x y)^(1/4:ℝ) := by
    dsimp only [z]
    rw [Real.mul_rpow (Real.sqrt_nonneg _) dist_nonneg, Real.sqrt_eq_rpow, ← Real.rpow_mul hW.le]
    norm_num
  suffices H : ‖UnitAddTorus.mFourier n x - UnitAddTorus.mFourier n y‖ ≤ (2+K)*z^(1/4:ℝ) by
    simpa only [he, ← mul_assoc, K, characterConstant] using H
  by_cases h : z ≤ 1
  · have hsmall : z ≤ z^(1/4:ℝ) := by
      rcases eq_or_lt_of_le hz with hh | hh
      · rw [← hh]; positivity
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh h (by norm_num : (1/4:ℝ) ≤ 1)
    exact (character_lipschitz L n x y).trans (mul_le_mul (by linarith : K ≤ 2+K) hsmall hz (by linarith))
  · have hpow := Real.one_le_rpow (le_of_not_ge h) (by norm_num : 0 ≤ (1/4:ℝ))
    have hbound := norm_sub_le (UnitAddTorus.mFourier n x) (UnitAddTorus.mFourier n y)
    simp only [norm_mFourier_apply] at hbound
    exact hbound.trans (by nlinarith [mul_nonneg hK (Real.rpow_nonneg hz (1/4))])

private def realCoeff (f : Cell → ℝ) (n : Mode) := coeff (fun x => (f x : ℂ)) n

private theorem weighted_majorant (L : Lattice) {ρ g : Cell → ℝ} (h : IsLaplacian L ρ g)
    (n : Mode) :
    weight L n ^ (1/8:ℝ) * ‖realCoeff ρ n‖ ≤
      ‖realCoeff ρ n‖^2 + ‖realCoeff g n‖^2 + weight L n^(-(7/4):ℝ) := by
  let w := weight L n
  let a := ‖realCoeff ρ n‖
  let b := ‖realCoeff g n‖
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (weight_one L n)
  have hb : b = (2 * L.kin 0 n) * a := by
    change ‖coeff _ n‖ = _ * ‖coeff _ n‖
    rw [h.2.2 n, norm_mul, Complex.norm_real, Real.norm_eq_abs, Lattice.lapSymbol,
      abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) (kin_nonneg L 0 n))]
  have ha : w*a = a+b/2 := by dsimp only [w, weight]; rw [hb]; ring
  have hs : (w*a)^2 ≤ 2*a^2+2*b^2 := by
    rw [ha]; nlinarith [sq_nonneg (a-b/2), sq_nonneg b]
  have he : w * w^(-7/8:ℝ) = w^(1/8:ℝ) := by
    calc
      _ = w^(1:ℝ)*w^(-7/8:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hw]; norm_num
  have he2 : (w^(-7/8:ℝ))^2 = w^(-(7/4):ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  change w^(1/8:ℝ) * a ≤ a^2 + b^2 + _
  have hY : (w*a)*w^(-7/8:ℝ) ≤ a^2+b^2+(w^(-7/8:ℝ))^2 := by
    nlinarith only [hs, sq_nonneg (w*a-w^(-7/8:ℝ)), sq_nonneg (w^(-7/8:ℝ))]
  rwa [mul_right_comm w a _, he, he2] at hY

private def tailConstant (L : Lattice) := ∑' n : Mode, weight L n ^ (-(7/4):ℝ)

private theorem weighted_bound (L : Lattice) {ρ g : Cell → ℝ} (h : IsLaplacian L ρ g)
    (hρ : MemLp ρ 2 μcell) (hg : MemLp g 2 μcell) :
    Summable (fun n => weight L n ^ (1/8:ℝ) * ‖realCoeff ρ n‖) ∧
    (∑' n, weight L n ^ (1/8:ℝ) * ‖realCoeff ρ n‖) ≤
      (∫ x, ‖(ρ x : ℂ)‖^2 ∂μcell) + (∫ x, ‖(g x : ℂ)‖^2 ∂μcell) + tailConstant L := by
  obtain ⟨_, ht⟩ := tsum_rpow_kin_le L (s := 7/4) (by norm_num)
  have hBZ : (0 : Fin 3 → ℝ) ∈ BZ := fun i _ => by simp
  have htS : Summable (fun n => weight L n ^ (-(7/4):ℝ)) := (ht 0 hBZ).1
  have hp := parseval hρ.ofReal
  have hq := parseval hg.ofReal
  have hmajor := (hp.add hq).add htS.hasSum
  have hS := Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.rpow_nonneg
    ((weight_one L n).trans' zero_le_one) (1/8)) (norm_nonneg (realCoeff ρ n)))
    (weighted_majorant L h) hmajor.summable
  exact ⟨hS, (hS.tsum_le_tsum (weighted_majorant L h) hmajor.summable).trans_eq hmajor.tsum_eq⟩

private theorem integral_norm_sq (f : Cell → ℝ) (hf : MemLp f 2 μcell) :
    (∫ x, ‖(f x : ℂ)‖^2 ∂μcell) = (eLpNorm f 2 μcell).toReal^2 := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx => ?_)
  simp only
  rw [hx, real_inner_self_eq_norm_sq, Complex.norm_real]

private theorem holder_integrals (L : Lattice) {ρ g : Cell → ℝ} (h : IsLaplacian L ρ g)
    (hρ : MemLp ρ 2 μcell) (hg : MemLp g 2 μcell) (hc : Continuous ρ) (x y : Cell) :
    |ρ x-ρ y| ≤ (characterConstant L * ((eLpNorm ρ 2 μcell).toReal^2 +
      (eLpNorm g 2 μcell).toReal^2 + tailConstant L)) * (dist x y)^(1/4:ℝ) := by
  obtain ⟨hw, hW⟩ := weighted_bound L h hρ hg
  rw [integral_norm_sq ρ hρ, integral_norm_sq g hg] at hW
  let F : C(Cell, ℂ) := ⟨fun z => (ρ z : ℂ), Complex.continuous_ofReal.comp hc⟩
  have hCF : Summable (UnitAddTorus.mFourierCoeff F) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg (realCoeff ρ n)) (fun n =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (weight_one L n) (by norm_num))) hw
  let a := fun n : Mode => realCoeff ρ n *
    (UnitAddTorus.mFourier n x - UnitAddTorus.mFourier n y)
  have hxy : HasSum a ((ρ x:ℂ)-(ρ y:ℂ)) := by
    have hx := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hCF x
    have hy := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hCF y
    exact (hx.sub hy).congr_fun fun n => by change _ * (_ - _) = _; rw [mul_sub]; rfl
  let C := characterConstant L * (dist x y)^(1/4:ℝ)
  have hC : 0 ≤ C := by dsimp only [C,characterConstant]; positivity
  have hz (n : Mode) : ‖a n‖ ≤ (weight L n ^ (1/8:ℝ) * ‖realCoeff ρ n‖) * C := by
    dsimp only [a]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (character_holder L n x y) (norm_nonneg _)).trans_eq
      (by dsimp only [C]; ring)
  have hS := Summable.of_nonneg_of_le (fun n => norm_nonneg (a n)) hz (hw.mul_right C)
  calc
    |ρ x-ρ y| = ‖(ρ x:ℂ)-(ρ y:ℂ)‖ := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑' n, a n‖ := by rw [hxy.tsum_eq]
    _ ≤ ∑' n, ‖a n‖ := norm_tsum_le_tsum_norm hS
    _ ≤ _ := hS.tsum_le_tsum hz (hw.mul_right C)
    _ = _ := tsum_mul_right
    _ ≤ _ := (mul_le_mul_of_nonneg_right hW hC).trans_eq (by dsimp only [C]; ring)

/-- A single constant works for every prescribed continuous density and every distributional
Laplacian on the fixed lattice with the indicated normalized-cell L² bounds. The estimate
holds at every pair of points of the actual continuous target. -/
theorem prescribedDensity_holder_uniform_of_continuous (L : Lattice) (M K : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {ρ g : Cell → ℝ}, Continuous ρ → IsLaplacian L ρ g →
      eLpNorm ρ 2 μcell ≤ ENNReal.ofReal M → eLpNorm g 2 μcell ≤ ENNReal.ofReal K →
      ∀ x y, |ρ x - ρ y| ≤ C * dist x y ^ (1/4:ℝ) := by
  let A := characterConstant L
  have hA : 0 ≤ A := by dsimp only [A,characterConstant]; positivity
  have hT : 0 ≤ tailConstant L := tsum_nonneg fun n => Real.rpow_nonneg
    ((weight_one L n).trans' zero_le_one) _
  refine ⟨A * (|M|^2 + |K|^2 + tailConstant L), mul_nonneg hA (by positivity), ?_⟩
  intro ρ g hs h hM hK x y
  have hρ : MemLp ρ 2 μcell := hM.trans_lt ENNReal.ofReal_lt_top
  have hg : MemLp g 2 μcell := hK.trans_lt ENNReal.ofReal_lt_top
  have bound {p : ℝ≥0∞} {r : ℝ} (hr : p ≤ ENNReal.ofReal r) : p.toReal ≤ |r| := by
    rw [← ENNReal.toReal_ofReal (abs_nonneg r)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hr.trans (ENNReal.ofReal_le_ofReal (le_abs_self r)))
  apply (holder_integrals L h hρ hg hs x y).trans
  gcongr
  · exact bound hM
  · exact bound hK


/-- The common data of the mesh node, for every Laplacian exponent at least two.
Only this corollary uses the pointwise target bounds and normalized-cell probability. -/
theorem prescribedDensity_holder_of_mesh_bounds_of_continuous (L : Lattice) (M K : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ {p m : ℝ} {ρ g : Cell → ℝ}, 2 ≤ p → 0 ≤ m →
      Continuous ρ → IsLaplacian L ρ g → (∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M) →
      eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ x y, |ρ x - ρ y| ≤ C * dist x y ^ (1/4:ℝ) := by
  obtain ⟨C,hC,H⟩ := prescribedDensity_holder_uniform_of_continuous L M K
  refine ⟨C,hC,?_⟩
  intro p m ρ g hp hm hs h hb hg
  apply H hs h
  · have hb' : ∀ᵐ x ∂μcell, ‖ρ x‖ ≤ M := Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hm.trans (hb x).1)]; exact (hb x).2
    simpa using eLpNorm_le_of_ae_bound (p := 2) h.1.aestronglyMeasurable hb'
  · exact (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast
      (show ENNReal.ofReal 2 ≤ ENNReal.ofReal p from ENNReal.ofReal_le_ofReal hp))).trans hg

end ThermalCrystals.Quotient
