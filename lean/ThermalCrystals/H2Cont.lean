import ThermalCrystals.Rellich

/-!
# `H²` Fourier coefficients and continuous representatives on the cell

An inverse-quartic lattice sum and Cauchy–Schwarz turn the Fourier `H²` condition into
absolute summability of the coefficients.  The resulting Fourier series converges uniformly,
and the Fourier Laplacian supplies the `H²` bound for an `L²` function with `L²` Laplacian.
-/

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals

lemma summable_int_weight_neg_two_thirds :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
  have habs : Summable fun k : ℤ => |(k : ℝ)| ^ (-2 * (2 / 3) : ℝ) := by
    simpa only [neg_mul] using Real.summable_abs_int_rpow (b := 2 * (2 / 3)) (by norm_num)
  have hone : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq 0 1).summable
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _)
    (fun k => ?_) (habs.add hone)
  by_cases hk : k = 0
  · subst k
    simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, add_zero, one_rpow,
      ite_true]
    norm_num [Real.zero_rpow]
  · simp only [hk, ite_false, add_zero]
    have hsq : |(k : ℝ)| ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by rw [sq_abs]; linarith
    calc
      (1 + (k : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) ≤ (|(k : ℝ)| ^ 2) ^ (-(2 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
      _ = |(k : ℝ)| ^ (-2 * (2 / 3) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring

set_option maxHeartbeats 400000 in
private lemma summable_prod_int_weight_neg_two_thirds :
    Summable fun n : Fin 3 → ℤ =>
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
  let f : ℤ → ℝ := fun k => (1 + (k : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)
  have hf : Summable f := summable_int_weight_neg_two_thirds
  have hfn : ∀ k, 0 ≤ f k := fun _ => Real.rpow_nonneg (by positivity) _
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    hf.mul_of_nonneg hf hfn hfn
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * (f p.2.1 * f p.2.2) :=
    hf.mul_of_nonneg h23 hfn (fun p => mul_nonneg (hfn _) (hfn _))
  have hsum : Summable fun n : Fin 3 → ℤ => f (n 0) * (f (n 1) * (f (n 2))) :=
    (fin3IntEquivProd.summable_iff (f := fun p : ℤ × (ℤ × ℤ) =>
      f p.1 * (f p.2.1 * f p.2.2))).mpr h123
  refine hsum.congr fun n => ?_
  dsimp only [f]
  rw [Fin.prod_univ_three, mul_assoc]

private lemma summable_weight_inv_sq :
    Summable fun n : Fin 3 → ℤ => ((1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2)⁻¹ := by
  let S : (Fin 3 → ℤ) → ℝ := fun n => ∑ i, ((n i : ℝ)) ^ 2
  have hprod : ∀ n : Fin 3 → ℤ,
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ (1 + S n) ^ 3 := by
    intro n
    calc
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ ∏ _i : Fin 3, (1 + S n) := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          have hi : (n i : ℝ) ^ 2 ≤ S n :=
            Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
          linarith
      _ = (1 + S n) ^ 3 := by simp
  have hpow : ∀ n : Fin 3 → ℤ, (1 + S n) ^ (-2 : ℝ) ≤
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
    intro n
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    have heq : (1 + S n) ^ (-2 : ℝ) = ((1 + S n) ^ 3) ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hprod n) (by norm_num)
  have h := Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _)
    hpow summable_prod_int_weight_neg_two_thirds
  refine h.congr fun n => ?_
  dsimp only [S] at *
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num

/-- Weighted `H²` coefficients are absolutely summable in three dimensions. -/
theorem summable_abs_coeff {c : (Fin 3 → ℤ) → ℂ}
    (hc : Summable (fun n => (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖c n‖ ^ 2)) :
    Summable (fun n => ‖c n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((hc.add summable_weight_inv_sq).mul_left (1 / 2 : ℝ))
  let w : ℝ := 1 + ∑ i, ((n i : ℝ)) ^ 2
  have hw : 0 < w := by
    dsimp [w]
    positivity
  have hcancel : w * ‖c n‖ * w⁻¹ = ‖c n‖ := by
    field_simp
  have hsquare : w ^ 2 * ‖c n‖ ^ 2 + (w ^ 2)⁻¹ - 2 * ‖c n‖ =
      (w * ‖c n‖ - w⁻¹) ^ 2 := by
    rw [show (w ^ 2)⁻¹ = (w⁻¹) ^ 2 by simp [inv_pow]]
    nlinarith
  have hnonneg := sq_nonneg (w * ‖c n‖ - w⁻¹)
  change ‖c n‖ ≤ (1 / 2 : ℝ) * ((w ^ 2 * ‖c n‖ ^ 2) + (w ^ 2)⁻¹)
  nlinarith

/-- An absolutely summable Fourier series is continuous and has the prescribed coefficients. -/
theorem continuous_fourierSeries {c : (Fin 3 → ℤ) → ℂ} (hc : Summable (fun n => ‖c n‖)) :
    Continuous (fun θ => ∑' n, c n * UnitAddTorus.mFourier n θ) ∧
      ∀ n, coeff (fun θ => ∑' m, c m * UnitAddTorus.mFourier m θ) n = c n := by
  have hcC : Summable c := Summable.of_norm hc
  have hcont : Continuous (fun θ => ∑' n, c n * UnitAddTorus.mFourier n θ) := by
    refine continuous_tsum (fun n => continuous_const.mul (UnitAddTorus.mFourier n).continuous)
      hc (fun n θ => ?_)
    simp [norm_mFourier_apply]
  refine ⟨hcont, fun n => ?_⟩
  let F : (Fin 3 → ℤ) → Cell → ℂ := fun m θ =>
    UnitAddTorus.mFourier (-n) θ * (c m * UnitAddTorus.mFourier m θ)
  have hFint : ∀ m, Integrable (F m) μcell := by
    intro m
    exact (by fun_prop : Continuous (F m)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hFsum : Summable fun m => ∫ θ, ‖F m θ‖ ∂μcell := by
    simpa [F, norm_mFourier_apply] using hc
  have hInt : ∀ m, ∫ θ, F m θ ∂μcell = if n = m then c m else 0 := by
    intro m
    calc
      ∫ θ, F m θ ∂μcell = ∫ θ, c m *
          (UnitAddTorus.mFourier (-n) θ * UnitAddTorus.mFourier m θ) ∂μcell := by
        congr 1
        funext θ
        dsimp only [F]
        ring
      _ = c m * coeff (fun θ => UnitAddTorus.mFourier m θ) n := by
        unfold coeff
        rw [integral_const_mul]
      _ = if n = m then c m else 0 := by
        rw [coeff_mFourier]
        split_ifs with h
        · simp
        · simp
  change (∫ θ, UnitAddTorus.mFourier (-n) θ *
    (∑' m, c m * UnitAddTorus.mFourier m θ) ∂μcell) = c n
  rw [show (fun θ => UnitAddTorus.mFourier (-n) θ *
      (∑' m, c m * UnitAddTorus.mFourier m θ)) = (fun θ => ∑' m, F m θ) by
    funext θ
    rw [tsum_mul_left]]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  simp_rw [hInt]
  simp

/-- An `L²` function with `L²` Fourier Laplacian has a continuous representative. -/
theorem ae_eq_continuous_of_laplacian (L : Lattice) {ρ g : Cell → ℝ}
    (hρ : MemLp ρ 2 μcell) (hlap : IsLaplacian L ρ g) (hg : MemLp g 2 μcell) :
    ∃ ρc : Cell → ℂ, Continuous ρc ∧ (fun θ => (ρ θ : ℂ)) =ᵐ[μcell] ρc := by
  let c : (Fin 3 → ℤ) → ℂ := coeff (fun θ => (ρ θ : ℂ))
  let q : (Fin 3 → ℤ) → ℂ := coeff (fun θ => (g θ : ℂ))
  let S : (Fin 3 → ℤ) → ℝ := fun n => ∑ i, ((n i : ℝ)) ^ 2
  let w : (Fin 3 → ℤ) → ℝ := fun n => 1 + S n
  have hρC : MemLp (fun θ => (ρ θ : ℂ)) 2 μcell := hρ.ofReal
  have hgC : MemLp (fun θ => (g θ : ℂ)) 2 μcell := hg.ofReal
  have hρsum : Summable fun n => ‖c n‖ ^ 2 := (parseval hρC).summable
  have hgsum : Summable fun n => ‖q n‖ ^ 2 := (parseval hgC).summable
  have ha : 0 < kinCoercConst L := kinCoercConst_pos L
  have hκ : (0 : Fin 3 → ℝ) ∈ BZ := by
    intro i _
    simp
  have hq : ∀ n, ‖q n‖ ^ 2 = 4 * (L.kin 0 n) ^ 2 * ‖c n‖ ^ 2 := by
    intro n
    rw [show q n = (L.lapSymbol n : ℂ) * c n from hlap.2.2 n]
    rw [norm_mul]
    have hn : ‖(L.lapSymbol n : ℂ)‖ = |L.lapSymbol n| := by simp
    rw [hn, mul_pow, sq_abs]
    unfold Lattice.lapSymbol
    ring
  have hbound : ∀ n, w n ^ 2 * ‖c n‖ ^ 2 ≤
      (169 + 4 / (kinCoercConst L) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
    intro n
    have hS0 : 0 ≤ S n := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hk0 : 0 ≤ L.kin 0 n := by
      unfold Lattice.kin
      positivity
    have hcoerc := kin_ge_of_mem_BZ L hκ n
    change kinCoercConst L * S n - 6 * kinCoercConst L ≤ L.kin 0 n at hcoerc
    by_cases hS : S n ≤ 12
    · have hw_le : w n ^ 2 ≤ 169 := by
        dsimp only [w]
        nlinarith
      calc
        w n ^ 2 * ‖c n‖ ^ 2 ≤ 169 * ‖c n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
        _ ≤ 169 * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
          nlinarith [sq_nonneg ‖q n‖]
        _ ≤ (169 + 4 / (kinCoercConst L) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
          gcongr
          have : 0 ≤ 4 / (kinCoercConst L) ^ 2 := by positivity
          linarith
    · have hS12 : 12 < S n := lt_of_not_ge hS
      have hSa : 12 * kinCoercConst L < S n * kinCoercConst L :=
        mul_lt_mul_of_pos_right hS12 ha
      have hka : kinCoercConst L * S n / 2 ≤ L.kin 0 n := by
        nlinarith
      have hsq : (kinCoercConst L * S n / 2) ^ 2 ≤ (L.kin 0 n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hka 2
      have hq_lower : (kinCoercConst L) ^ 2 * S n ^ 2 * ‖c n‖ ^ 2 ≤ ‖q n‖ ^ 2 := by
        rw [hq n]
        nlinarith [mul_nonneg (sq_nonneg ‖c n‖) (sq_nonneg (kinCoercConst L * S n / 2))]
      have hwS : w n ^ 2 ≤ 4 * S n ^ 2 := by
        dsimp only [w]
        nlinarith
      calc
        w n ^ 2 * ‖c n‖ ^ 2 ≤ (4 * S n ^ 2) * ‖c n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwS (sq_nonneg _)
        _ ≤ (4 / (kinCoercConst L) ^ 2) * ‖q n‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
          nlinarith
        _ ≤ (4 / (kinCoercConst L) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
          gcongr
          nlinarith [sq_nonneg ‖c n‖]
        _ ≤ (169 + 4 / (kinCoercConst L) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
          gcongr
          have : 0 ≤ (169 : ℝ) := by norm_num
          linarith
  have hH2 : Summable fun n => (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖c n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((hgsum.add hρsum).mul_left (169 + 4 / (kinCoercConst L) ^ 2))
    exact hbound n
  obtain ⟨hcont, hcoeff⟩ := continuous_fourierSeries (summable_abs_coeff hH2)
  let F : Cell → ℂ := fun θ => ∑' n, c n * UnitAddTorus.mFourier n θ
  have hFtop : MemLp F ∞ μcell :=
    hcont.memLp_top_of_hasCompactSupport (.of_compactSpace _) μcell
  have hF2 : MemLp F 2 μcell := hFtop.mono_exponent le_top
  let R : Lp ℂ 2 μcell := hρC.toLp _
  let G : Lp ℂ 2 μcell := hF2.toLp F
  have hRG : R = G := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    rw [← coeff_coeFn_eq_repr R n, ← coeff_coeFn_eq_repr G n]
    calc
      coeff (R : Cell → ℂ) n = coeff (fun θ => (ρ θ : ℂ)) n :=
        coeff_congr_ae hρC.coeFn_toLp n
      _ = c n := rfl
      _ = coeff F n := (hcoeff n).symm
      _ = coeff (G : Cell → ℂ) n := coeff_congr_ae hF2.coeFn_toLp.symm n
  refine ⟨F, hcont, ?_⟩
  have hRGae : (R : Cell → ℂ) =ᵐ[μcell] (G : Cell → ℂ) := by rw [hRG]
  exact hρC.coeFn_toLp.symm.trans (hRGae.trans hF2.coeFn_toLp)

end ThermalCrystals
