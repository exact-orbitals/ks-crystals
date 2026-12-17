import ThermalCrystals.GridPositiveEnergyDensity

/-! Cubic integrability of the positive spectral energy density from the
actual third occupied moment on a bounded-density grid. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientThermal
variable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
local notation "J" => Fin 3 → Fin G

/-- A positive weighted cubic moment controls its first moment pointwise.
The estimate is the tangent inequality for the cubic at t≥0. -/
private theorem weighted_cubic_tangent (w e : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (he : ∀ n, 0 ≤ e n) (h₀ : Summable w) (h₃ : Summable fun n => w n * (e n)^3)
    {t : ℝ} (ht : 0 ≤ t) :
    3*t^2*(∑' n, w n*e n) ≤ 2*t^3*(∑' n,w n) + ∑' n, w n*(e n)^3 := by
  have h₁ : Summable fun n => w n*e n := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hw n) (he n)) (fun n => by
      rw [← mul_one_add]
      exact mul_le_mul_of_nonneg_left (by
        by_cases h : e n ≤ 1
        · linarith [pow_nonneg (he n) 3]
        · nlinarith [mul_nonneg (sq_nonneg (e n)) (sub_nonneg.mpr (le_of_not_ge h)),
            mul_nonneg (he n) (sub_nonneg.mpr (le_of_not_ge h))]) (hw n)) (h₀.add h₃)
  have h := (h₁.mul_left (3*t^2)).tsum_le_tsum (fun n => show
    (3*t^2)*(w n*e n) ≤ 2*t^3*w n + w n*e n^3 by
      nlinarith only [mul_nonneg (hw n) (mul_nonneg (sq_nonneg (e n-t)) (show 0≤e n+2*t by linarith [he n]))])
    ((h₀.mul_left (2*t^3)).add h₃)
  rwa [tsum_mul_left,Summable.tsum_add (h₀.mul_left _) h₃,tsum_mul_left] at h

theorem positiveEnergyDensity_cubic_integral (R : GridFDRep L β μ v ρ G) {M : ℝ} (hM : 0 < M)
    (hub : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (hs : ∀ j, Summable fun i => fd β μ (energy R j i)*(max (energy R j i) 0)^3) :
    Integrable (fun x => positiveEnergyDensity R x ^ 3) μcell ∧
      (∫ x, positiveEnergyDensity R x ^ 3 ∂μcell) ≤
        (L.vol*M)^2 * moment R (fun j i => (max (energy R j i) 0)^3) := by
  let a := ((G:ℝ)^3)⁻¹
  let B := L.vol*M
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hB : 0 < B := mul_pos (vol_pos L) hM
  let W (j : J) (n : ℕ) (x : Cell) := fd β μ (energy R j n)*‖(R.E (gridPoint G j)).φ n x‖^2
  let E (j : J) (n : ℕ) := max (energy R j n) 0
  let b (k : ℕ) (x : Cell) := a * ∑ j : J, ∑' n, W j n x*(E j n)^k
  have hw j n x : 0 ≤ W j n x := mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)
  have he j n : 0 ≤ E j n := le_max_right _ _
  have hi (j : J) (n k : ℕ) : Integrable (fun x => W j n x*(E j n)^k) μcell :=
    ((((R.E (gridPoint G j)).memL2 n).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _).mul_const _
  have hit j n : (∫ x, W j n x*(E j n)^3 ∂μcell) = fd β μ (energy R j n)*(E j n)^3 := by
    simp [W,integral_mul_const,integral_const_mul,MeasurableEigen.integral_orbital_norm_sq]
  have hh j := MeasurableEigen.nonnegative_series (fun n => hi j n 3)
    (fun n x => mul_nonneg (hw j n x) (pow_nonneg (he j n) _)) ((hs j).congr fun n => (hit j n).symm)
  have hb_int : Integrable (b 3) μcell := (integrable_finsetSum _ fun j _ => (hh j).2.1).const_mul a
  have hcalc : (∫ x, b 3 x ∂μcell) = moment R (fun j n => (E j n)^3) := by
    rw [show (∫ x, b 3 x ∂μcell) = a*∑ j : J, ∫ x, ∑' n, W j n x*(E j n)^3 ∂μcell by
      rw [← integral_finsetSum _ (fun j _ => (hh j).2.1),← integral_const_mul]]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (hh j).2.2.tsum_eq.symm.trans (tsum_congr (hit j))
  have hb_eq : b 1 = positiveEnergyDensity R := by
    funext x
    simp only [b,a,W,E,positiveEnergyDensity,pow_one,mul_right_comm]
  have hb_m : AEStronglyMeasurable (b 1) μcell := (Finset.aestronglyMeasurable_fun_sum _
    fun j _ => AEStronglyMeasurable.tsum fun n => (hi j n 1).aestronglyMeasurable).const_mul a
  have hb_pos x : 0 ≤ b 1 x := mul_nonneg ha (Finset.sum_nonneg fun j _ =>
    tsum_nonneg fun n => mul_nonneg (hw j n x) (pow_nonneg (he j n) _))
  have hpoint : ∀ᵐ x ∂μcell, (b 1 x)^3 ≤ B^2*b 3 x := by
    filter_upwards [R.density,hub,ae_all_iff.mpr (fun j => (hh j).1)] with x hd hu h3
    let t := b 1 x / B
    have ht := div_nonneg (hb_pos x) hB.le
    have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      weighted_cubic_tangent (fun n => W j n x) (E j) (fun n => hw j n x) (he j) (R.summable j x) (h3 j) ht)) ha
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at h
    have hz : a*∑ j : J, ∑' n, W j n x ≤ B := hd.symm.le.trans (mul_le_mul_of_nonneg_left hu (vol_pos L).le)
    have htB : 3*t^2*b 1 x ≤ 2*t^3*B+b 3 x := by
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*t^3)) (le_refl (b 3 x)))
      simp only [b,pow_one]; dsimp only [t] at h ⊢; linarith only [h]
    calc
      _ = B^2*(3*t^2*b 1 x-2*t^3*B) := by dsimp only [t]; field_simp [hB.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [htB]) (sq_nonneg _)
  have hi₃ := (hb_int.const_mul (B^2)).mono' (hb_m.pow 3) (hpoint.mono fun x hx => by
    simpa only [Pi.pow_apply, Real.norm_of_nonneg (pow_nonneg (hb_pos x) 3)] using hx)
  have hle := integral_mono_ae hi₃ (hb_int.const_mul (B^2)) hpoint
  rw [integral_const_mul,hcalc] at hle
  rw [← hb_eq]
  exact ⟨hi₃,hle⟩


/-- Uniform norm bound for every real exponent up to three on the Haar probability cell.
The only moment is the third positive occupied moment of the same grid orbitals. -/
theorem positiveEnergyDensity_Lp_of_third_moment (R : GridFDRep L β μ v ρ G) {M C₃ r : ℝ}
    (hM : 0 < M) (hρ : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (hs : ∀ j, Summable fun i => fd β μ (energy R j i)*(max (energy R j i) 0)^3)
    (hC : moment R (fun j i => (max (energy R j i) 0)^3) ≤ C₃) (hr : r ≤ 3) :
    MemLp (positiveEnergyDensity R) (ENNReal.ofReal r) μcell ∧
    eLpNorm (positiveEnergyDensity R) (ENNReal.ofReal r) μcell ≤
      ENNReal.ofReal (((L.vol*M)^2*C₃)^(1/3 : ℝ)) := by
  let f := positiveEnergyDensity R
  have hf x : 0 ≤ f x := mul_nonneg (by positivity : 0 ≤ ((G:ℝ)^3)⁻¹)
    (Finset.sum_nonneg fun j _ => tsum_nonneg fun i =>
      mul_nonneg (mul_nonneg (fd_pos _ _ _).le (le_max_right _ _)) (sq_nonneg _))
  have hm : AEStronglyMeasurable f μcell := Finset.aestronglyMeasurable_fun_sum _
    (fun j _ => AEStronglyMeasurable.tsum fun i =>
      (((R.E (gridPoint G j)).memL2 i).aestronglyMeasurable.norm.pow 2).const_mul _) |>.const_mul _
  obtain ⟨hi, hb⟩ := positiveEnergyDensity_cubic_integral R hM hρ hs
  have h3 : MemLp f 3 μcell := by
    apply (integrable_norm_rpow_iff hm (by norm_num) (by simp)).mp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (hf _)] using hi
  have he : lpNorm f 3 μcell = (∫ x, f x ^ 3 ∂μcell) ^ (1/3 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (hf _), one_div]
  have hle : ENNReal.ofReal r ≤ 3 := by
    simpa using ENNReal.ofReal_le_ofReal hr
  refine ⟨h3.mono_exponent hle,(eLpNorm_le_eLpNorm_of_exponent_le hle).trans ?_⟩
  rw [← ofReal_lpNorm h3,he]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
    (integral_nonneg fun x => pow_nonneg (hf x) _) (hb.trans
      (mul_le_mul_of_nonneg_left hC (sq_nonneg _))) (by norm_num))

end ThermalCrystals.QuotientThermal
