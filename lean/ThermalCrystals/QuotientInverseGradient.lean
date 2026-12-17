import ThermalCrystals.QuotientInverse
import ThermalCrystals.QuotientProducts
import ThermalCrystals.Uniqueness.Fourier

/-!
# Weak reciprocal and quotient derivatives on the normalized cell

Both terms in the derivative of the identity `g/g=1` are integrable by Hölder.
Their zero Fourier coefficients identify the weak derivative, including when g
has only a positive lower bound and no prescribed upper bound.
-/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Quotient

private theorem zero_momentum_split (L : Lattice) (n k : Fin 3 → ℤ) :
    L.momentum 0 n = L.momentum 0 k + L.momentum 0 (n-k) := by
  have h : (fun j => (n j : ℝ) + (0 : Fin 3 → ℝ) j) =
      (fun j => (k j : ℝ) + (0 : Fin 3 → ℝ) j) + (fun j => ((n-k) j : ℝ) + (0 : Fin 3 → ℝ) j) := by
    funext j
    simp
  unfold Lattice.momentum
  rw [h, Matrix.mulVec_add, smul_add]

/-- L² Fourier derivative witnesses for a positive cell field and its reciprocal
satisfy the reciprocal rule on the cell. -/
theorem inverse_gradient_of_coeff (L : Lattice) {g : Cell → ℝ}
    (hg : MemH1 (fun x => (g x : ℂ))) {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x)
    (i : Fin 3) (dG du : Lp ℂ 2 μcell)
    (hdG : ∀ n, coeff dG n = I * (L.momentum 0 n i : ℂ) * coeff (fun x => (g x:ℂ)) n)
    (hdu : ∀ n, coeff du n = I * (L.momentum 0 n i : ℂ) * coeff (fun x => (g x:ℂ)⁻¹) n) :
    (du : Cell → ℂ) =ᵐ[μcell] fun x => -(dG x) / (g x : ℂ)^2 := by
  let G : Cell → ℂ := fun x => (g x : ℂ)
  let u : Cell → ℂ := fun x => (G x)⁻¹
  have hu : MemH1 u := memH1_inv_of_floor hg hm hfloor
  let w := fun x => dG x * u x + G x * du x
  have hw : Integrable w μcell := by
    exact (((Lp.memLp dG).fun_mul (r := 1) hu.1).add
      (hg.1.fun_mul (r := 1) (Lp.memLp du))).integrable le_rfl
  have hone : (fun x => G x*u x) =ᵐ[μcell] fun x => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) x := by
    filter_upwards [hfloor] with x hx
    have hne : (g x : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hx).ne'
    simp [u,G,hne,UnitAddTorus.mFourier_zero]
  have hzero : w =ᵐ[μcell] 0 := by
    apply Uniqueness.ae_zero_of_coeff_zero hw
    intro n
    let a := fun k : Fin 3 → ℤ => I * (L.momentum 0 k i : ℂ)
    have hsplit (k l : Fin 3 → ℤ) : a k = a l + a (k-l) := by
      dsimp [a]
      rw [zero_momentum_split L k l]
      simp [mul_add]
    have he := coeff_mul_rule_L1 hg.1 hu.1 (Lp.memLp dG) (Lp.memLp du)
      hdG hdu hsplit n
    change coeff (fun x => dG x*u x + G x*du x) n = a n * coeff (fun x => G x*u x) n at he
    change coeff (fun x => dG x*u x + G x*du x) n = 0
    rw [he, coeff_congr_ae hone, coeff_mFourier]
    by_cases hn : n = 0
    · have h0 : a 0 = 0 := by
        have h := hsplit 0 0
        rw [sub_self] at h
        linear_combination -h
      simp [hn, h0]
    · simp [hn]
  filter_upwards [hzero,hfloor] with x hz hx
  change dG x * (g x : ℂ)⁻¹ + (g x : ℂ) * du x = 0 at hz
  have hne : (g x : ℂ) ≠ 0 := by exact_mod_cast (hm.trans_le hx).ne'
  field_simp [hne] at hz ⊢
  linear_combination hz

end ThermalCrystals.Quotient
