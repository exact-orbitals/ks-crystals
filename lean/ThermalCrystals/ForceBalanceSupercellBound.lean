module

public import ThermalCrystals.ForceBalanceElementaryBounds
public import ThermalCrystals.ForceBalanceModeEquation
public import ThermalCrystals.ForceBalanceFejerEstimate
public import ThermalCrystals.ForceBalanceNuclearSubtraction
public import ThermalCrystals.QuotientProducts
public import ThermalCrystals.FourierCoefficients

/-! # The `L³` bound in a supercell -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal Topology
namespace ThermalCrystals.Interacting
open ForceBalance
local notation "Mode" => Fin 3 → ℤ
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

private theorem zero_mode_bound (L : Lattice) {V d : Cell → ℝ} {U : ℝ} (hV : MemLp V 2 μcell)
    (hd : MemLp d ∞ μcell) (cap : ∀ᵐ x ∂μcell, |d x| ≤ U) :
    ‖forceMode L V d 0‖ ≤ 4*U*∫ x, |V x| ∂μcell := by
  have h : forceMode L V d 0 = (nuclearMean L V d:ℂ) := by
    simp [forceMode,coeff,nuclearMean_eq_haar,UnitAddTorus.mFourier_zero,integral_complex_ofReal,
      Lattice.lapSymbol,Lattice.kin,Lattice.momentum,Matrix.mulVec,dotProduct]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      (integral_complex_ofReal (f:=fun x => 4*V x*d x) (μ:=μcell))
  simpa only [h,Complex.norm_real] using nuclearMean_bound L hd cap hV

/-- Suppose that at nonzero frequencies the gradient of `Δρ + 4 V ρ` is four times the sum of the
stress term `S`, the electron–electron force `E` and the nuclear force `N`. Then the Fejér means
of `Δρ + 4 V ρ` are bounded in `L³` by the bound of the density, the `L¹` norm of `V` and the
`L^{3/2}` norms of the three terms. -/
theorem remainderMean_supercell_bound (L : Lattice) {V d : Cell → ℝ} {U H : ℝ}
    (hV : MemLp V 2 μcell) (hd : MemLp d ∞ μcell) (cap : ∀ᵐ x ∂μcell, |d x| ≤ U)
    (S E N : Fin 3 → Cell → ℂ)
    (hs : ∀ j, MemLp (S j) p₀ μcell) (he : ∀ j, MemLp (E j) p₀ μcell)
    (hn : ∀ j, MemLp (N j) p₀ μcell)
    (budget : (∑ j, (lpNorm (S j) p₀ μcell + lpNorm (E j) p₀ μcell + lpNorm (N j) p₀ μcell)) ≤ H)
    (mode : ∀ m : Mode, m ≠ 0 → ∀ j, (I*(L.momentum 0 m j:ℂ))*forceMode L V d m =
      4*(coeff (S j) m + coeff (E j) m + coeff (N j) m)) (k : ℕ) :
    eLpNorm (remainderMean L V d k) 3 μcell ≤ ENNReal.ofReal
      (4*U*(∫ x, |V x| ∂μcell) +
        (fourier_h1_lpNorm_six.choose*Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹))*(4*H)) := by
  let F (j : Fin 3) := (4:ℂ) • (S j + E j + N j)
  have p1 : 1 ≤ p₀ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hf (j) : MemLp (F j) p₀ μcell := (((hs j).add (he j)).add (hn j)).const_smul _
  have ident j m : coeff (F j) m = 4*(coeff (S j) m + coeff (E j) m + coeff (N j) m) := by
    have add := coeff_add_of_integrable (((hs j).add (he j)).integrable p1) ((hn j).integrable p1) m
    have first := coeff_add_of_integrable ((hs j).integrable p1) ((he j).integrable p1) m
    change coeff (F j) m = 4*(_+_+_)
    rw [←first]
    change coeff (F j) m = 4*(coeff (S j+E j) m + coeff (N j) m)
    rw [←add]
    unfold F coeff
    rw [←integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]; ring)
  have finite := remainderMean_force_bound L V d F hf (fun m hm => laplacian_remainder_divergence L V d F m
    (fun j => (mode m hm j).trans (ident j m).symm)) k
  apply finite.trans
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add (zero_mode_bound L hV hd cap)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg fourier_h1_lpNorm_six.choose_spec.1.le (Real.sqrt_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := lpNorm_add_le ((hs j).add (he j)) (g:=N j) p1
  have q := lpNorm_add_le (hs j) (g:=E j) p1
  rw [show F j = _ from rfl,lpNorm_const_smul]
  norm_num
  linarith

end ThermalCrystals.Interacting
