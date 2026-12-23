module

public import ThermalCrystals.ForceBalanceMultiplierLp
public import ThermalCrystals.ForceBalanceFejerSymbol
public import ThermalCrystals.GibbsForceModes

/-! # The `L³` bound of the Fejér means

The Fourier coefficients of `Δρ + 4 V ρ` at nonzero frequencies are those of the divergence of a
force density in `L^{3/2}`. Hence the Fejér means of `Δρ + 4 V ρ` are bounded in `L³`, uniformly
in the order. -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal
namespace ThermalCrystals.ForceBalance
open Interacting
local notation "Mode" => Fin 3 → ℤ
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- The Fejér mean of the inverse derivative of a function in `L^{3/2}` is bounded in `L³`. -/
theorem fejer_inverse_derivative_three (L : Lattice) (i : Fin 3) (k : ℕ)
    {f : Cell → ℂ} (hf : MemLp f p₀ μcell) :
    MemLp (inverseDerivativeSum (fejerBox k) (fejerInverseSymbol L i k) f) 3 μcell ∧
      lpNorm (inverseDerivativeSum (fejerBox k) (fejerInverseSymbol L i k) f) 3 μcell ≤
        (fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)) *
        lpNorm f p₀ μcell :=
  inverseDerivativeSum_three L i (fejerBox k) (fejerInverseSymbol L i k) (fejerBox_neg k)
    (fun n _ => fejerInverseSymbol_neg L i k n) (fun _ hn => fejerInverseSymbol_bound L i hn) hf

/-- If the Fourier coefficients at nonzero frequencies are those of the divergence of `F`, then
the `L³` norms of the Fejér means are bounded by the coefficient at frequency zero and the
`L^{3/2}` norm of `F`. -/
theorem remainderMean_force_bound (L : Lattice) (V d : Cell → ℝ) (F : Fin 3 → Cell → ℂ)
    (hF : ∀ i, MemLp (F i) p₀ μcell) (modes : ∀ n : Mode, n ≠ 0 →
      (L.lapSymbol n : ℂ) * forceMode L V d n =
        ∑ i : Fin 3, (I * (L.momentum 0 n i:ℂ)) * coeff (F i) n) (k : ℕ) :
    eLpNorm (remainderMean L V d k) 3 μcell ≤ ENNReal.ofReal
      (‖forceMode L V d 0‖ +
        (fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)) *
          ∑ i, lpNorm (F i) p₀ μcell) := by
  let C := fourier_h1_lpNorm_six.choose * Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹)
  let Z := forceMode L V d 0
  let G i := inverseDerivativeSum (fejerBox k) (fejerInverseSymbol L i k) (F i)
  have bound i := fejer_inverse_derivative_three L i k (hF i)
  have source (n : Mode) : forceMode L V d n = (if n=0 then Z else 0) +
      ∑ i : Fin 3, inverseDerivativeSymbol L i n * coeff (F i) n := by
    by_cases hn : n = 0
    · subst n
      have hzero : L.momentum 0 0 = 0 := by ext; simp [Lattice.momentum,Matrix.mulVec,dotProduct]
      simp [inverseDerivativeSymbol,hzero,Z]
    rw [ite_eq_right hn,zero_add]
    have hs : (L.lapSymbol n : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      intro hz
      have gap := BottomLower.kinetic_gap L hn
      unfold Lattice.lapSymbol at hz
      have kin : L.kin 0 n = 0 := by linarith
      rw [kin,mul_zero] at gap
      linarith
    apply mul_left_cancel₀ hs
    rw [modes n hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold inverseDerivativeSymbol
    field_simp
  have inc : (0:Mode) ∈ fejerBox k := by simp [fejerBox,Fintype.mem_piFinset]
  let U : Cell → ℂ := (fun _ => Z) + ∑ i, G i
  have eq (x : Cell) : remainderMean L V d k x = (U x).re := by
    apply congrArg Complex.re
    change (∑ n ∈ fejerBox k, (fejerWeight k n : ℂ) * forceMode L V d n * UnitAddTorus.mFourier n x) =
      Z + (∑ i, G i) x
    let term (n : Mode) (i : Fin 3) := fejerInverseSymbol L i k n * coeff (F i) n * UnitAddTorus.mFourier n x
    have sumTerm (n : Mode) : (fejerWeight k n : ℂ) * forceMode L V d n * UnitAddTorus.mFourier n x =
        (if n=0 then Z else 0) + ∑ i, term n i := by
      rw [source n]
      simp only [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
      apply congrArg₂ (·+·)
      · by_cases hz : n = 0
        · subst n
          simp [fejerWeight,UnitAddTorus.mFourier_zero]
        · simp [hz]
      · apply Finset.sum_congr rfl
        intro i _
        simp only [term,fejerInverseSymbol,mul_assoc]
    rw [Finset.sum_congr rfl (fun n _ => sumTerm n),Finset.sum_add_distrib,
      Finset.sum_comm (s:=fejerBox k) (t:=Finset.univ)]
    rw [Finset.sum_eq_single_of_mem (f:=fun n : Mode => if n=0 then Z else 0) 0 inc
      (fun n _ hn => by simp [hn])]
    simp only [ite_true, Finset.sum_apply]
    rfl
  have hZ : MemLp (fun _ : Cell => Z) 3 μcell := memLp_const _
  have hU : MemLp U 3 μcell := hZ.add (memLp_finsetSum' _ fun i _ => (bound i).1)
  have ur : eLpNorm (remainderMean L V d k) 3 μcell ≤ eLpNorm U 3 μcell := by
    apply eLpNorm_mono
    · rw [funext eq]
      exact Complex.continuous_re.comp_aestronglyMeasurable hU.aestronglyMeasurable
    intro x
    rw [eq,Real.norm_eq_abs]
    exact abs_re_le_norm _
  apply ur.trans
  rw [← ofReal_lpNorm hU]
  apply ENNReal.ofReal_le_ofReal
  apply (lpNorm_add_le hZ (g:=∑ i, G i) (by norm_num)).trans
  rw [lpNorm_const' (by norm_num) (by norm_num),Finset.mul_sum]
  simp only [Measure.real, measure_univ,ENNReal.toReal_one,Real.one_rpow,mul_one]
  exact add_le_add_right ((lpNorm_sum_le (fun i _ => (bound i).1) (by norm_num)).trans
    (Finset.sum_le_sum fun i _ => (bound i).2)) _

end ThermalCrystals.ForceBalance
