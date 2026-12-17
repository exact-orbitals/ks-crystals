import ThermalCrystals.NearbyWeakResolvent
import ThermalCrystals.NearbyGroundForm
import ThermalCrystals.NearbyResolvent
import ThermalCrystals.FourierShiftedForm
import ThermalCrystals.PassageAllMomentum

/-! Extension of the differential ground transform by continuity in the physical Fourier H¹ norm. -/
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient
open ThermalCrystals.Passage ThermalCrystals.Uniqueness ThermalCrystals.GridMinimizer
local notation "H" => Lp ℂ 2 μcell
local notation "J" => h1Synthesis

theorem nearby_gradient_coordinates (L : Lattice) (κ : Fin 3 → ℝ) (i : Fin 3) :
    ∃ D : FourierH1 →L[ℂ] H, ∀ u, D u = covGrad L κ (h1Synthesis_memH1 u) i := by
  let K := 4 * Real.pi ^ 2 * (∑ j, ∑ l, |L.A⁻¹ l j| ^ 2) * (1 + ∑ l, (κ l)^2)
  let w (n : Fin 3 → ℤ) := (1:ℝ)+∑ l, (n l : ℝ)^2
  let b (n : Fin 3 → ℤ) := (I * (L.momentum κ n i : ℂ)) * ((Real.sqrt (w n))⁻¹ : ℂ)
  let T (n : Fin 3 → ℤ) : ℂ →L[ℂ] ℂ := b n • ContinuousLinearMap.id ℂ ℂ
  have hw n : 0 < w n := by dsimp [w]; positivity
  have hK : 0 ≤ 2*K := by dsimp [K]; positivity
  have hb n : ‖T n‖ ≤ Real.sqrt (2*K) := by
    have hk := kin_le_weight L κ n
    have hc := Finset.single_le_sum (s := Finset.univ) (f := fun l => (L.momentum κ n l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    change (1/2:ℝ)*(∑ j, (L.momentum κ n j)^2) ≤ K*w n at hk
    have hh : (L.momentum κ n i)^2 ≤ (2*K)*w n := by linarith
    have hs := Real.sqrt_pos.mpr (hw n)
    simp only [T,b,norm_smul,ContinuousLinearMap.norm_id, mul_one,norm_mul,norm_I,one_mul,
      norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.le]
    rw [←div_eq_mul_inv,div_le_iff₀ hs]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hK,Real.sq_sqrt (hw n).le]
    exact hh
  let B : HilbertBasis (Fin 3 → ℤ) ℂ H := UnitAddTorus.mFourierBasis (d := Fin 3)
  let F := lp.mapCLM 2 T (Real.sqrt_nonneg _) hb
  have hF (u : FourierH1) (n) : F u n = b n*u n := rfl
  have hsynth (z : FourierH1) (n) : coeff (B.repr.symm z : H) n = z n :=
    (coeff_coeFn_eq_repr (B.repr.symm z) n).trans (congrArg (fun a : FourierH1 => a n) (B.repr.apply_symm_apply z))
  refine ⟨B.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp F,fun u => ?_⟩
  symm
  apply covGrad_eq_of_coeff
  intro n
  calc
    _ = F u n := hsynth (F u) n
    _ = _ := by rw [hF,coeff_h1Synthesis]; dsimp only [b,w]; ring

def nearby_trunc (u : FourierH1) (s : Finset (Fin 3 → ℤ)) : FourierH1 :=
  ∑ n ∈ s, lp.single 2 n (u n)

theorem nearby_trunc_bounded (u : FourierH1) (s : Finset (Fin 3 → ℤ)) :
    MemLp (J (nearby_trunc u s) : Cell → ℂ) ∞ μcell := by
  classical
  let a (n) := coeff (J u : H) n
  let p (x : Cell) := ∑ n ∈ s, a n * UnitAddTorus.mFourier n x
  have hm := (memH1_fourier_sum s a).1
  have he : J (nearby_trunc u s) = cellToLp (f := p) hm := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    apply lp.ext
    funext n
    rw [←coeff_coeFn_eq_repr,←coeff_eq_repr hm]
    change coeff (J (nearby_trunc u s) : H) n = coeff (fun x => ∑ k ∈ s, a k*UnitAddTorus.mFourier k x) n
    rw [coeff_fourier_sum,coeff_h1Synthesis]
    simp only [nearby_trunc,lp.coeFn_sum,Finset.sum_apply,lp.single_apply,
      Pi.single_apply,a,coeff_h1Synthesis]
    split_ifs <;> simp_all
  have hc : Continuous p := continuous_finsetSum _ fun n _ => continuous_const.mul (UnitAddTorus.mFourier n).continuous
  rw [he]
  exact (hc.memLp_top_of_hasCompactSupport (.of_compactSpace _) μcell).ae_eq hm.coeFn_toLp.symm

theorem nearby_ground_inner (g : Cell → ℝ) (hg : MemLp (fun x => (g x : ℂ)) ∞ μcell) (x y : H) :
    inner ℂ (groundMul _ hg x) (groundMul _ hg y) =
      ∫ t, (g t : ℂ)^2 * (conj (x t) * y t) ∂μcell := by
  rw [←inner2_coeLp]
  apply integral_congr_ae
  filter_upwards [groundMul_ae _ hg x,groundMul_ae _ hg y] with t hx hy
  rw [hx,hy,map_mul,Complex.conj_ofReal]
  ring

end ThermalCrystals.Quotient
