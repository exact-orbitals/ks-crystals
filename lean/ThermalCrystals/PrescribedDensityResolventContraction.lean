module

public import ThermalCrystals.QuotientCovGradient
public import ThermalCrystals.FourierShiftedForm
public import ThermalCrystals.SubcriticalFormDomain
public import ThermalCrystals.FreeResolventSmoothing
public import Mathlib.Topology.MetricSpace.Contracting

/-! The shifted fibre equation with a potential in `L²`, solved by a contraction from the free
resolvent. -/

@[expose] public noncomputable section
open MeasureTheory Filter Complex
open scoped NNReal ENNReal InnerProductSpace ComplexConjugate
namespace ThermalCrystals.ForwardRegularity
open Uniqueness
/-- `L²` of the cell. -/
abbrev Hilb := Lp ℂ 2 μcell
/-- `L∞` of the cell. -/
abbrev Bdd := Lp ℂ ∞ μcell

theorem free_solution (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {S : ℝ} (hS : 1 ≤ S) (x : Hilb) (y : Bdd)
    (hm : ∀ n, coeff y n = (((L.kin κ n+S)⁻¹:ℝ):ℂ)*coeff x n) :
    MemH1 (y:Cell→ℂ) ∧ ∀ ψ, MemH1 ψ →
      kinForm L κ y ψ + (S:ℂ)*inner2 y ψ = inner2 x ψ := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hy : MemH1 (y:Cell→ℂ) := by
    refine ⟨(Lp.memLp y).mono_exponent (by simp), ?_⟩
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (((parseval (Lp.memLp x)).summable).mul_left (7+c⁻¹))
    intro n
    let k := L.kin κ n
    have hk : 0 ≤ k := kin_nonneg L κ n
    have hw : (1+∑ j, (n j : ℝ)^2) ≤ 7 + c⁻¹*k := by
      apply (mul_le_mul_iff_right₀ hc).mp
      have h := kin_ge_of_mem_BZ L hκ n
      change c*(∑ j, (n j : ℝ)^2) - 6*c ≤ k at h
      rw [mul_add,mul_add, ← mul_assoc c, mul_inv_cancel₀ hc.ne', one_mul]
      linarith
    have hd : 1 ≤ (k+S)^2 := by nlinarith [sq_nonneg (k+S-1)]
    have hd' : k ≤ (k+S)^2 := by nlinarith [sq_nonneg (k+S-1)]
    have hq : (1+∑ j, (n j : ℝ)^2) ≤ (7+c⁻¹)*(k+S)^2 := by
      nlinarith only [hw, mul_le_mul_of_nonneg_left hd' (inv_nonneg.mpr hc.le), hd]
    rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    change _ * (((k+S)^2)⁻¹ * _) ≤ _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<k+S))).mpr hq
  refine ⟨hy,fun ψ hψ => ?_⟩
  have hs := (summable_kinForm L κ hy hψ).hasSum.add
    ((Quotient.hasSum_coeff_pair hy.1 hψ.1).mul_left (S:ℂ))
  apply hs.unique
  apply (Quotient.hasSum_coeff_pair (Lp.memLp x) hψ.1).congr_fun
  intro n
  have hpos : 0 < L.kin κ n + S := by linarith [kin_nonneg L κ n]
  change _ * (conj (coeff y n) * _) + _ * (conj (coeff y n) * _) = _
  rw [hm, map_mul, Complex.conj_ofReal]
  push_cast
  field_simp [show (L.kin κ n:ℂ)+(S:ℂ) ≠ 0 by exact_mod_cast hpos.ne']

/-- Multiplication by the potential, from `L∞` to `L²`. -/
def potMul {v : Cell → ℝ} (hv : MemLp v 2 μcell) : Bdd →L[ℂ] Hilb :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μcell 2 ∞ 2 (hv.ofReal.toLp (fun z => (v z : ℂ)))

theorem potMul_ae {v : Cell → ℝ} (hv : MemLp v 2 μcell) (y : Bdd) :
    (potMul hv y : Cell → ℂ) =ᵐ[μcell] fun z => (v z:ℂ)*y z := by
  let zc : Cell → ℂ := fun x => (v x:ℂ)
  have hc : MemLp zc 2 μcell := hv.ofReal
  let a := hc.toLp zc
  have hco : (a:Cell→ℂ) =ᵐ[μcell] zc := hc.coeFn_toLp
  unfold potMul
  rw [ContinuousLinearMap.holderL_apply_apply]
  apply ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) a y).trans
  filter_upwards [hco] with x hx
  change a x * y x = zc x * y x
  rw [hx]

/-- If `‖R‖ ‖V‖ ≤ 1/2`, the equation `y = R (g - V y)` has a solution with `‖y‖ ≤ 2 ‖R‖ ‖g‖`. -/
theorem fixedPoint_solution (R : Hilb →L[ℂ] Bdd) (V : Bdd →L[ℂ] Hilb)
    (h : ‖R‖*‖V‖ ≤ 1/2) (g : Hilb) :
    ∃ y : Bdd, R (g-V y)=y ∧ ‖y‖ ≤ 2*‖R‖*‖g‖ := by
  let F : Bdd → Bdd := fun y => R (g - V y)
  have hF : ContractingWith (1/2:ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    simp only [dist_eq_norm]
    change ‖R (g-V a)-R (g-V b)‖ ≤ (↑(1/2:ℝ≥0):ℝ)*‖a-b‖
    rw [←map_sub, show (g-V a)-(g-V b) = -(V (a-b)) by rw [map_sub]; abel,map_neg,norm_neg]
    calc
      _ ≤ ‖R‖*(‖V‖*‖a-b‖) := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg _))
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨_,hF.fixedPoint_isFixedPt,?_⟩
  have hh := hF.dist_fixedPoint_le 0
  simp only [dist_zero_left, F, map_zero, sub_zero, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] at hh
  change ‖ContractingWith.fixedPoint F hF‖ ≤ _ at hh
  norm_num at hh
  nlinarith [R.le_opNorm g]

/-- A bounded solution of the integral equation is a weak solution of the shifted fibre equation.
-/
theorem weak_of_fixedPoint (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {v : Cell → ℝ} (hv : MemLp v 2 μcell) {S : ℝ} (hS : 1 ≤ S)
    (R : Hilb →L[ℂ] Bdd)
    (hm : ∀ (x : Hilb) n, coeff (R x) n = (((L.kin κ n+S)⁻¹:ℝ):ℂ)*coeff x n)
    (g : Hilb) (y : Bdd) (hy : R (g-potMul hv y)=y) :
    FormDom v (y:Cell→ℂ) ∧ ∀ ψ, FormDom v ψ →
      form L v κ y ψ + (S:ℂ)*inner2 y ψ = inner2 g ψ := by
  let x := g-potMul hv y
  have hm' (n) := hm x n
  have heq : R x=y := hy
  simp only [heq] at hm'
  obtain ⟨hyH,hweak⟩ := free_solution L hκ hS x y hm'
  refine ⟨(formDom_iff_memH1_of_memLp_two hv).2 hyH, fun ψ hψ => ?_⟩
  have hh := hweak ψ hψ.1
  have hip : inner2 x ψ = inner2 g ψ - inner2 (potMul hv y) ψ := by
    simp only [SpectralLimit.inner2_coeLp_eq_integral _ hψ.1.1, x,inner_sub_left]
  have hp : inner2 (potMul hv y) ψ = ∫ z, (v z:ℂ)*(starRingEnd ℂ (y z)*ψ z) ∂μcell := by
    apply integral_congr_ae
    filter_upwards [potMul_ae hv y] with z hz
    rw [hz,map_mul,Complex.conj_ofReal,mul_assoc]
  rw [hip,hp] at hh
  unfold form
  linear_combination hh

theorem potMul_norm_le {v : Cell → ℝ} (hv : MemLp v 2 μcell) : ‖potMul hv‖ ≤ lpNorm v 2 μcell := by
  let A := (ContinuousLinearMap.mul ℂ ℂ).holderL μcell 2 ∞ 2
  let z := hv.ofReal.toLp (fun x => (v x:ℂ))
  have hA : ‖A‖ ≤ 1 := (ContinuousLinearMap.mul ℂ ℂ).norm_holderL_le.trans
    (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have hz : ‖z‖ = lpNorm v 2 μcell := by
    dsimp only [z]
    rw [← toReal_eLpNorm, Lp.norm_toLp]
    congr 1
    exact eLpNorm_congr_norm_ae hv.ofReal.aestronglyMeasurable hv.aestronglyMeasurable (.of_forall fun _ => Complex.norm_real _)
  calc
    ‖potMul hv‖ ≤ ‖A‖*‖z‖ := A.le_opNorm z
    _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    _ = _ := by rw [one_mul,hz]

end ThermalCrystals.ForwardRegularity
