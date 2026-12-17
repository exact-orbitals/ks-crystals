import ThermalCrystals.Uniqueness.GibbsL2Forms
import ThermalCrystals.FDUniformKineticLp

/-! Every fixed positive temperature controls polynomial occupation
moments uniformly on bounded real L² potentials and all physical fibres. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ForwardRegularity
open Passage FDSpectralTail

/-- At positive temperature every polynomial occupation-weighted absolute
energy moment is summable in the actual Bloch eigenbasis of any L² potential. -/
theorem fd_polynomial_moment {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {β : ℝ}
    (hβ : 0 < β) (μ : ℝ) (hv : MemLp v 2 μcell) (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) (n : ℕ) :
    Summable fun i => fd β μ (E.ε i)*(1+|E.ε i|)^n := by
  let t := β/2
  have ht : 0 < t := half_pos hβ
  obtain ⟨hs,_⟩ := (Uniqueness.GibbsFormBounds.of_memLp_two (L:=L) hv).occupation hκ E ht μ
  have hevent : ∀ᶠ i : ℕ in atTop, max 0 μ < E.ε i := by
    have he := hs.tendsto_atTop_zero.eventually_lt_const (fd_pos t μ (max 0 μ))
    exact he.mono fun i hi => (fd_strictAnti ht μ).lt_iff_gt.mp hi
  let C := (n.factorial : ℝ) / t^n
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoly (x : ℝ) (hx : 0 ≤ x) : (1+x)^n ≤ C*Real.exp (t*(1+x)) := by
    have h := Real.pow_div_factorial_le_exp (t*(1+x)) (mul_nonneg ht.le (by linarith : 0 ≤ 1+x)) n
    rw [div_le_iff₀ (by positivity),mul_pow] at h
    calc
      _ ≤ (Real.exp (t*(1+x)) * n.factorial) / t^n :=
        (le_div_iff₀ (pow_pos ht n)).mpr (by linarith only [h, mul_comm (t^n) ((1+x)^n)])
      _ = _ := by dsimp [C]; ring
  let A := 2*C*Real.exp (β*μ+t-t*μ)
  apply (hs.mul_left A).of_norm_bounded_eventually_nat
  filter_upwards [hevent] with i hi
  let x := E.ε i
  have hx : 0 ≤ x := (le_max_left 0 μ).trans hi.le
  have hμ : μ ≤ x := (le_max_right 0 μ).trans hi.le
  have hb (x : ℝ) (h : μ ≤ x) : Real.exp (-(t*(x-μ))) ≤ fd t μ x := by
    have h1 : 1 ≤ Real.exp (t*(x-μ)) := Real.one_le_exp (mul_nonneg ht.le (sub_nonneg.mpr h))
    rw [Real.exp_neg,fd,le_div_iff₀ (by positivity)]
    have hp := Real.exp_pos (t*(x-μ))
    rw [mul_add,inv_mul_cancel₀ hp.ne',mul_one]
    linarith [inv_le_one_of_one_le₀ h1]
  change ‖fd β μ x * (1+|x|)^n‖ ≤ A*fd t μ x
  rw [Real.norm_of_nonneg (mul_nonneg (fd_pos ..).le (by positivity)),abs_of_nonneg hx]
  calc
    _ ≤ (2*Real.exp (β*μ)*Real.exp (-(β*x))) * (C*Real.exp (t*(1+x))) :=
      mul_le_mul (fd_le_two_exp ..) (hpoly x hx) (by positivity) (by positivity)
    _ = A*Real.exp (-(t*(x-μ))) := by
      dsimp [A]
      simp only [mul_assoc]
      rw [show 2*(Real.exp (β*μ)*(Real.exp (-(β*x))*(C*Real.exp (t*(1+x))))) =
        2*C*(Real.exp (β*μ)*Real.exp (-(β*x))*Real.exp (t*(1+x))) by ring]
      rw [← Real.exp_add,← Real.exp_add,show 2*(C*(Real.exp (β*μ+t-t*μ)*Real.exp (-(t*(x-μ))))) =
        2*C*(Real.exp (β*μ+t-t*μ)*Real.exp (-(t*(x-μ)))) by ring,← Real.exp_add]
      congr 2
      dsimp [t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb x hμ) (by dsimp [A]; positivity)

private theorem weighted_exp_bound {β : ℝ} (hβ : 0 < β) (μ : ℝ) {S : ℝ} (hS : 0 ≤ S)
    (n : ℕ) : ∃ A ≥ (0:ℝ), ∀ x, -S ≤ x →
      fd β μ x*(1+|x|)^n ≤ A*Real.exp (-(β/2)*x) := by
  let t := β/2
  have ht : 0 < t := half_pos hβ
  let D := (n.factorial:ℝ)/t^n
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(2*Real.exp (β*μ))*D*Real.exp (t*(1+2*S)),by positivity,fun x hx => ?_⟩
  let y := 1+x+2*S
  have hy : 1+|x| ≤ y := by
    dsimp [y]
    have h := abs_le.mpr (show -(x+2*S) ≤ x ∧ x ≤ x+2*S by constructor <;> linarith)
    linarith only [h]
  have hy0 : 0 ≤ y := by linarith [abs_nonneg x]
  have hh := Real.pow_div_factorial_le_exp (t*y) (mul_nonneg ht.le hy0) n
  rw [div_le_iff₀ (by positivity),mul_pow] at hh
  have hpoly : (1+|x|)^n ≤ D*Real.exp (t*y) := by
    refine (pow_le_pow_left₀ (by positivity) hy n).trans ?_
    rw [show D*Real.exp (t*y) = (Real.exp (t*y)*n.factorial)/t^n by dsimp [D]; ring]
    exact (le_div_iff₀ (pow_pos ht n)).mpr (by linarith only [hh,mul_comm (t^n) (y^n)])
  calc
    _ ≤ (2*Real.exp (β*μ)*Real.exp (-(β*x)))*(D*Real.exp (t*y)) :=
      mul_le_mul (fd_le_two_exp ..) hpoly (by positivity) (by positivity)
    _ = _ := by
      rw [show -(β*x) = -t*x - t*x by dsimp [t]; ring,
        show t*y = t*x+t*(1+2*S) by dsimp [y]; ring,
        Real.exp_sub,Real.exp_add,show -(β/2)*x = -t*x by rfl]
      field_simp

/-- A uniform bound for polynomial occupation moments over an entire real L²
potential ball, including the low spectrum and every reduced quasi-momentum. -/
theorem fd_polynomial_moment_ball (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    ∃ C : ℝ, ∀ (v : Cell → ℝ) (_hv : MemLp v 2 μcell), lpNorm v 2 μcell ≤ W →
      ∀ κ : BZ, ∀ E : Eigenbasis L v κ.val, (∑' i, fd β μ (E.ε i)*(1+|E.ε i|)^n) ≤ C := by
  obtain ⟨S,hS,hshift⟩ := l2_ball_common_shift L hW
  obtain ⟨K,hK⟩ := kinForm_self_le L
  let D := |K|+1
  let a := (kinCoercConst L/2)/D
  have hD : 0 < D := by dsimp [D]; positivity
  have ha : 0 < a := div_pos (half_pos (kinCoercConst_pos L)) hD
  obtain ⟨M,hM⟩ := heat_trace_uniform L (half_pos hβ) ha S
  obtain ⟨A,hA,hscalar⟩ := weighted_exp_bound hβ μ hS.le n
  refine ⟨A*M,fun v hv hWv κ E => ?_⟩
  have hb (i : ℕ) : a*(kinForm L κ.val (E.φ i) (E.φ i)).re ≤ E.ε i+S := by
    let f := E.φ i
    have hs := hshift v hv hWv κ.val κ.property f (E.eigen i).1.1
    have he := (E.eigen i).2 f (E.eigen i).1
    change form L v κ.val f f = (E.ε i:ℂ)*inner2 f f at he
    have hone : inner2 f f = 1 := by simp [f,E.orthonormal]
    simp only [he,hone,mul_one,Complex.ofReal_re,Complex.one_re] at hs
    have hen : 0 ≤ cellEnergy f := tsum_nonneg fun _ => by positivity
    have hKD : K ≤ D := by dsimp [D]; linarith [le_abs_self K]
    calc
      _ ≤ a*(D*cellEnergy f) := mul_le_mul_of_nonneg_left
        ((hK κ.val κ.property f (E.eigen i).1.1).trans (mul_le_mul_of_nonneg_right hKD hen)) ha.le
      _ = kinCoercConst L/2*cellEnergy f := by rw [← mul_assoc,div_mul_cancel₀ _ hD.ne']
      _ ≤ _ := by linarith
  obtain ⟨hs,hbound⟩ := hM κ.property E hb
  have hlow (i : ℕ) : -S ≤ E.ε i := by
    linarith [hb i,mul_nonneg ha.le (kinForm_self_nonneg L κ.val (E.eigen i).1.1).2]
  exact ((fd_polynomial_moment hβ μ hv κ.property E n).tsum_le_tsum (fun i =>
    hscalar (E.ε i) (hlow i)) (hs.mul_left A)).trans
    ((tsum_mul_left (a:=A)).le.trans (mul_le_mul_of_nonneg_left hbound hA))

end ThermalCrystals.ForwardRegularity
