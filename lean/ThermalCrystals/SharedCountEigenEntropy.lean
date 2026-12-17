import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Entropy readout for an eigenvector dominated by an exterior density

The quadratic-form comparison against the diagonal exterior operator yields
the reciprocal-moment bound by testing with finite inverse-weighted sums.
This avoids a logarithm of an unbounded inverse or a finite-rank cutoff on
the exterior. Zero occupations and an arbitrary Hilbert basis are allowed.
-/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary

private theorem spectral_surprisal {ι : Type*} {a : ℝ} (ha : 0<a) (b p : ι → ℝ)
    (hb : ∀ j, 0≤b j ∧ b j≤1) (hp : ∀ j, 0≤p j) (unit : HasSum p 1)
    (kernel : ∀ j, b j=0 → p j=0)
    (test : ∀ F : Finset ι, (∑ j ∈ F, p j/b j) ≤ 1/a) :
    Summable (fun j => p j*(-Real.log (b j))) ∧
      (∑' j, p j*(-Real.log (b j))) ≤ -Real.log a := by
  let s := fun j => p j*(-Real.log (b j))
  let t := fun j => p j/b j
  have ht j : 0≤t j := div_nonneg (hp j) (hb j).1
  have hs j : 0≤s j := mul_nonneg (hp j) (neg_nonneg.mpr (Real.log_nonpos (hb j).1 (hb j).2))
  have finiteT : Summable t := summable_of_sum_le ht test
  have finiteS : Summable s := by
    apply Summable.of_nonneg_of_le hs _ finiteT
    intro j
    by_cases zero : b j=0
    · simp [s,t,kernel j zero]
    have pos := (hb j).1.lt_of_ne' zero
    have logbd := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
    rw [Real.log_inv] at logbd
    dsimp only [s,t]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith only [logbd]) (hp j)
  refine ⟨finiteS,?_⟩
  have bound (j) : s j ≤ p j*(-Real.log a) + t j*a-p j := by
    by_cases zero : b j=0
    · simp [s,t,kernel j zero]
    have pos := (hb j).1.lt_of_ne' zero
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha pos)) (hp j)
    rw [Real.log_div ha.ne' zero] at h
    dsimp only [s,t]
    linarith only [show p j*(a/b j-1)=p j/b j*a-p j by ring,h]
  have totalT := Real.tsum_le_of_sum_le ht test
  have agg := finiteS.tsum_le_tsum bound
    (((unit.summable.mul_right _).add (finiteT.mul_right _)).sub unit.summable)
  rw [Summable.tsum_sub ((unit.summable.mul_right _).add (finiteT.mul_right _)) unit.summable,
    Summable.tsum_add (unit.summable.mul_right _) (finiteT.mul_right _),tsum_mul_right,tsum_mul_right,unit.tsum_eq] at agg
  have scaled := mul_le_mul_of_nonneg_right totalT ha.le
  rw [one_div,inv_mul_cancel₀ ha.ne'] at scaled
  linarith

/-- A normalized prepared eigenvector of eigenvalue `a` may be tested against
a diagonal exterior form in any product basis. Rank-one domination alone
bounds its expected exterior surprisal. The proof is independent of the
number of interior and exterior degrees of freedom. -/
theorem eigenvector_exterior_surprisal {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ι ℂ H) (v : H) (unit : ‖v‖=1) {a : ℝ} (ha : 0<a)
    (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1)
    (form : ∀ (F : Finset ι) (c : ι → ℂ),
      a*‖inner ℂ v (∑ j ∈ F, c j • e j)‖^2 ≤ ∑ j ∈ F, b j * ‖c j‖^2) :
    let p := fun i => ‖inner ℂ v (e i)‖^2
    Summable (fun i => p i*(-Real.log (b i))) ∧
      (∑' i, p i*(-Real.log (b i))) ≤ -Real.log a := by
  classical
  intro p
  have row : HasSum p 1 := by
    have h := Complex.reCLM.hasSum (e.hasSum_inner_mul_inner v v)
    convert h using 1
    · funext j
      simp only [Complex.reCLM_apply,p]
      rw [← inner_conj_symm (𝕜:=ℂ) (e j) v,Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    · simp [Complex.reCLM_apply,inner_self_eq_norm_sq_to_K,unit]
  have kernel (i) (h0 : b i=0) : p i=0 := by
    have h := form {i} (fun _ => 1)
    simp [h0] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h ha) (sq_nonneg _)
  apply spectral_surprisal ha b p hb (fun _ => sq_nonneg _) row kernel
  intro F
  let c := fun j => conj (inner ℂ v (e j))/(b j:ℂ)
  let s := ∑ j ∈ F, p j/b j
  have data := form F c
  have test : inner ℂ v (∑ j ∈ F, c j • e j) = (s:ℂ) := by
    rw [inner_sum]
    simp only [s,Complex.ofReal_sum,Complex.ofReal_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right]
    simp only [c,p]
    rw [div_mul_eq_mul_div,mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have energy : (∑ j ∈ F, b j*‖c j‖^2) = s := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [c,p,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb j).1]
    by_cases zero : b j=0
    · simp [zero]
    field_simp
  rw [test,energy,Complex.norm_real,Real.norm_eq_abs,sq_abs] at data
  have nn : 0 ≤ s := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hb i).1
  change s ≤ 1/a
  rw [le_div_iff₀ ha]
  by_cases zero : s=0
  · simp [zero]
  have positive : 0<s := nn.lt_of_ne' zero
  exact (le_of_mul_le_mul_right (show s*a*s ≤ 1*s by linarith only [show s*a*s=a*s^2 by ring,data]) positive)

/-- Positivity of the actual prepared operator bounds each of its
occupied normalized eigenvectors as a quadratic form. -/
theorem positive_eigenvector_form_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H →L[ℂ] H) (pos : Q.IsPositive) (v : H) (hv : ‖v‖=1) {a : ℝ}
    (eigen : Q v = (a:ℂ) • v) (x : H) :
    a*‖inner ℂ v x‖^2 ≤ (inner ℂ x (Q x)).re := by
  let c := inner ℂ v x
  let y := x-c • v
  have self : inner ℂ v v = 1 := by simp [inner_self_eq_norm_sq_to_K,hv]
  have orth : inner ℂ v y=0 := by simp only [y,inner_sub_right,inner_smul_right,self,mul_one,c,sub_self]
  have off : inner ℂ v (Q y)=0 := by
    calc
      _ = inner ℂ (Q v) y := (pos.isSymmetric v y).symm
      _ = 0 := by rw [eigen,inner_smul_left,orth,mul_zero]
  have off' : inner ℂ y v=0 := by rw [←inner_conj_symm (𝕜:=ℂ) y v,orth,map_zero]
  have decomp : c • v + y = x := by simp [y]
  have quad : inner ℂ x (Q x) = (a*‖c‖^2:ℝ) + inner ℂ y (Q y) := by
    conv_lhs => rw [←decomp]
    simp only [map_add,map_smul,eigen,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      self,off,off',mul_zero,add_zero,zero_add,mul_one]
    rw [show c*((a:ℂ)*conj c) = (a:ℂ)*(c*conj c) by ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  rw [quad,Complex.add_re,Complex.ofReal_re]
  exact le_add_of_nonneg_right (pos.re_inner_nonneg_right y)

open scoped ENNReal

end ThermalCrystals.PhysicalBoundary
