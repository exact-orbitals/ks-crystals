import ThermalCrystals.Ground.CFinalGDGreenHessian

/-! Component estimates pass through the actual Hessian and gradient combination. -/
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
  (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
  (c R : Phys) (k : ℕ) (b : Fin (2*k+1)) (i : Fin 3)
local notation "Idx" => Fin (2*(k+1)+1)
local notation "V" => ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)

def approxNormingVector {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (v : Idx → F) : F :=
  ∑ j : Fin 3, (E.twoHolePairHessian g c R i j : ℂ) •
    ∑ a : Idx, (theoremJ_gradCoeff k a b j : ℂ) • v a

def approxNormingCost : ℝ :=
  ∑ j : Fin 3, |E.twoHolePairHessian g c R i j| *
    ∑ a : Idx, |theoremJ_gradCoeff k a b j|

/-- One coefficient bound holds for all sufficiently large cells and all
Green representatives. It is independent of the approximation scale. -/
theorem approxNormingCost_uniform (Λ : Lattice) (c R : Phys) (hne : c ≠ R)
    (k : ℕ) (b : Fin (2*k+1)) (i : Fin 3) :
    ∃ D > (0 : ℝ), ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) {M : NeutralMotif Λ}
      (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
      E.approxNormingCost g c R k b i ≤ D := by
  obtain ⟨A,hA,he⟩ := cfinalGD_pairHessian_limit Λ c R hne
  let C := fun B : Matrix (Fin 3) (Fin 3) ℝ =>
    ∑ j : Fin 3, |B i j| * ∑ a : Fin (2*(k+1)+1), |theoremJ_gradCoeff k a b j|
  have hc : Continuous C := continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).abs.mul continuous_const
  let H := cfinalGDHessian (fun z => ‖z‖⁻¹) (c - R)
  have ht : Tendsto (fun l => C (A l)) atTop (𝓝 (C H)) := hc.continuousAt.tendsto.comp hA
  have lt : C H < |C H| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨|C H| + 1, by positivity, ?_⟩
  filter_upwards [he,ht.eventually (ge_mem_nhds lt)] with l eq bound
  intro hl M E g
  simpa only [C,approxNormingCost,eq hl E g] using bound

private theorem approxBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {v : Idx → F} {B D : ℝ} (hd : E.approxNormingCost g c R k b i ≤ D)
    (hB : 0 ≤ B) (hv : ∀ a, ‖v a‖ ≤ B) :
    ‖E.approxNormingVector g c R k b i v‖ ≤ D*B := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hd hB))
  unfold approxNormingCost
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hv a) (abs_nonneg _)

private theorem map_approx {F J : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup J] [NormedSpace ℂ J]
    (L : F →L[ℂ] J) (v : Idx → F) :
    L (E.approxNormingVector g c R k b i v) =
      E.approxNormingVector g c R k b i (fun a => L (v a)) := by
  simp only [approxNormingVector,map_sum,map_smul]

/-- Use at P = J₈s, A = J₃₂s, ι = Q.evaluation and W the sum weight.
A common component budget B costs D*B for the whole finite sum. -/
theorem approxNormingVector_data (two : 2 ≤ M.q*l^3) (Z ζ s : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : F →L[ℂ] V) (P A W : V →L[ℂ] V) (v : Idx → V)
    {D B ε : ℝ} (hD : 0 < D) (hd : E.approxNormingCost g c R k b i ≤ D)
    (hB : 0 ≤ B) (hε : 0 < ε)
    (data : ∀ a, (∃ z, ι z = A (v a) ∧ ‖z‖ ≤ B) ∧ ‖P (v a)‖ ≤ B ∧
      ‖W (A (v a))‖ ≤ B)
    (close : ∀ a, ‖P (v a - E.twoHoleSecondTrace two c R Z ζ s (k+1) a 0)‖ ≤ (ε/8)/D) :
    let u := E.approxNormingVector g c R k b i v
    let w := E.twoHoleNormingVector two g c R Z ζ s k b i
    (∃ z, ι z = A u ∧ ‖z‖ ≤ D*B) ∧ ‖P u‖ ≤ D*B ∧ ‖W (A u)‖ ≤ D*B ∧
      ‖P (u-w)‖ ≤ ε/8 := by
  intro u w
  choose z hz hb using fun a => (data a).1
  refine ⟨⟨E.approxNormingVector g c R k b i z, ?_,
    E.approxBound g c R k b i hd hB hb⟩, ?_, ?_, ?_⟩
  · unfold u
    rw [map_approx,map_approx]
    simp only [hz]
  · unfold u
    rw [map_approx]
    exact E.approxBound g c R k b i hd hB (fun a => (data a).2.1)
  · unfold u
    rw [map_approx,map_approx]
    exact E.approxBound g c R k b i hd hB (fun a => (data a).2.2)
  · let V₀ := E.twoHoleSecondTrace two c R Z ζ s (k+1)
    have diff : u-w = E.approxNormingVector g c R k b i (fun a => v a - V₀ a 0) := by
      simp only [u,w,V₀,approxNormingVector,twoHoleNormingVector,twoHoleLeadingTrace,
        smul_sub,Finset.sum_sub_distrib]
    rw [diff,map_approx]
    exact (E.approxBound g c R k b i hd (by positivity : 0 ≤ (ε/8)/D) close).trans_eq
      (mul_div_cancel₀ _ hD.ne')

end GroundCell
end ThermalCrystals.Ground
