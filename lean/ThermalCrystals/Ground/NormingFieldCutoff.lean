module

public import ThermalCrystals.Ground.NormingExteriorBarrier
public import ThermalCrystals.CountCutoffFunctions

/-! # One smooth truncation for the count and all signed field components -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

variable {n m : ℕ} {S : Lattice}


/-- The sum of the squares of the spectator observables. -/
def normingJointSquare (f : Fin m → Rep n) : Rep n :=
  ⟨fun q => ∑ k, (f k q)^2,continuous_finsetSum _ fun k _ => (f k).continuous.pow 2⟩

/-- The Cartesian derivative rows of the joint squared amplitude. -/
def normingJointSquareDerivatives (f : Fin m → Rep n) (D : ∀ k, FirstDerivatives S (f k)) :
    FirstDerivatives S (normingJointSquare f) where
  d i j := ⟨fun q => 2 * ∑ k, f k q * (D k).d i j q,
    by fun_prop⟩
  first i j q t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => ((D k).first i j q t).pow 2)
    convert h using 1
    · funext x
      rfl
    · let z := WeightedDerivatives.displaceElectron S i j t q
      change 2 * (∑ k, f k z * (D k).d i j z) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      norm_num
      ring

/-- A smooth cutoff of the total squared observable amplitude. -/
def normingFieldCutoff (f : Fin m → Rep n) (K : ℝ) : Rep n :=
  ⟨fun q => upperCountCutoff (K^2) (normingJointSquare f q),
    Real.smoothTransition.continuous.comp (continuous_const.sub ((normingJointSquare f).continuous.div_const _))⟩

/-- The derivative rows of the smooth amplitude cutoff. -/
def normingFieldDerivatives (f : Fin m → Rep n) (D : ∀ k, FirstDerivatives S (f k)) (K : ℝ) :
    FirstDerivatives S (normingFieldCutoff f K) where
  d i j := ⟨fun q => deriv (upperCountCutoff (K^2)) (normingJointSquare f q) *
    (normingJointSquareDerivatives f D).d i j q,
    (((RadialCountCutoff.cap_smooth _).continuous_deriv (by simp)).comp (normingJointSquare f).continuous).mul
      ((normingJointSquareDerivatives f D).d i j).continuous⟩
  first i j q t := ((((RadialCountCutoff.cap_smooth _).differentiable (by simp)) _).hasDerivAt).comp t
    ((normingJointSquareDerivatives f D).first i j q t)

theorem normingFieldCutoff_range (f : Fin m → Rep n) (K : ℝ) (q : SectorConfig n) :
    0 ≤ normingFieldCutoff f K q ∧ normingFieldCutoff f K q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem normingFieldCutoff_mass_loss (f : Fin m → Rep n) {K : ℝ} (hK : 0 < K) (q : SectorConfig n) :
    1 - normingFieldCutoff f K q ≤ normingJointSquare f q / K^2 := by
  have pos : 0 ≤ normingJointSquare f q := by
    change 0 ≤ ∑ k, (f k q)^2
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  by_cases h : normingJointSquare f q ≤ K^2
  · change 1 - upperCountCutoff (K^2) _ ≤ _
    rw [upperCountCutoff_one (sq_pos_of_pos hK) h,sub_self]
    exact div_nonneg pos (sq_nonneg _)
  · have low := (normingFieldCutoff_range f K q).1
    exact (sub_le_self 1 low).trans ((one_le_div (sq_pos_of_pos hK)).mpr (le_of_not_ge h))


/-- The count is one of the coordinates and controls the total squared derivative
of the tuple. The gradient cost of its joint cap then decays as 1/K. -/
theorem normingFieldCutoff_cost :
    ∃ B ≥ (0:ℝ), ∀ {n m : ℕ} {S : Lattice} (f : Fin m → Rep n) (D : ∀ k, FirstDerivatives S (f k))
      (count : Fin m) {L K : ℝ}, 0 ≤ L → 0 < K → ∀ q : SectorConfig n,
      (∑ p : Fin n × Fin 3, ∑ k, ((D k).d p.1 p.2 q)^2) ≤ L * f count q →
      (∑ p : Fin n × Fin 3, ((normingFieldDerivatives f D K).d p.1 p.2 q)^2) ≤ B*L/K := by
  obtain ⟨C,hC,cap⟩ := upperCountCutoff_gradient_cost
  refine ⟨8*C,by positivity,?_⟩
  intro n m S f D count L K hL hK q grad
  let U := normingJointSquare f q
  let dU (p : Fin n × Fin 3) := (normingJointSquareDerivatives f D).d p.1 p.2 q
  change (∑ p, (deriv (upperCountCutoff (K^2)) U * dU p)^2) ≤ _
  by_cases active : U ∈ Icc (K^2) (2*K^2)
  · have sq : (f count q)^2 ≤ U := Finset.single_le_sum (f := fun k => (f k q)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ count)
    have ct : f count q ≤ 2*K := by nlinarith only [sq,active.2,hK]
    have pos : 0 ≤ U := by
      change 0 ≤ ∑ k, (f k q)^2
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
    have each (p : Fin n × Fin 3) : (dU p)^2 ≤ 4*U*(∑ k, ((D k).d p.1 p.2 q)^2) := by
      change (2*∑ k, f k q*(D k).d p.1 p.2 q)^2 ≤ _
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => f k q) (fun k => (D k).d p.1 p.2 q)
      change _ ≤ U * _ at cs
      nlinarith only [cs]
    have total : (∑ p, (dU p)^2) ≤ (8*L*K)*U := by
      calc _ ≤ ∑ p, 4*U*∑ k, ((D k).d p.1 p.2 q)^2 := Finset.sum_le_sum fun p _ => each p
           _ ≤ 4*U*(L*(2*K)) := by
             rw [← Finset.mul_sum]
             exact mul_le_mul_of_nonneg_left (grad.trans (mul_le_mul_of_nonneg_left ct hL)) (by positivity)
           _ = _ := by ring
    have h := cap dU (sq_pos_of_pos hK) (show 0 ≤ 8*L*K by positivity) total
    rw [indicator_of_mem active] at h
    convert h using 1
    field_simp
  · rw [upperCountCutoff_off (sq_pos_of_pos hK) active]
    simp only [zero_mul,zero_pow (by decide : 2≠0),Finset.sum_const_zero]
    positivity

end ThermalCrystals.Ground
