import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedTransport
import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientBounds

/-! Identify the local weak derivative of the angular tail behind the
fixed spectator multiplier. Only the wider radial gate is evaluated
on the support of the test. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 μ

/-- An actual axis derivative on the two output balls, after the fixed
spectator operator. The x exceptional set is independent of the test. -/
def PhysicalTailDerivative (T : K →L[ℂ] K) (R r : ℝ) (j : Fin 3)
    (u v : Lp H 2 μ) : Prop :=
  ∀ᵐ x ∂μ, x ∈ ball (0:Phys) R → ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ ball (0:Phys) r →
    (∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • T (u x y)) =
      -∫ y, φ y • T (v x y)

section radial

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem tail_comp_read (A : V →L[ℂ] V) (u : Lp V 2 μ) (k : ℕ) :
    ⇑(angularTail k (A.compLp u)) =ᵐ[μ] fun x => A (angularTail k u x) := by
  rw [angularTail_compLp k A u]
  exact A.coeFn_compLp (angularTail k u)

private theorem tail_on_core (v : Lp V 2 μ) (k : ℕ) (χ : ℝ → ℝ)
    (R : ℝ) (core : ∀ r ≤ R, χ r = 1) :
    ∀ᵐ x ∂μ, x ∈ ball (0:Phys) R →
      localizedTail k v (ContinuousLinearMap.id ℂ V) χ x = angularTail k v x := by
  let I := ContinuousLinearMap.id ℂ V
  filter_upwards [I.coeFn_compLp (angularTail k v)] with x hx inside
  have eq : (χ ‖x‖ : ℂ) = 1 := by
    rw [core _ (mem_ball_zero_iff.mp inside).le, Complex.ofReal_one]
  change (χ ‖x‖ : ℂ) • I.compLp (angularTail k v) x = angularTail k v x
  rw [eq, one_smul]
  exact hx

private theorem tail_plateau (A : V →L[ℂ] V) (u z : Lp V 2 μ)
    (k : ℕ) (χ ψ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (nest : ∀ r, ψ r * χ r = χ r) (R : ℝ) (core : ∀ r ≤ R, χ r = 1)
    (read : ∀ᵐ x ∂μ, z x = ψ ‖x‖ • A (u x)) :
    ∀ᵐ x ∂μ, x ∈ ball (0:Phys) R → angularTail k z x = A (angularTail k u x) := by
  have same : ∀ᵐ x ∂μ, χ ‖x‖ • z x = χ ‖x‖ • (A.compLp u) x := by
    filter_upwards [read, A.coeFn_compLp u] with x hz ha
    have peel : χ ‖x‖ • (ψ ‖x‖ • A (u x)) = χ ‖x‖ • A (u x) := by
      rw [smul_smul, mul_comm, nest]
    exact (congrArg (fun v : V => χ ‖x‖ • v) hz).trans
      (peel.trans (congrArg (fun v : V => χ ‖x‖ • v) ha.symm))
  have agree := physical_localized_tail_agree k (ContinuousLinearMap.id ℂ V) χ meas unit
    (u := z) (v := A.compLp u) same
  filter_upwards [agree, tail_on_core z k χ R core, tail_on_core (A.compLp u) k χ R core,
    tail_comp_read A u k] with x h hl hr ha hx
  exact (hl hx).symm.trans (h.trans ((hr hx).trans ha))

end radial

private theorem tail_test_map (T : K →L[ℂ] K) (u : H)
    {f : Phys → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    (∫ y, f y • T (u y)) = T (∫ y, f y • u y) := by
  have hi := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hf hc
  rw [← T.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [T.map_smul_of_tower]

private theorem tail_test_axis (T B W : K →L[ℂ] K)
    (cancel : ∀ a, T (B (W a)) = T a) (r : ℝ) (j : Fin 3) (u z d : H)
    (read : ∀ᵐ y ∂μ, y ∈ ball (0:Phys) r → z y = W (u y))
    (φ : Phys → ℝ) (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ)
    (inside : tsupport φ ⊆ ball (0:Phys) r)
    (weak : (∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • z y) = -∫ y, φ y • d y) :
    (∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • T (u y)) =
      -∫ y, φ y • T (B.compLp d y) := by
  let e : Phys := EuclideanSpace.single j 1
  let f := fun y => fderiv ℝ φ y e
  have hf : Continuous f := (sm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : HasCompactSupport f := cp.fderiv_apply ℝ e
  let P := T.comp B
  calc
    _ = ∫ y, f y • P (z y) := by
      apply integral_congr_ae
      filter_upwards [read] with y hy
      change f y • T (u y) = f y • T (B (z y))
      by_cases h : y ∈ tsupport φ
      · rw [hy (inside h), cancel]
      · have zero : f y = 0 := by
          simp only [f, fderiv_of_notMem_tsupport ℝ h, ContinuousLinearMap.zero_apply]
        rw [zero, zero_smul, zero_smul]
    _ = P (∫ y, f y • z y) := tail_test_map P z hf hc
    _ = -(P (∫ y, φ y • d y)) := by
      change P (∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • z y) = _
      rw [weak, map_neg]
    _ = -(∫ y, φ y • P (d y)) := congrArg Neg.neg (tail_test_map P d sm.continuous cp).symm
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [B.coeFn_compLp d] with y hy
      change φ y • T (B (d y)) = φ y • T (B.compLp d y)
      rw [hy]

private theorem tail_axis_of_reads (T B W : K →L[ℂ] K)
    (cancel : ∀ a, T (B (W a)) = T a) (A : H →L[ℂ] H)
    (R r : ℝ) (gate : ∀ v, ∀ᵐ y ∂μ, y ∈ ball (0:Phys) r → A v y = W (v y))
    (u z d out : Lp H 2 μ) (j : Fin 3)
    (read : ∀ᵐ x ∂μ, x ∈ ball (0:Phys) R → z x = A (u x))
    (weak : HasSliceAxisDerivative j z d)
    (target : ∀ᵐ x ∂μ, out x = B.compLp (d x)) :
    PhysicalTailDerivative T R r j u out := by
  unfold PhysicalTailDerivative
  unfold HasSliceAxisDerivative at weak
  filter_upwards [read, weak, target] with x eq grad hd hx φ sm cp inside
  have localRead : ∀ᵐ y ∂μ, y ∈ ball (0:Phys) r → z x y = W (u x y) := by
    filter_upwards [gate (u x)] with y hy iy
    exact (congrArg (fun v : H => v y) (eq hx)).trans (hy iy)
  have rhs := congrArg (fun v : H => -(∫ y, φ y • T (v y))) hd
  exact (tail_test_axis T B W cancel r j (u x) (z x) (d x) localRead φ sm cp inside
    (grad φ sm cp)).trans rhs.symm

theorem physical_local_tail_derivative (T B W : K →L[ℂ] K)
    (cancel : ∀ a, T (B (W a)) = T a) (A : H →L[ℂ] H)
    (R r : ℝ) (gate : ∀ v, ∀ᵐ y ∂μ, y ∈ ball (0:Phys) r → A v y = W (v y))
    (χ ψ : ℝ → ℝ) (meas : Measurable χ) (unit : ∀ a, |χ a| ≤ 1)
    (nest : ∀ a, ψ a * χ a = χ a) (core : ∀ a ≤ R, χ a = 1)
    (u z d : Lp H 2 μ) (j : Fin 3) (k : ℕ)
    (read : ∀ᵐ x ∂μ, z x = ψ ‖x‖ • A (u x))
    (weak : HasSliceAxisDerivative j (angularTail k z) (angularTail k d)) :
    PhysicalTailDerivative T R r j (angularTail k u)
      (angularTail k ((B.compLpL 2 μ).compLp d)) := by
  exact tail_axis_of_reads T B W cancel A R r gate
    (angularTail k u) (angularTail k z) (angularTail k d) (angularTail k ((B.compLpL 2 μ).compLp d))
    j (tail_plateau A u z k χ ψ meas unit nest R core read) weak
    (tail_comp_read (B.compLpL 2 μ) d k)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
