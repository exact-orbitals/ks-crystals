import ThermalCrystals.Ground.TheoremJProducer

/-! Compactness of scalar pairings with a receiver-dependent test. -/
noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- The test and the column can take values in a different space in each cell.
Their two moduli control the scalar pairing on the entire closed chart ball. -/
theorem moving_compact {d : ℕ} {L B : ℝ} {K : ℕ → Type}
    [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
    (hL : 0 < L) (hB : 0 ≤ B) (u : ∀ n, Phys → K n) (v : ∀ n, Chart d → K n)
    (hu : ∀ n, ∀ y ∈ closedBall (0 : Phys) L, ‖u n y‖ ≤ B)
    (hu' : ∀ n, ∀ y ∈ closedBall (0 : Phys) L, ∀ y' ∈ closedBall (0 : Phys) L,
      ‖u n y - u n y'‖ ≤ B * ‖y-y'‖)
    (hv : ∀ n, ∀ z ∈ closedBall (0 : Chart d) L, ‖v n z‖ ≤ B)
    (hv' : ∀ n, ∀ z ∈ closedBall (0 : Chart d) L, ∀ z' ∈ closedBall (0 : Chart d) L,
      ‖v n z - v n z'‖ ≤ B * Real.sqrt ‖z-z'‖) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ f : Chart d → ℂ, ContinuousOn f (closedBall 0 L) ∧
      ∀ z ∈ closedBall (0 : Chart d) L,
        Tendsto (fun n => inner ℂ (u (χ n) z.2) (v (χ n) z)) atTop (𝓝 (f z)) := by
  let F := fun (n : ℕ) (z : Chart d) => inner ℂ (u n z.2) (v n z)
  have fit {z : Chart d} (hz : z ∈ closedBall 0 L) : z.2 ∈ closedBall (0 : Phys) L :=
    mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans (mem_closedBall_zero_iff.mp hz))
  have bound (n : ℕ) (z : Chart d) (hz : z ∈ closedBall 0 L) : ‖F n z‖ ≤ B * B :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hu n _ (fit hz)) (hv n z hz) (norm_nonneg _) hB)
  have equi : EquicontinuousOn F (closedBall 0 L) := by
    intro z hz
    rw [uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro ε hε
    let ω := fun w : Chart d => B * ‖z.2-w.2‖ * B + B * (B * Real.sqrt ‖z-w‖)
    have cont : Continuous ω := by unfold ω; fun_prop
    have small : ω z < ε := by simpa [ω] using hε
    have within : ContinuousWithinAt ω (closedBall 0 L) z := cont.continuousWithinAt
    filter_upwards [within.tendsto.eventually (gt_mem_nhds small),
      self_mem_nhdsWithin] with w hw mem n
    change dist (inner ℂ (u n z.2) (v n z)) (inner ℂ (u n w.2) (v n w)) < ε
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hw
    refine (norm_sub_le_norm_sub_add_norm_sub _ (inner ℂ (u n w.2) (v n z)) _).trans
      (add_le_add ?_ ?_)
    · rw [← inner_sub_left]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hu' n _ (fit hz) _ (fit mem))
        (hv n z hz) (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)))
    · rw [← inner_sub_right]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hu n _ (fit mem))
        (hv' n z hz w mem) (norm_nonneg _) hB)
  have nn := (norm_nonneg _).trans (bound 0 0 (mem_closedBall_self hL.le))
  obtain ⟨χ,hχ,f,_,_,point,cont,_,_⟩ := theoremJ_extraction F (fun _ _ _ => 0)
    (fun _ _ => 0) equi bound (fun _ _ _ => by simpa using nn) (fun _ _ => by simpa using nn)
  exact ⟨χ,hχ,f,cont,point⟩

end ThermalCrystals.Ground.JOrigin
