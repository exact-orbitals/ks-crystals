import ThermalCrystals.Ground.G1PairReceiverTaylorStatements
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import ThermalCrystals.Ground.G1EulerRemainder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Ray derivatives of the selected-pair tensor on a cleared chart -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Place the radial slots before the receiver slots. No higher derivative
symmetry is needed for the resulting formula. -/
private def g1PairRaySlots {k : ℕ} (v : Fin k → E) (u : E) : (j : ℕ) → Fin (k + j) → E
  | 0 => v
  | j + 1 => Fin.cons u (g1PairRaySlots v u j)

private theorem hasDerivAt_g1_pair_ray_eval {F : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {b u : E} {t : ℝ}
    (ht : b + t • u ∈ U) {i : ℕ} (v : Fin i → E) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ i F (b + s • u) v)
      (iteratedFDeriv ℝ (i + 1) F (b + t • u) (Fin.cons u v)) t := by
  have hf := (hF.contDiffAt (hU.mem_nhds ht)).differentiableAt_iteratedFDeriv
    (m := i) (by exact_mod_cast WithTop.coe_lt_top _)
  have hscalar : HasDerivAt (fun s : ℝ => b + s • u) u t := by
    simpa using ((hasDerivAt_id' t).smul_const u).const_add b
  have hD : DifferentiableAt ℝ (fun x => iteratedFDeriv ℝ i F x v) (b + t • u) :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ v).differentiableAt.comp _ hf)
  rw [hf.iteratedFDeriv_succ_apply_left']
  simpa only [Function.comp_def, Fin.cons_zero, Fin.tail_cons] using
    (HasFDerivAt.comp_hasDerivAt t hD.hasFDerivAt hscalar)

/-- Consecutive radial derivatives are the corresponding ordered insertions
in the spatial tensor. Smoothness is required only on the open cleared set,
so the lemma applies to the lifted Green representative despite its poles. -/
private theorem g1_pairRay_tensor_iteratedDeriv {F : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (b u : E) {k : ℕ} (v : Fin k → E) :
    ∀ (j : ℕ) (t : ℝ), b + t • u ∈ U →
      iteratedDeriv j (fun s : ℝ => iteratedFDeriv ℝ k F (b + s • u) v) t =
        iteratedFDeriv ℝ (k + j) F (b + t • u) (g1PairRaySlots v u j) := by
  intro j
  induction j with
  | zero => intro t _; simp [g1PairRaySlots]
  | succ j ih =>
      intro t ht
      have hc : Continuous (fun s : ℝ => b + s • u) := continuous_const.add (continuous_id.smul continuous_const)
      have he : ∀ᶠ s : ℝ in 𝓝 t, b + s • u ∈ U := hc.continuousAt.eventually_mem (hU.mem_nhds ht)
      have eq : iteratedDeriv j (fun s : ℝ => iteratedFDeriv ℝ k F (b + s • u) v) =ᶠ[𝓝 t]
          fun s : ℝ => iteratedFDeriv ℝ (k + j) F (b + s • u) (g1PairRaySlots v u j) :=
        he.mono (fun s hs => ih s hs)
      rw [iteratedDeriv_succ, eq.deriv_eq]
      exact (hasDerivAt_g1_pair_ray_eval hU hF ht (g1PairRaySlots v u j)).deriv

omit [NormedSpace ℝ E] in
private theorem g1PairRaySlots_norm_le_one {k : ℕ} (v : Fin k → E) (u : E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ∀ j i, ‖g1PairRaySlots v u j i‖ ≤ 1 := by
  intro j
  induction j with
  | zero => exact hv
  | succ j ih =>
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa only [g1PairRaySlots, Fin.cons_zero] using hu
      · simpa only [g1PairRaySlots, Fin.cons_succ] using ih i

/-- For the fixed-receiver first-tag increment, the order-zero radial
bound uses only a positive-order spatial tensor. Radial derivatives at
positive order also require no estimate of the absolute Green value. -/
private theorem g1_pairRay_increment_budget {F : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (b u : E) {k : ℕ} (v : Fin k → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hu : ‖u‖ ≤ 1) {R C : ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) R, b + t • u ∈ U)
    (hbound : ∀ t ∈ Icc (0 : ℝ) R, ‖iteratedFDeriv ℝ (k + 1) F (b + t • u)‖ ≤ C) :
    let f := fun t : ℝ => iteratedFDeriv ℝ k F (b + t • u) v
    (∀ t ∈ Icc (0 : ℝ) R, |f t - f 0| ≤ C * t) ∧
    (∀ (j : ℕ) (t : ℝ), b + t • u ∈ U →
      |iteratedDeriv (j + 1) (fun s => f s - f 0) t| ≤
        ‖iteratedFDeriv ℝ (k + (j + 1)) F (b + t • u)‖) := by
  intro f
  have hslot (j : ℕ) (t : ℝ) :
      ‖iteratedFDeriv ℝ (k + j) F (b + t • u) (g1PairRaySlots v u j)‖ ≤
        ‖iteratedFDeriv ℝ (k + j) F (b + t • u)‖ := by
    refine ((iteratedFDeriv ℝ (k + j) F (b + t • u)).le_opNorm _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => g1PairRaySlots_norm_le_one v u hv hu j i))
  constructor
  · intro t ht
    have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) R) :=
      (hasDerivAt_g1_pair_ray_eval hU hF (hseg s hs) v).hasDerivWithinAt (s := Icc (0 : ℝ) R)
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hD
      (fun s hs => (hslot 1 s).trans (hbound s (Ico_subset_Icc_self hs))) t ht
    simpa only [Real.norm_eq_abs, sub_zero] using hh
  · intro j t ht
    have eq : iteratedDeriv (j + 1) (fun s => f s - f 0) = iteratedDeriv (j + 1) f := by
      induction j with
      | zero => simp only [Nat.zero_add, iteratedDeriv_one]; funext s; exact deriv_sub_const (f 0)
      | succ j ih => simpa only [iteratedDeriv_succ] using congrArg deriv ih
    rw [eq]
    change |iteratedDeriv (j + 1) (fun s : ℝ => iteratedFDeriv ℝ k F (b + s • u) v) t| ≤ _
    rw [g1_pairRay_tensor_iteratedDeriv hU hF b u v (j + 1) t ht, ← Real.norm_eq_abs]
    exact hslot (j + 1) t


end ThermalCrystals.Ground

/-! # Local radial Taylor rates on a strictly smaller cleared chart -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

/-- The frozen radial remainder estimate also applies when the original
function is smooth only on a cleared radial chart, as for the selected
pair term. The auxiliary global extension agrees on a neighbourhood of the
whole shell, so it changes neither Taylor coefficients nor shell derivatives. -/
private theorem g1_local_radial_taylor_remainder_holds (m N : ℕ) {R T A : ℝ}
    (hR : 0 < R) (hR₁ : R ≤ 1) (hRT : R < T) (hA : 0 ≤ A)
    (f : ℝ → ℝ) (hF : ContDiffOn ℝ ∞ f (ball 0 T))
    (hOrd : ∀ i ≤ max m N, ∀ r ∈ Icc (0 : ℝ) R, |iteratedDeriv i f r| ≤ A) :
    ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) R,
      |iteratedDeriv j (fun s => f (Real.exp s) - g1RayTaylor m f (Real.exp s)) (Real.log r)| ≤
        ((N : ℝ) + 1) ^ j * (((m : ℝ) + 1) * A) * r ^ m := by
  let b : ContDiffBump (0 : ℝ) := ⟨(2 * R + T) / 3, (R + 2 * T) / 3,
    by linarith, by linarith⟩
  have hbo : b.rOut < T := by dsimp [b]; linarith
  have hbi : R < b.rIn := by dsimp [b]; linarith
  let g := fun s : ℝ => b s * f s
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    by_cases hs : s ∈ ball (0 : ℝ) T
    · exact b.contDiffAt.mul (hF.contDiffAt (isOpen_ball.mem_nhds hs))
    · have ho : s ∈ (closedBall (0 : ℝ) b.rOut)ᶜ := by
        intro hb
        exact hs (closedBall_subset_ball hbo hb)
      have hz : g =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds ho] with t ht
        have hdist : b.rOut ≤ dist t 0 := (lt_of_not_ge (fun h => ht (mem_closedBall.mpr h))).le
        simp [g, b.zero_of_le_dist hdist]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) : g =ᶠ[𝓝 t] f := by
    have ht' : t ∈ ball (0 : ℝ) b.rIn := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hbi
    filter_upwards [b.eventuallyEq_one_of_mem_ball ht'] with u hu
    change b u = 1 at hu
    simp [g, hu]
  have hJ : g1RayTaylor m g = g1RayTaylor m f := by
    funext r
    unfold g1RayTaylor
    exact Finset.sum_congr rfl (fun i _ => by
      rw [(he 0 ⟨le_rfl, hR.le⟩).iteratedDeriv_eq i])
  intro j hj r hr
  have hgb := g1_radial_taylor_remainder_holds m N R A hR hR₁ hA g hg
    (fun i hi t ht => by rw [(he t ht).iteratedDeriv_eq i]; exact hOrd i hi t ht) j hj r hr
  have hexp : Tendsto Real.exp (𝓝 (Real.log r)) (𝓝 r) := by
    simpa only [Real.exp_log hr.1] using (Real.continuous_exp.continuousAt (x := Real.log r)).tendsto
  have hEq : (fun s => g (Real.exp s) - g1RayTaylor m g (Real.exp s)) =ᶠ[𝓝 (Real.log r)]
      (fun s => f (Real.exp s) - g1RayTaylor m f (Real.exp s)) := by
    filter_upwards [hexp.eventually (he r ⟨hr.1.le, hr.2⟩)] with s hs
    rw [hJ, hs]
  rwa [hEq.iteratedDeriv_eq j] at hgb


end ThermalCrystals.Ground

namespace ThermalCrystals.Ground
open Set Metric
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The selected-pair contribution with a fixed receiver tensor already
taken has the exact Euler shell remainder. All bounds concern positive
orders of the lifted Green tensor. The result assumes only local smoothness
and can use a different exterior chart for each fixed centre pair. -/
private theorem g1_pair_receiver_taylor_budget {F : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (b u : E) {k : ℕ} (v : Fin k → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hu : ‖u‖ ≤ 1) (m N : ℕ) {R T C : ℝ}
    (hR : 0 < R) (hR₁ : R ≤ 1) (hRT : R < T) (hC : 0 ≤ C)
    (hchart : ∀ t ∈ ball (0 : ℝ) T, b + t • u ∈ U)
    (hb : ∀ i, 1 ≤ i → i ≤ k + max 1 (max m N) →
      ∀ t ∈ Icc (0 : ℝ) R, ‖iteratedFDeriv ℝ i F (b + t • u)‖ ≤ C) :
    let f := fun t : ℝ => iteratedFDeriv ℝ k F (b + t • u) v - iteratedFDeriv ℝ k F b v
    ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) R,
      |iteratedDeriv j (fun s => f (Real.exp s) - g1RayTaylor m f (Real.exp s)) (Real.log r)| ≤
        ((N : ℝ) + 1) ^ j * (((m : ℝ) + 1) * C) * r ^ m := by
  intro f
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) : b + t • u ∈ U := by
    apply hchart t
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hRT
  have hsm : ContDiffOn ℝ ∞ f (ball 0 T) := by
    intro t htm
    have hs := (hF.contDiffAt (hU.mem_nhds (hchart t htm))).iteratedFDeriv_right
      (i := k) (m := ∞) (by simp)
    exact (((ContinuousMultilinearMap.apply ℝ _ ℝ v).contDiff.contDiffAt.comp _ hs).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).sub contDiffAt_const
      |>.contDiffWithinAt
  have ⟨hzero, hpos⟩ := g1_pairRay_increment_budget hU hF b u v hv hu ht
    (hb (k+1) (by omega) (Nat.add_le_add_left (le_max_left ..) k))
  apply g1_local_radial_taylor_remainder_holds m N hR hR₁ hRT hC f hsm
  intro i hi t htr
  cases i with
  | zero =>
      simp only [iteratedDeriv_zero, f]
      have h := hzero t htr
      simp only [zero_smul, add_zero] at h
      exact h.trans (mul_le_of_le_one_right hC (htr.2.trans hR₁))
  | succ i =>
      have h := hpos i t (ht t htr)
      simp only [zero_smul, add_zero] at h
      exact h.trans (hb _ (by omega) (Nat.add_le_add_left (hi.trans (le_max_right ..)) k) t htr)


universe u

/-- Exact shell budget for the receiver-differentiated selected pair. -/
theorem g1_pair_receiver_taylor_budget_holds : g1_pair_receiver_taylor_budget_statement.{u} := by
  intro E _ _ F U hU hF b u k v hv hu m N R T C hR hR₁ hRT hC hchart hb
  exact g1_pair_receiver_taylor_budget hU hF b u v hv hu m N hR hR₁ hRT hC hchart hb

end ThermalCrystals.Ground
