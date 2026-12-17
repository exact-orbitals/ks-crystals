import ThermalCrystals.SupercellGeometry
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Euclidean autonomous flows and descent along the lattice quotient. -/

open Set Function Filter Topology ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace ThermalCrystals.Flow

/-- Euclidean global existence with smooth dependence on the initial condition,
for smooth globally Lipschitz autonomous fields on finite-dimensional real
spaces. This is the Euclidean initial-value theorem used in the flow
construction. -/
structure GlobalSmoothEuclideanODE : Prop where
  exists_flow (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : E → E) : ContDiff ℝ ∞ b → (∃ K, LipschitzWith K b) →
      ∃ F : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => F p.1 p.2) ∧
        (∀ x, F 0 x = x) ∧ ∀ t x, HasDerivAt (fun u => F u x) (b (F t x)) t

/-- Euclidean flow equations and smoothness. The equations suffice for
uniqueness by the pinned Mathlib ODE theorem. -/
structure EuclideanFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E → E) where
  map : ℝ → E → E
  smooth : ContDiff ℝ ∞ (fun p : ℝ × E => map p.1 p.2)
  zero : ∀ x, map 0 x = x
  ode : ∀ t x, HasDerivAt (fun u => map u x) (b (map t x)) t

def EuclideanFlow.ofODE (h : GlobalSmoothEuclideanODE) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b : E → E} (hb : ContDiff ℝ ∞ b) (hl : ∃ K, LipschitzWith K b) : EuclideanFlow b where
  map := (h.exists_flow E b hb hl).choose
  smooth := (h.exists_flow E b hb hl).choose_spec.1
  zero := (h.exists_flow E b hb hl).choose_spec.2.1
  ode := (h.exists_flow E b hb hl).choose_spec.2.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E}

theorem EuclideanFlow.smooth_at_time (F : EuclideanFlow b) (t : ℝ) : ContDiff ℝ ∞ (F.map t) :=
  F.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem EuclideanFlow.add (F : EuclideanFlow b) {K : NNReal} (hb : LipschitzWith K b)
    (t s : ℝ) (x : E) : F.map (t + s) x = F.map t (F.map s x) := by
  have h : (fun u => F.map (u + s) x) = fun u => F.map u (F.map s x) := by
    apply ODE_solution_unique_univ (t₀ := 0) (s := fun _ => Set.univ)
      (v := fun _ => b) (K := K)
    · exact fun _ => hb.lipschitzOnWith
    · intro u
      refine ⟨?_, mem_univ _⟩
      have hu : HasDerivAt (fun v : ℝ => v + s) 1 u := (hasDerivAt_id u).add_const s
      simpa only [Function.comp_def, one_smul] using (F.ode (u+s) x).scomp u hu
    · exact fun u => ⟨F.ode u _, mem_univ _⟩
    · simp [F.zero]
  exact congrFun h t

theorem EuclideanFlow.shift (F : EuclideanFlow b) {K : NNReal} (hb : LipschitzWith K b)
    (p : E) (hp : ∀ x, b (x + p) = b x) (t : ℝ) (x : E) :
    F.map t (x+p) = F.map t x + p := by
  have h : (fun u => F.map u (x+p)) = fun u => F.map u x + p := by
    apply ODE_solution_unique_univ (t₀ := 0) (s := fun _ => Set.univ)
      (v := fun _ => b) (K := K)
    · exact fun _ => hb.lipschitzOnWith
    · exact fun u => ⟨F.ode u _, mem_univ _⟩
    · exact fun u => ⟨by simpa only [hp] using (F.ode u x).add_const p, mem_univ _⟩
    · simp [F.zero]
  exact congrFun h t

/-- The real flow maps at fixed times are inverse smooth coordinate changes. -/
def EuclideanFlow.homeomorph (F : EuclideanFlow b) {K : NNReal}
    (hb : LipschitzWith K b) (t : ℝ) : E ≃ₜ E where
  toFun := F.map t
  invFun := F.map (-t)
  left_inv x := by rw [← F.add hb, neg_add_cancel, F.zero]
  right_inv x := by rw [← F.add hb, add_neg_cancel, F.zero]
  continuous_toFun := (F.smooth_at_time t).continuous
  continuous_invFun := (F.smooth_at_time (-t)).continuous

/-- Constant fields give rigid translations. -/
def EuclideanFlow.translation (p : E) : EuclideanFlow (fun _ : E => p) where
  map t x := x + t • p
  smooth := contDiff_snd.add (contDiff_fst.smul contDiff_const)
  zero x := by simp
  ode t x := by
    simpa using ((hasDerivAt_id t).smul_const p).const_add x

end ThermalCrystals.Flow
