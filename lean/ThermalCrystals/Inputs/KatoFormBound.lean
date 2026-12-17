import Mathlib
import Common.Analysis.ProbeFree
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
noncomputable section
namespace ThermalCrystals.Inputs

/-- Simon's Euclidean Kν classes, all ν≥1: §A2, p453, (A12)–(A14).
Closed balls match the original statement. No periodic or Fourier transfer is
part of this definition. The dimension-zero case will not be used. -/
def EuclideanKato (n : ℕ) (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable V ∧
  if n = 1 then
    ∃ M ≥ (0 : ℝ), ∀ x, ∫⁻ y in Metric.closedBall x 1, ENNReal.ofReal |V y| ≤ ENNReal.ofReal M
  else
    ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), r < 1 ∧ ∀ x,
      ∫⁻ y in Metric.closedBall x r,
        ENNReal.ofReal (if n = 2 then Real.log ((dist x y)⁻¹) * |V y|
          else |V y| / (dist x y) ^ (n-2)) ≤ ENNReal.ofReal ε

/-- The closed free-form graph on Euclidean space: a common smooth compact
sequence converges to the vector and all its coordinate derivatives in L².
This is the original Q(H0) core-closure presentation, not a torus H¹ assertion. -/
def EuclideanFreeFormVector (n : ℕ) (ψ : EuclideanSpace ℝ (Fin n) → ℂ)
    (G : Fin n → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  MemLp ψ 2 volume ∧ (∀ j, MemLp (G j) 2 volume) ∧
    ∃ u : ℕ → EuclideanSpace ℝ (Fin n) → ℂ,
      (∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k)) ∧
      Tendsto (fun k => eLpNorm (u k - ψ) 2 volume) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun k => eLpNorm
        (fun x => fderiv ℝ (u k) x (EuclideanSpace.single j 1) - G j x) 2 volume)
        atTop (𝓝 0)

/-- Classical negative-part form estimate in original Euclidean generality.
Source: Barry Simon, *Schrödinger semigroups*, Bull. AMS (N.S.) 7(3) (1982),
447–526, §A2, p459, numbered argument (2) immediately before Theorem A.2.7,
using Proposition A.2.3 (p454). Here U denotes the nonnegative negative part
of H0-U, with H0=-½Δ (p448). This is not A.2.7's verbatim closure statement.
The full closed free-form graph and every dimension n≥1 are retained.
To obtain an absolute-potential estimate, apply it to U=|V|. The torus and
Fourier-H¹ adapters are separate statements. -/
structure KatoFormBound (n : ℕ) (U : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  bound : 1 ≤ n → (∀ x, 0 ≤ U x) → EuclideanKato n U →
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ ψ G, EuclideanFreeFormVector n ψ G →
        Integrable (fun x => U x * ‖ψ x‖ ^ 2) volume ∧
        (∫ x, U x * ‖ψ x‖ ^ 2) ≤
          ε * ((1/2 : ℝ) * ∑ j, ∫ x, ‖G j x‖ ^ 2) + C * (∫ x, ‖ψ x‖ ^ 2)

/-- Smooth compact vectors lie in the original free-form graph via the constant
approximating sequence. This proves the core adapter rather than assuming it. -/
theorem euclideanFreeFormVector_of_core {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    EuclideanFreeFormVector n ψ
      (fun j x => fderiv ℝ ψ x (EuclideanSpace.single j 1)) := by
  refine ⟨hψ.continuous.memLp_of_hasCompactSupport hc, ?_, fun _ => ψ, ?_, ?_, ?_⟩
  · intro j
    exact (((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (EuclideanSpace.single j 1))
  · exact fun _ => ⟨hψ,hc⟩
  · simp
  · intro j
    simp

/-- The Euclidean closed-ball K3 definition follows from the canonical global
Newton-ball condition, shrinking the radius before closing the ball. -/
theorem euclideanKato_three_of_kato {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hm : Measurable V) (hV : CoulombSystems.Kato V) : EuclideanKato 3 V := by
  refine ⟨hm, ?_⟩
  simp only [show (3 : ℕ) ≠ 1 by decide, ite_false]
  intro ε hε
  obtain ⟨r,hr,hb⟩ := hV.2 ε hε
  let a : ℝ := min (r/2) (1/2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have har : a < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨a,ha,lt_of_le_of_lt (min_le_right _ _) (by norm_num),fun x => ?_⟩
  have hs : Metric.closedBall x a ⊆ Metric.ball x r := fun y hy =>
    (Metric.mem_closedBall.mp hy).trans_lt har
  exact (lintegral_mono_set hs).trans (by simpa using hb x)

end ThermalCrystals.Inputs
