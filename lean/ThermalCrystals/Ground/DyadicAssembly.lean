import ThermalCrystals.Ground.DyadicAssemblyCartesian
import ThermalCrystals.Ground.DyadicAssemblyPuncture

/-! # Dyadic assembly of a Hilbert-valued radial Sobolev jet across the origin -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology
namespace ThermalCrystals.Ground

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
open DyadicAssembly

/-- The local version of the Cartesian Sobolev jet, using all compact smooth tests in
the open chart and all real test directions. Prepending a coordinate differentiates. -/
structure IsHilbertSobolevJetOn (U : Set (Space n)) (p : ℕ)
    (J : List (Fin n) → Space n → H) : Prop where
  memLp : ∀ w, w.length ≤ p → MemLp (J w) 2 (volume.restrict U)
  weak : ∀ w, w.length < p → ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ U → ∀ v : Space n, (∫ x, fderiv ℝ φ x v • J w x) =
      -∫ x, φ x • ∑ i, v i • J (i::w) x

namespace DyadicAssembly

private theorem all_directions {R : ℝ} {f : Space n → H} {g : Fin n → Space n → H}
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) (hg : ∀ i, MemLp (g i) 2 (volume.restrict (ball 0 R)))
    (φ : Space n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 R)
    (hcoord : ∀ i, (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) = -∫ x, φ x • g i x)
    (v : Space n) : (∫ x, fderiv ℝ φ x v • f x) = -∫ x, φ x • ∑ i, v i • g i x := by
  let d := fun i x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  have ev : (∑ i, v i • EuclideanSpace.single i (1:ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  have eqv (x) : fderiv ℝ φ x v • f x = ∑ i, v i • (d i x • f x) := by
    conv_lhs => arg 1; rw [← ev]
    simp [d,Finset.sum_smul,smul_smul]
  have eqg (x) : φ x • ∑ i, v i • g i x = ∑ i, v i • (φ x • g i x) := by
    simp only [Finset.smul_sum,smul_comm (φ x)]
  have id (i) : Integrable (fun x => d i x • f x) := integrable_test_smul measurableSet_ball hf
    ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hd.continuous_fderiv (by simp))) (hc.fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  have ig (i) : Integrable (fun x => φ x • g i x) := integrable_test_smul measurableSet_ball (hg i) hd.continuous hc hs
  simp_rw [eqv,eqg]
  rw [integral_finsetSum Finset.univ (f := fun i x => v i • (d i x • f x)) (fun i _ => (id i).smul (v i)),
    integral_finsetSum Finset.univ (f := fun i x => v i • (φ x • g i x)) (fun i _ => (ig i).smul (v i)),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [integral_smul,d,hcoord,smul_neg]

/-- Any punctured Cartesian weak jet with the dyadic shell bounds is a Sobolev jet
on the entire chart. This implication does not require a radial function. -/
theorem sobolev_jet_of_punctured {R γ : ℝ} {J : List (Fin n) → Space n → H}
    (hn : 0 < n) (hR : 0 < R) (he : 0 < (n:ℝ)-2*p+2*γ)
    (rate : ∀ w : List (Fin n), w.length ≤ p → ShellBound R ((n:ℝ)-2*w.length+2*γ) (J w))
    (punctured : ∀ w : List (Fin n), w.length < p → ∀ i, PartialOn R i (J w) (J (i::w))) :
    IsHilbertSobolevJetOn (ball 0 R) p J := by
  have lp (w : List (Fin n)) (hw : w.length ≤ p) : MemLp (J w) 2 (volume.restrict (ball 0 R)) :=
    ((rate w hw).memLp hn hR (by have le := Nat.cast_le (α := ℝ).mpr hw; linarith)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  refine ⟨lp,?_⟩
  intro w hw φ hd hc hs v
  have bound : 0 < (((n:ℝ)-2*w.length+2*γ)+n)/2-1 := by
    have le := Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hw)
    push_cast at le
    have pos := Nat.cast_le (α := ℝ).mpr hn
    linarith
  have next (i : Fin n) := lp (i::w) (by simpa using hw)
  apply all_directions (lp w hw.le) next φ hd hc hs _ v
  intro i
  exact (punctured w hw i).across_zero hn hR (rate w hw.le) bound (lp w hw.le)
    (next i) φ hd hc hs

/-- Dyadic assembly from weak log-radius derivatives on the punctured chart: the actual
Cartesian candidates are locally L² and satisfy the weak differentiation identities
through zero, with the squared shell rate at every order. -/
theorem radial_sobolev_jet [CompleteSpace H] {R γ : ℝ} {u : ℕ → ℝ → H}
    (tower : EulerTower n p R γ u) (hn : 0 < n) (hR : 0 < R) (he : 0 < (n:ℝ)-2*p+2*γ) :
    IsHilbertSobolevJetOn (ball 0 R) p (jet u n) ∧
      (∀ w : List (Fin n), w.length ≤ p → ShellBound R ((n:ℝ)-2*w.length+2*γ) (jet u n w)) :=
  ⟨sobolev_jet_of_punctured hn hR he (jet_rate u tower hR) (jet_partial u tower hn hR he),
    jet_rate u tower hR⟩

end DyadicAssembly
end ThermalCrystals.Ground
