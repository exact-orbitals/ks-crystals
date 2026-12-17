import ThermalCrystals.Ground.ComponentDetectorLocal

/-! Fixed precision on the leading subsequence before choosing a kernel. -/
noncomputable section
set_option autoImplicit false
open Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic

/-- D and the component tolerance η are fixed before the smear, its budget B
and the late gate, time and graph bound. The test still detects the original
norming vector along exactly the supplied leading subsequence. -/
theorem normingTests_on_subsequence {Λ : Lattice} {M : NeutralMotif Λ}
    (G : GroundSequence M) (two : ∀ j, 2 ≤ M.q * G.size j ^ 3)
    (green : ∀ j, GreenLocalRepresentative (Λ.supercell (G.size j) (G.size_pos j))
      (G.ensemble j).cell.green)
    (c R : Phys) (hne : c ≠ R) (Z ζ : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (k : ℕ) (b : Fin (2*k+1)) (i : Fin 3) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (lead : ∀ n, ε ≤ ‖(G.ensemble (φ n)).twoHolePhysicalSmoothMask c R (32*s)
      ((G.ensemble (φ n)).twoHoleNormingVector (two (φ n)) (green (φ n)) c R Z ζ s k b i)‖) :
    ∃ D > (0 : ℝ), ∃ η > (0 : ℝ), ∀ᶠ n in atTop,
      let j := φ n
      let E := G.ensemble j
      let S := Λ.supercell (G.size j) (G.size_pos j)
      let N := M.q * G.size j ^ 3 - 2
      let V := ColumnSpace' S N
      let t := 16*s/(G.size j : ℝ)
      let A := twoHoleSmoothMask S N (cellPoint S c) (cellPoint S R) (2*t)
      let P := twoHoleSmoothMask S N (cellPoint S c) (cellPoint S R) (t/2)
      ∀ {hN : M.q * G.size j ^ 3 = N+2} {δ C K τ U B : ℝ},
      0 ≤ B → ∀ (Q : E.NormingExteriorForm hN (green j) (cellPoint S c) (cellPoint S R) δ C)
        (f : Fin 2 → GateKinetic.Rep N) (W : V →L[ℂ] V) (v : Fin (2*(k+1)+1) → V),
      (∀ a, (∃ z, Q.evaluation z = E.twoHolePhysicalSmoothMask c R (32*s) (v a) ∧ ‖z‖ ≤ B) ∧
        ‖E.twoHolePhysicalSmoothMask c R (8*s) (v a)‖ ≤ B ∧
        ‖W (E.twoHolePhysicalSmoothMask c R (32*s) (v a))‖ ≤ B) →
      (∀ a, ‖E.twoHolePhysicalSmoothMask c R (8*s)
        (v a - E.twoHoleSecondTrace (two j) c R Z ζ s (k+1) a 0)‖ ≤ η) →
      (∀ (x : V) (y : Q.Carrier), Q.evaluation y = A x →
        (3*ε/2)/2 ≤ ‖A x‖ → ‖y‖ ≤ D*B → ‖P x‖ ≤ D*B → ‖W (A x)‖ ≤ D*B →
        Nonempty (PhysicalNormingTest Q t K τ (3*ε/2) U f
          (twoHoleColumnMult S (normingFieldGate f K) (A x)) x)) →
      ∃ u : V, ‖u‖ ≤ 3*ε/4 ∧ Nonempty (PhysicalNormingTest Q t K τ ε U f u
        (E.twoHoleNormingVector (two j) (green j) c R Z ζ s k b i)) := by
  obtain ⟨D,hD,good⟩ := GroundCell.approxNormingCost_uniform Λ c R hne k b i
  refine ⟨D,hD,(ε/8)/D,by positivity,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (G.size_tendsto.eventually good)] with n hn
  intro j E S N V t A P hN δ C K τ U B hB Q f W v data close late
  exact E.normingTest_of_components (two j) (green j) c R Z ζ hs hε k b i Q f W
    hD (hn (G.size_pos j) E (green j)) hB v data close (lead n) late

end ThermalCrystals.Ground
