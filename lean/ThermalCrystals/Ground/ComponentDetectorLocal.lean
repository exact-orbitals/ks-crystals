import ThermalCrystals.Ground.DetectorLocal
import ThermalCrystals.Ground.NormingApprox

/-! A common component estimate produces an actual physical norming test. -/
noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
  (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => (M.q*l^3-2)
local notation "V" => ColumnSpace' S N

set_option maxHeartbeats 800000 in
/-- The test supplied at the larger contrast is applied to a rescaled
finite sum. Detection uses the original vector and original Green family. -/
theorem normingTest_of_components (two : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green) (c R : Phys) (Z ζ : ℝ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (k : ℕ) (b : Fin (2*k+1)) (i : Fin 3)
    {hN : M.q*l^3=N+2} {δ C K τ U : ℝ}
    (Q : E.NormingExteriorForm hN g (cellPoint S c) (cellPoint S R) δ C)
    (f : Fin 2 → GateKinetic.Rep N) (W : V →L[ℂ] V)
    {D B : ℝ} (hD : 0 < D) (hd : E.approxNormingCost g c R k b i ≤ D) (hB : 0 ≤ B)
    (v : Fin (2*(k+1)+1) → V)
    (data : ∀ a,
      (∃ z, Q.evaluation z = E.twoHolePhysicalSmoothMask c R (32*s) (v a) ∧ ‖z‖ ≤ B) ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) (v a)‖ ≤ B ∧
      ‖W (E.twoHolePhysicalSmoothMask c R (32*s) (v a))‖ ≤ B)
    (close : ∀ a, ‖E.twoHolePhysicalSmoothMask c R (8*s)
      (v a - E.twoHoleSecondTrace two c R Z ζ s (k+1) a 0)‖ ≤ (ε/8)/D)
    (contrast : ε ≤ ‖E.twoHolePhysicalSmoothMask c R (32*s)
      (E.twoHoleNormingVector two g c R Z ζ s k b i)‖) :
    let t := 16*s/(l:ℝ)
    let A := twoHoleSmoothMask S N (cellPoint S c) (cellPoint S R) (2*t)
    let P := twoHoleSmoothMask S N (cellPoint S c) (cellPoint S R) (t/2)
    (∀ (x : V) (y : Q.Carrier), Q.evaluation y = A x →
      (3*ε/2)/2 ≤ ‖A x‖ → ‖y‖ ≤ D*B → ‖P x‖ ≤ D*B → ‖W (A x)‖ ≤ D*B →
      Nonempty (PhysicalNormingTest Q t K τ (3*ε/2) U f
        (twoHoleColumnMult S (normingFieldGate f K) (A x)) x)) →
    ∃ u : V, ‖u‖ ≤ 3*ε/4 ∧ Nonempty (PhysicalNormingTest Q t K τ ε U f u
      (E.twoHoleNormingVector two g c R Z ζ s k b i)) := by
  intro t A P late
  have hl₀ : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have ht : 0 < t := by unfold t; positivity
  have hA : E.twoHolePhysicalSmoothMask c R (32*s) = A := by
    unfold twoHolePhysicalSmoothMask A
    rw [show 32*s/(l:ℝ) = 2*t by unfold t; ring]
  have hP : E.twoHolePhysicalSmoothMask c R (8*s) = P := by
    unfold twoHolePhysicalSmoothMask P
    rw [show 8*s/(l:ℝ) = t/2 by unfold t; ring]
  rw [hA] at contrast
  simp only [hA,hP] at data close
  obtain ⟨⟨z,hz,hform⟩,hpad,hmom,he⟩ :=
    E.approxNormingVector_data g c R k b i two Z ζ s Q.evaluation P A W v hD hd hB hε data close
  exact PhysicalNormingTest.transferDetection ht hε W _
    (E.approxNormingVector g c R k b i v) z hz contrast he hform hpad hmom late

end ThermalCrystals.Ground.GroundCell
