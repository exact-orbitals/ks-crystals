module

public import ThermalCrystals.SpectatorOccupationBound

/-!
# The occupation is continuous in the orbital

The bounds do not depend on the number of electrons or on the volume. -/

@[expose] public noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Filter
namespace ThermalCrystals.Spectator
private theorem create_sub (S : Lattice) {n : ℕ} (u w : SpinOrbital S) (z : FermionSpace S n) :
    createMode u z - createMode w z = createMode (u-w) z := by
  have Id : insertMode S n u = insertMode S n (u-w)+insertMode S n w := by
    simpa using insertMode_add (S:=S) (n:=n) (u-w) w
  apply sub_eq_iff_eq_add.mpr
  simp [createMode,Id,smul_add]

theorem annihilatorSquare_bounds (S : Lattice) {N : ℕ} (ψ : SpaceSpinL2 S N)
    (hψ : ψ ∈ FermionSpace S N) (u : SpinOrbital S) :
    0 ≤ annihilatorSquare S u ψ ∧ annihilatorSquare S u ψ ≤ (‖u‖*‖ψ‖)^2 := by
  cases N with
  | zero => exact ⟨le_rfl,sq_nonneg _⟩
  | succ n =>
    let z : FermionSpace S (n+1) := ⟨ψ,hψ⟩
    rw [show annihilatorSquare S u ψ = _ from annihilatorSquare_eq S u z]
    refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
    apply ((createMode u).adjoint.le_opNorm z).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right (createMode_norm_le u) (norm_nonneg _)

/-- The occupations of two orbitals `u` and `w` in a normalized state differ by at most `(‖u‖ +
‖w‖) ‖u - w‖`. -/
theorem annihilatorSquare_sub_le (S : Lattice) {N : ℕ} (ψ : SpaceSpinL2 S N)
    (hψ : ψ ∈ FermionSpace S N) (h₁ : ‖ψ‖ = 1) (u w : SpinOrbital S) :
    |annihilatorSquare S u ψ-annihilatorSquare S w ψ| ≤ (‖u‖+‖w‖)*‖u-w‖ := by
  cases N with
  | zero => simpa [annihilatorSquare] using mul_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg w)) (norm_nonneg (u-w))
  | succ n =>
    let z : FermionSpace S (n+1) := ⟨ψ,hψ⟩
    let A (u : SpinOrbital S) := (createMode u).adjoint z
    have bound (f : SpinOrbital S) : ‖A f‖ ≤ ‖f‖ := by
      have hh := (createMode (n:=n) f).adjoint.le_opNorm z
      rw [ContinuousLinearMap.adjoint.norm_map,show ‖z‖=1 from h₁,mul_one] at hh
      exact hh.trans (createMode_norm_le f)
    have sub : A u - A w = A (u-w) := by
      apply ext_inner_left ℂ
      intro x
      change inner ℂ x ((createMode u).adjoint z - (createMode w).adjoint z) = inner ℂ x ((createMode (u-w)).adjoint z)
      rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right,←inner_sub_left,create_sub]
    have diff : ‖A u - A w‖ ≤ ‖u-w‖ := by rw [sub]; exact bound _
    have hn : |‖A u‖^2-‖A w‖^2| ≤ (‖u‖+‖w‖)*‖u-w‖ := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (add_le_add (bound _) (bound _)) ((abs_norm_sub_norm_le _ _).trans diff)
        (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have eq₁ : annihilatorSquare S u ψ = ‖A u‖^2 := annihilatorSquare_eq S u z
    have eq₂ : annihilatorSquare S w ψ = ‖A w‖^2 := annihilatorSquare_eq S w z
    exact (congrArg₂ (fun a b : ℝ => |a-b|) eq₁ eq₂).le.trans hn

end ThermalCrystals.Spectator
