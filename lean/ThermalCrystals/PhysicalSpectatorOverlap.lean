import ThermalCrystals.PhysicalSpectatorCAR
import ThermalCrystals.PhysicalSpectatorDampingPull

/-! # Measured exchange error for a localized probable probe

The error is controlled by annihilation of the original physical state. Its
constant uses the plateau mode and is uniform in the mollifier radius.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

theorem adjoint_create_norm_le (S : Lattice) {n : ℕ} (f : Mode S) (z : FermionSpace S (n+1)) :
    ‖(createMode f).adjoint z‖ ≤ ‖f‖*‖z‖ := by
  exact ((createMode f).adjoint.le_opNorm z).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.adjoint.norm_map (createMode f)).le.trans (createMode_norm_le f)) (norm_nonneg z))

private theorem unit_remove_norm (S : Lattice) {n : ℕ} (u : Mode S) (hu : ‖u‖ = 1) (ψ : FermionSpace S (n+1)) :
    ‖annihilate S n u hu ψ‖ ≤ ‖ψ‖ :=
  ((annihilate S n u hu).le_opNorm ψ).trans
    ((mul_le_mul_of_nonneg_right (annihilate_norm_le S n u hu) (norm_nonneg ψ)).trans_eq (one_mul _))

private theorem mixed_error (S : Lattice) {n : ℕ} (f w : Mode S) (pair : inner ℂ f w = 1)
    (z : FermionSpace S (n+1)) :
    ‖inner ℂ (createMode f z) (createMode w z) - Complex.ofReal (‖z‖^2)‖ ≤
      ‖(createMode (n:=n) w).adjoint z‖*‖(createMode (n:=n) f).adjoint z‖ := by
  have scalar : inner ℂ z z = Complex.ofReal (‖z‖^2) := by
    change inner ℂ z.val z.val = Complex.ofReal (‖z.val‖^2)
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
    rfl
  have formula := mixed_creation_inner S f w z z
  have algebra (x a b o y : ℂ) (e : x = a*b-y) (ha : a = 1) (hb : b = o) :
      ‖x-o‖ = ‖y‖ := by rw [e,ha,one_mul,hb,show o-y-o = -y by abel,norm_neg]
  exact (algebra _ _ _ _ _ formula pair scalar).le.trans (norm_inner_le_norm (𝕜:=ℂ) ((createMode (n:=n) w).adjoint z).val ((createMode (n:=n) f).adjoint z).val)

set_option maxHeartbeats 1200000 in
theorem probe_overlap (S : Lattice) {n : ℕ} (f w u : Mode S) (hu : ‖u‖ = 1)
    (pair : inner ℂ f w = 1) {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (pf : ∀ᵐ t ∂spaceSpinMeasure S, h (pos t.1) ≠ 1 → f t = 0)
    (ψ : FermionSpace S (n+2)) :
    let J := sectorDamping S (n+1) he hh hp
    let B := probeTransfer S (n+1) u hu J
    ‖inner ℂ (B f ψ) (B w ψ) - Complex.ofReal (‖J ((annihilate S (n+1) u hu) ψ)‖^2)‖ ≤
      Real.exp (-ε)*‖w‖*‖ψ‖*‖(createMode f).adjoint ψ‖ := by
  intro J B
  let z := J ((annihilate S (n+1) u hu) ψ)
  let y := annihilate S (n+1) u hu ψ
  have cap : ‖z‖ ≤ ‖ψ‖ := (J.le_opNorm y).trans
    (((mul_le_mul_of_nonneg_right (sectorDamping_norm_le S (n+1) he hh hp) (norm_nonneg y)).trans_eq
      (one_mul _)).trans (unit_remove_norm S u hu ψ))
  have remove : (createMode (n:=n+1) u).adjoint = annihilate S (n+1) u hu := by
    rw [createMode_unit u hu,ContinuousLinearMap.adjoint_adjoint]
  have err := damped_exchange_norm_le S he hh hp f u hu pf ψ
  rw [remove] at err
  change ‖inner ℂ (createMode f z) (createMode w z) - Complex.ofReal (‖z‖^2)‖ ≤ _
  calc
    _ ≤ ‖(createMode w).adjoint z‖*‖(createMode f).adjoint z‖ := mixed_error S f w pair z
    _ ≤ (‖w‖*‖ψ‖)*(Real.exp (-ε)*‖(createMode f).adjoint ψ‖) := mul_le_mul
      ((adjoint_create_norm_le S w z).trans (mul_le_mul_of_nonneg_left cap (norm_nonneg w))) err
      (norm_nonneg _) (mul_nonneg (norm_nonneg w) (norm_nonneg ψ))
    _ = _ := by ring

end ThermalCrystals.PhysicalSpectator
