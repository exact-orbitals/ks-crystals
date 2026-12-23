module

public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.NormingExteriorForm
public import ThermalCrystals.Ground.SupportAntitone

/-! Distinct physical centers have distinct projections and an extended-chart displacement in all
sufficiently large supercells. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier SpectatorSymbol Transport

/-- For large volumes, two distinct physical centres lie in distinct supercell cells, and their
displacement lies in the extended fundamental chart. -/
theorem twoHoleCentres_eventually (Λ : Lattice) {c R : Phys} (h : R ≠ c) :
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      (∀ j : Fin 3, |toCoord (Λ.supercell l hl) (c - R) j| ≤ 3 / 4) ∧
      reducePosition (Λ.supercell l hl) R - reducePosition (Λ.supercell l hl) c ≠ 0 := by
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge ((4 / 3) * ∑ j : Fin 3, |toCoord Λ (c - R) j|)
  refine ⟨L₀ + 1, fun l hl hL => ?_⟩
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have hLl : (4 / 3) * ∑ j : Fin 3, |toCoord Λ (c - R) j| ≤ l := by
    have : (L₀ : ℝ) ≤ l := by exact_mod_cast (show L₀ ≤ l by omega)
    linarith
  have chart (w : Phys) (hw : ∀ j, |toCoord Λ w j| ≤ ∑ j : Fin 3, |toCoord Λ (c - R) j|) (j : Fin 3) :
      |toCoord (Λ.supercell l hl) w j| ≤ 3 / 4 := by
    rw [toCoord_supercell_eq, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    linarith [hw j]
  have hsingle (j : Fin 3) : |toCoord Λ (c - R) j| ≤ ∑ j : Fin 3, |toCoord Λ (c - R) j| :=
    Finset.single_le_sum (f := fun j => |toCoord Λ (c - R) j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  refine ⟨chart (c - R) hsingle, ?_⟩
  intro h0
  apply h
  set S := Λ.supercell l hl
  have hsub : reducePosition S R - reducePosition S c = toCell (toCoord S (R - c)) := by
    have hlin : toCoord S (R - c) = toCoord S R - toCoord S c := by
      unfold toCoord
      rw [← Matrix.mulVec_sub]
      rfl
    rw [hlin]
    rfl
  have hRc : ∀ j, |toCoord S (R - c) j| ≤ 3 / 4 := by
    refine chart (R - c) (fun j => ?_)
    have hneg : toCoord Λ (R - c) j = -toCoord Λ (c - R) j := by
      unfold toCoord
      have e : (fun j => (R - c) j) = -(fun j => (c - R) j) := by
        funext j; simp
      rw [e, Matrix.mulVec_neg]
      rfl
    rw [hneg, abs_neg]
    exact hsingle j
  rw [hsub] at h0
  have hz : toCoord S (R - c) = 0 := by
    funext j
    have hj := congrFun h0 j
    change ((toCoord S (R - c) j : ℝ) : UnitAddCircle) = 0 at hj
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hj
    have hb := hRc j
    rw [← hk] at hb ⊢
    simp only [zsmul_eq_mul, mul_one] at hb ⊢
    have hk0 : k = 0 := by
      rw [abs_le] at hb
      have h1 : (k : ℝ) < 1 := by linarith [hb.2]
      have h2 : (-1 : ℝ) < k := by linarith [hb.1]
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    simp [hk0]
  have := fromCoord_toCoord S (R - c)
  rw [hz] at this
  have h0' : fromCoord S 0 = 0 := by
    unfold fromCoord
    simp
  rw [h0'] at this
  exact (sub_eq_zero.mp this.symm)

end ThermalCrystals.Ground
