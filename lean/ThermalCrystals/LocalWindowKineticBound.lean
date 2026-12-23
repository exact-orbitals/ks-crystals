module

public import ThermalCrystals.LocalWindowDirichlet
public import ThermalCrystals.LocalBumpWindowColumns

/-! The kinetic energy of all localized Fourier modes, weighted with the reciprocals of the
numbers of modes. -/

@[expose] public noncomputable section
open MeasureTheory Finset
namespace ThermalCrystals.Crowding

/-- The kinetic energy in the direction `j` of the localized cosine and sine with frequency `k`.
-/
def windowPairCost (S : Lattice) (u : Phys → ℝ) (a : ℝ) (y : Phys) (k : Fin 3 → ℤ)
    (j : Fin 3) : ℝ :=
  let g := bumpRoot u a y
  let p := cellWindowPhase (4*a) y k
  let v : Phys := EuclideanSpace.single j 1
  (∫ θ, (periodizedSmear S (fun x => fderiv ℝ (fun z => g z * Real.cos (p z)) x v) θ)^2 ∂cellMeasure S) +
  (∫ θ, (periodizedSmear S (fun x => fderiv ℝ (fun z => g z * Real.sin (p z)) x v) θ)^2 ∂cellMeasure S)

/-- The weighted sum of these energies over all electrons and frequencies is bounded by a constant
times a bound `E` for `Σᵢ (1 + sᵢ²) / aᵢ²`, where `sᵢ` is the side of the cube of frequencies. -/
theorem window_energy_from_allocation {n : ℕ} {u : Phys → ℝ} (hu : UnitBump u)
    (S : Lattice) (a : Fin n → ℝ) (y : Fin n → Phys) (m : Fin n → ℕ)
    (pos : ∀ i, 0<a i) (small : ∀ i, a i ≤ greenInjectivityRadius S) (low : ∀ i, 1 ≤ m i)
    {E : ℝ} (sideBound : (∑ i, (1+(boxModeSide (m i):ℝ)^2)/(a i)^2) ≤ E) (j : Fin 3) :
    let J := ∫ t, (fderiv ℝ u t (EuclideanSpace.single j 1))^2
    (∑ i, (∑ k ∈ windowModes (m i), windowPairCost S u (a i) (y i) k j)/(m i:ℝ)) ≤
      (J+(Real.pi/2)^2)*E := by
  intro J
  let C := J + (Real.pi/2)^2
  have jp : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have cp : 0 ≤ C := add_nonneg jp (sq_nonneg _)
  have bound i k (mem : k ∈ windowModes (m i)) :
      windowPairCost S u (a i) (y i) k j ≤ C*((1+(boxModeSide (m i):ℝ)^2)/(a i)^2) := by
    have coord := windowModes_coord mem j
    have hp : 0 ≤ (k j:ℝ) := by exact_mod_cast coord.1
    have hs : (k j:ℝ) ≤ (boxModeSide (m i):ℝ) := by exact_mod_cast coord.2.le
    have sqb := sq_le_sq' (by linarith : -(boxModeSide (m i):ℝ) ≤ (k j:ℝ)) hs
    rw [windowPairCost,cellWindowPair_directional_cost hu S (pos i) (small i)]
    have ph : cellWindowPhase (4*a i) 0 k (EuclideanSpace.single j 1) =
        (Real.pi/2)*(k j:ℝ)/(a i) := by
      simp [cellWindowPhase,PiLp.single_apply,div_eq_mul_inv,Finset.sum_ite_eq',
        mul_ite,ite_mul]
      ring
    rw [ph]
    change (a i)⁻¹^2*J + _ ≤ _
    calc
      _ = (J+(Real.pi/2)^2*(k j:ℝ)^2)/(a i)^2 := by ring
      _ ≤ (C*(1+(boxModeSide (m i):ℝ)^2))/(a i)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        dsimp [C]
        nlinarith [mul_nonneg jp (sq_nonneg (boxModeSide (m i):ℝ)),
          mul_nonneg (sq_nonneg (Real.pi/2)) (sub_nonneg.mpr sqb),sq_nonneg Real.pi]
      _ = _ := by ring
  calc
    _ ≤ ∑ i, C*((1+(boxModeSide (m i):ℝ)^2)/(a i)^2) := by
      apply sum_le_sum
      intro i _
      have pos : (0:ℝ) < m i := by exact_mod_cast Nat.zero_lt_of_lt (low i)
      apply (div_le_iff₀ pos).2
      simpa [windowModes_card,mul_comm] using sum_le_sum (fun k mem => bound i k mem)
    _ = C * ∑ i, (1+(boxModeSide (m i):ℝ)^2)/(a i)^2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left sideBound cp

end ThermalCrystals.Crowding
