module

public import ThermalCrystals.TaggedHessianPositionSplit
public import ThermalCrystals.NewtonPoint
public import ThermalCrystals.CountReplacementCoulomb

/-! # The short-range Coulomb energy when one electron moves

Almost everywhere the short-range kernel `G - K_η` is the nonnegative kernel `w = positiveShort S
η` minus a constant, by Newton's theorem. The constant cancels in differences. For a nonnegative
kernel the change of the Coulomb energy when electron 0 moves from `x₀` to `r` is at most `Φ_x(r)
+ Φ_x(x₀)` with the short-range potential of the other electrons and the nuclei,

`Φ_x(z) = ∑_{i ≠ 0} w(x_i - z) + ∑_R Z_R w(z - R)`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

variable {Λ : Lattice}

/-- The short-range potential `Φ_x(z)` at `z` of the electrons other than electron 0 and of the
nuclei. -/
def shortPole (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (w : Cell → ℝ) (x : SectorConfig (M.q*l^3))
    (z : Cell) : ℝ := by
  classical
  let _ := M.fintypeSite
  exact (∑ i ∈ Finset.univ.erase ⟨0, particles_pos M hl⟩, w ((x i).1 - z)) +
    ∑ j : Fin 3 → Fin l, ∑ b : M.Site, M.charge b * w (z - nucleusCell M l hl j b)

/-- For a nonnegative kernel the change of the Coulomb energy when electron 0 moves is at most the
sum of the potentials at the new and the old position. -/
theorem coulomb_relocation_le (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {w : Cell → ℝ} (hw : ∀ θ, 0 ≤ w θ)
    (x : SectorConfig (M.q*l^3)) (r : Cell × Fin 2) :
    |coulomb M l hl w (Function.update x ⟨0, particles_pos M hl⟩ r) - coulomb M l hl w x| ≤
      shortPole M l hl w x r.1 + shortPole M l hl w x (x ⟨0, particles_pos M hl⟩).1 := by
  classical
  let _ := M.fintypeSite
  set i0 : Fin (M.q*l^3) := ⟨0, particles_pos M hl⟩
  set x' := Function.update x i0 r
  have hx'0 : x' i0 = r := Function.update_self _ _ _
  have hx'i (i : Fin (M.q*l^3)) (hi : i ≠ i0) : x' i = x i := Function.update_of_ne hi _ _
  have pos (i : Fin (M.q*l^3)) (hi : i ≠ i0) : i0 < i := by
    rw [Fin.lt_def]
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    change 0 < (i : ℕ); omega
  -- the pair part
  let E (z : SectorConfig (M.q*l^3)) := ∑ i, ∑ j ∈ Finset.Iio i, w ((z i).1 - (z j).1)
  let Nu (z : SectorConfig (M.q*l^3)) := ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
    M.charge b * w ((z i).1 - nucleusCell M l hl j b)
  have e (z : SectorConfig (M.q*l^3)) : coulomb M l hl w z = E z - Nu z := rfl
  let f (i : Fin (M.q*l^3)) := w ((x i).1 - r.1) + w ((x i).1 - (x i0).1)
  have hE : |E x' - E x| ≤ ∑ i ∈ Finset.univ.erase i0, f i := by
    have step : |E x' - E x| ≤ ∑ i, ∑ j ∈ Finset.Iio i, if j = i0 then f i else 0 := by
      simp only [E, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hji := Finset.mem_Iio.mp hj
      have hi : i ≠ i0 := fun h => by
        subst h; exact absurd hji (by simp [Fin.lt_def, i0])
      split_ifs with hj0
      · subst hj0
        rw [hx'0, hx'i i hi]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hw _), abs_of_nonneg (hw _)])
      · rw [hx'i i hi, hx'i j hj0, sub_self, abs_zero]
    refine step.trans (le_of_eq ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ∑ j ∈ Finset.Iio i0, (if j = i0 then f i0 else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (ne_of_lt (Finset.mem_Iio.mp hj))]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_ite_eq' (Finset.Iio i) i0 (fun _ => f i), ite_eq_left (Finset.mem_Iio.mpr (pos i (Finset.ne_of_mem_erase hi)))]
  have hNu : |Nu x' - Nu x| ≤ ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
      M.charge b * (w (r.1 - nucleusCell M l hl j b) + w ((x i0).1 - nucleusCell M l hl j b)) := by
    simp only [Nu, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i0 (fun i _ hi => by
      simp [hx'i i hi]) (by simp)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [hx'0, ← mul_sub, abs_mul, abs_of_pos (M.charge_pos b)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by rw [abs_of_nonneg (hw _), abs_of_nonneg (hw _)]))
      (M.charge_pos b).le
  rw [e, e]
  calc |E x' - Nu x' - (E x - Nu x)| = |(E x' - E x) - (Nu x' - Nu x)| := by ring_nf
    _ ≤ |E x' - E x| + |Nu x' - Nu x| := abs_sub _ _
    _ ≤ _ := add_le_add hE hNu
    _ = _ := by
        simp only [shortPole, f, Finset.sum_add_distrib, mul_add]
        ring

/-! ### The short-range kernel almost everywhere -/

variable {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The short-range Coulomb energy is almost everywhere the energy with the nonnegative kernel
plus a constant. -/
theorem shortCoulomb_ae (B : GibbsCell M β l hl) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) :
    ∃ c : ℝ, ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      shortCoulomb η l hl B x = coulomb M l hl (positiveShort (Λ.supercell l hl) η) x + c := by
  let S := Λ.supercell l hl
  let m := shortKernelMass η.profile / S.vol
  have split : (fun θ => B.green θ - symmetricSmearPair S B.green η θ) =ᵐ[μcell]
      (positiveShort S η + fun _ => -m) := by
    filter_upwards [green_smear_split hη B.green_eq,
      positiveShort_eq_ae S η hη] with θ h1 h2
    simp only [Pi.add_apply]
    rw [h1, h2, symmetricSmearPair_eq_greenConvolution S B.green_eq η hη]
    ring
  refine ⟨-(-m) * ((M.q*l^3 : ℕ) : ℝ) * (((M.q*l^3 : ℕ) : ℝ) + 1) / 2, ?_⟩
  filter_upwards [coulomb_congr_ae M l hl split] with x hx
  change coulomb M l hl (fun θ => B.green θ - symmetricSmearPair S B.green η θ) x = _
  rw [hx, coulomb_add, coulomb_constant]

local notation "S" => Λ.supercell l hl

/-! ### The squared potential at the new position -/

/-- The integral of the squared short-range potential over the new positions in `U` and the
spins. -/
def shortAnchorPole (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (η : NeutralSmear) (U : Set Cell)
    (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ :=
  ∫⁻ r, (Prod.fst ⁻¹' U).indicator (fun r => ENNReal.ofReal
    ((shortPole M l hl (positiveShort (Λ.supercell l hl) η) x r.1)^2)) r ∂spaceSpinMeasure (Λ.supercell l hl)

end ThermalCrystals.Interacting
