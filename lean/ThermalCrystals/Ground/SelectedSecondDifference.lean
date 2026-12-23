module

public import ThermalCrystals.Ground.SelectedSpectatorLower
public import ThermalCrystals.Ground.SelectedTranslation

/-! # Second differences in the energy form

The potential energy of a configuration is the interaction of one particle with the others
and with the hole plus a part that does not depend on that particle. For a translation of the
particle, the form of the first difference is therefore twice the pairing of the difference
with the operator, up to the change of that interaction energy.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport FieldWeightedJets

variable {Λ S : Lattice} {n : ℕ}

/-- A function of a configuration does not depend on the position of particle `i`. -/
def IndependentOf (S : Lattice) {α : Type*} (i : Fin n) (f : SectorConfig n → α) : Prop :=
  ∀ (h : Phys) (q : SectorConfig n), f (sectorDisplace S (Pi.single i h) q) = f q

theorem sectorDisplace_single_of_ne {i j : Fin n} (hij : j ≠ i) (h : Phys)
    (q : SectorConfig n) : (sectorDisplace S (Pi.single i h) q j).1 = (q j).1 := by
  simp only [sectorDisplace, Pi.single_eq_of_ne hij]
  change toCell (S.A⁻¹.mulVec 0) + (q j).1 = _
  rw [Matrix.mulVec_zero]
  exact zero_add _

/-- The potential energy with a hole, without the nuclear attraction of the first particle,
is the repulsion of that particle plus a part that does not depend on it. -/
theorem selected_potential_split (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (z : Cell)
    {i : Fin (spectators M l)} (hi : ∀ k, i ≤ k) :
    ∃ Q : SectorConfig (spectators M l) → ℝ, IndependentOf (Λ.supercell l hl) i Q ∧
      ∀ q, jetHoleCoulomb M l hl G z q + nuclearPotential M l hl G (q i).1 =
        G ((q i).1 - z) + ∑ k ∈ Finset.univ.erase i, G ((q k).1 - (q i).1) + Q q := by
  classical
  let U := (Finset.univ : Finset (Fin (spectators M l))).erase i
  let Q : SectorConfig (spectators M l) → ℝ := fun q =>
    ∑ k ∈ U, (∑ j ∈ (Finset.Iio k).erase i, G ((q k).1 - (q j).1) -
      nuclearPotential M l hl G (q k).1 + G ((q k).1 - z))
  refine ⟨Q, fun h q => Finset.sum_congr rfl fun k hk => ?_, fun q => ?_⟩
  · have e {j : Fin (spectators M l)} (hj : j ≠ i) :=
      sectorDisplace_single_of_ne (S := Λ.supercell l hl) hj h q
    rw [e (Finset.ne_of_mem_erase hk)]
    refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) rfl) rfl
    rw [e (Finset.ne_of_mem_erase hj)]
  · have pull (f : Fin (spectators M l) → ℝ) : ∑ k, f k = f i + ∑ k ∈ U, f k :=
      (Finset.add_sum_erase _ f (Finset.mem_univ i)).symm
    have first : Finset.Iio i = ∅ :=
      Finset.eq_empty_of_forall_notMem fun k hk => (Finset.mem_Iio.1 hk).not_ge (hi k)
    have below : ∑ k ∈ U, ∑ j ∈ Finset.Iio k, G ((q k).1 - (q j).1) =
        ∑ k ∈ U, (G ((q k).1 - (q i).1) +
          ∑ j ∈ (Finset.Iio k).erase i, G ((q k).1 - (q j).1)) :=
      Finset.sum_congr rfl fun k hk => (Finset.add_sum_erase _
        (fun j => G ((q k).1 - (q j).1))
        (Finset.mem_Iio.2 ((hi k).lt_of_ne (Finset.ne_of_mem_erase hk).symm))).symm
    have split : jetHoleCoulomb M l hl G z q =
        (∑ k, ∑ j ∈ Finset.Iio k, G ((q k).1 - (q j).1)) -
          (∑ k, nuclearPotential M l hl G (q k).1) + ∑ k, G ((q k).1 - z) := rfl
    rw [split, pull, pull, pull, first, Finset.sum_empty, below]
    simp only [Q, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

/-- The kinetic operator is symmetric. -/
theorem inner_sectorKinOp_symm {u w : SpaceSpinL2 S n} (hu : sectorMemH2 S u)
    (hw : sectorMemH2 S w) :
    (inner ℂ u (sectorKinOp S w hw)).re = (inner ℂ w (sectorKinOp S u hu)).re := by
  rw [← sectorKin_eq_inner_kinOp S u w hu.memH1 hw, ← sectorKin_eq_inner_kinOp S w u hw.memH1 hu,
    ← sectorKin_conj, Complex.conj_re]

/-- Multiplication by a real function is symmetric. -/
theorem inner_potential_symm {Ω : SectorConfig n → ℝ} {u w X Y : SpaceSpinL2 S n}
    (hX : X =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * u q)
    (hY : Y =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * w q) :
    (inner ℂ u Y).re = (inner ℂ w X).re := by
  have e : inner ℂ u Y = inner ℂ X w := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hX, hY] with q h₁ h₂
    simp only [h₁, h₂, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [e, ← inner_conj_symm, Complex.conj_re]

/-- **The form of a difference.** The form of `u - w` is twice the pairing of the difference
with the operator applied to `u`, minus the form of `u`, plus the form of `w`. -/
theorem form_sub {Ω : SectorConfig n → ℝ} {u w X Y : SpaceSpinL2 S n}
    (hu : sectorMemH2 S u) (hw : sectorMemH2 S w)
    (hX : X =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * u q)
    (hY : Y =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * w q) :
    ∃ hD : sectorMemH2 S (u - w),
      (inner ℂ (u - w) (sectorKinOp S (u - w) hD)).re +
          (∫ q, Ω q * ‖(u - w) q‖ ^ 2 ∂fermionConfigMeasure S n) =
        2 * (inner ℂ (u - w) (sectorKinOp S u hu + X)).re -
          ((inner ℂ u (sectorKinOp S u hu)).re + ∫ q, Ω q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) +
          ((inner ℂ w (sectorKinOp S w hw)).re +
            ∫ q, Ω q * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n) := by
  obtain ⟨hD, kin⟩ := sectorKinOp_sub hu hw
  have hZ : X - Y =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * (u - w) q := by
    filter_upwards [hX, hY, Lp.coeFn_sub X Y, Lp.coeFn_sub u w] with q h₁ h₂ h₃ h₄
    rw [h₃, h₄, Pi.sub_apply, Pi.sub_apply, h₁, h₂]
    ring
  refine ⟨hD, ?_⟩
  rw [← (re_inner_potential u X hX).2, ← (re_inner_potential w Y hY).2,
    ← (re_inner_potential (u - w) (X - Y) hZ).2, kin]
  have h₁ := inner_sectorKinOp_symm hu hw
  have h₂ := inner_potential_symm hX hY
  simp only [inner_sub_left, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
  linarith

end ThermalCrystals.Ground
