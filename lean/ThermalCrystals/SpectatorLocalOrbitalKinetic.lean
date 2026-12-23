module

public import ThermalCrystals.FlowTransportBasic
public import ThermalCrystals.SpinPart

/-!
# Electrons of low kinetic energy

Their mean number in a state is at least the number of electrons minus the kinetic energy divided
by the cutoff `E`. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate
namespace ThermalCrystals.Spectator
open Interacting

/-- The number of electrons with spin in `T` and kinetic energy at most `E` in a Fourier mode. -/
def lowCount (S : Lattice) (T : Finset (Fin 2)) {N : ℕ} (E : ℝ) (p : SectorIndex N) : ℝ :=
  ∑ i, if p.1 i ∈ T ∧ S.kin 0 (p.2 i) ≤ E then (1:ℝ) else 0

theorem count_bounds {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    0 ≤ ∑ i, (if P i then (1:ℝ) else 0) ∧ ∑ i, (if P i then (1:ℝ) else 0) ≤ N := by
  constructor
  · apply Finset.sum_nonneg; intros; split_ifs <;> norm_num
  · exact (Finset.sum_le_sum (g:=fun _ : Fin N => (1:ℝ)) (fun _ _ => by split_ifs <;> norm_num)).trans_eq (by simp)

private theorem highCount_le_kinetic (S : Lattice) (T : Finset (Fin 2)) {N : ℕ} (E : ℝ) (p : SectorIndex N) :
    E * ((∑ i, if p.1 i ∈ T then (1:ℝ) else 0) - lowCount S T E p) ≤ sectorSymbol S p.2 := by
  rw [lowCount,←Finset.sum_sub_distrib, Finset.mul_sum,sectorSymbol]
  apply Finset.sum_le_sum
  intro i _
  have pos : 0 ≤ S.kin 0 (p.2 i) := by unfold Lattice.kin; positivity
  by_cases hs : p.1 i ∈ T <;> by_cases hi : S.kin 0 (p.2 i) ≤ E
  all_goals simp [hs,hi,pos]
  exact (lt_of_not_ge hi).le

private theorem coeff_kinetic (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    HasSum (fun p : SectorIndex N => ‖sectorCoeff S u p.1 p.2‖^2 * sectorSymbol S p.2) (sectorKin S u u).re := by
  convert Complex.hasSum_re (sector_parseval S u (sectorKinOp S u hu)) using 1
  · funext p
    rw [sectorCoeff_kinOp,←mul_assoc,mul_comm (conj _),mul_assoc,Complex.conj_mul',Complex.re_ofReal_mul]
    simp [←Complex.ofReal_pow,mul_comm]
  · rw [sectorKin_eq_inner_kinOp S u u hu.memH1 hu]

/-- Parseval's identity for the electrons with spin in `T`. -/
theorem spin_parseval (S : Lattice) (T : Finset (Fin 2)) {N : ℕ} (u : SpaceSpinL2 S N) :
    HasSum (fun p : SectorIndex N => ‖sectorCoeff S u p.1 p.2‖^2 * ∑ i, if p.1 i ∈ T then (1:ℝ) else 0)
      (∫ q, ‖u q‖^2 * ∑ i, spinMark T i q ∂fermionConfigMeasure S N) := by
  have row i : HasSum (fun p : SectorIndex N => ‖sectorCoeff S u p.1 p.2‖^2 * if p.1 i ∈ T then (1:ℝ) else 0)
      (∫ q, ‖u q‖^2 * spinMark T i q ∂fermionConfigMeasure S N) := by
    have eq : ‖spinPart T i u‖^2 = ∫ q, ‖u q‖^2 * spinMark T i q ∂fermionConfigMeasure S N := by
      refine (integral_norm_sq_toLp _).symm.trans (integral_congr_ae (ae_of_all _ fun q => ?_))
      by_cases h : (q i).2 ∈ T <;> simp [spinMark,h]
    rw [←eq]
    refine (hasSum_norm_sectorCoeff_sq _ _).congr_fun fun p => ?_
    rw [sectorCoeff_spinPart]
    split_ifs <;> simp
  have sq : Integrable (fun q => ‖u q‖^2) (fermionConfigMeasure S N) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have int i : Integrable (fun q => ‖u q‖^2 * spinMark T i q) (fermionConfigMeasure S N) :=
    sq.mul_bdd (c:=1) (measurable_spinMark T i).aestronglyMeasurable
      (ae_of_all _ fun q => by unfold spinMark; split_ifs <;> simp)
  simpa only [Finset.mul_sum,integral_finsetSum _ fun i _ => int i] using
    hasSum_sum (s:=Finset.univ) fun i _ => row i

/-- The mean number of electrons with spin in `T` and kinetic energy at most `E` in the state `u`.
-/
def lowModes (S : Lattice) (T : Finset (Fin 2)) {N : ℕ} (E : ℝ) (u : SpaceSpinL2 S N) : ℝ :=
  ∑' p : SectorIndex N, ‖sectorCoeff S u p.1 p.2‖^2 * lowCount S T E p

/-- The number of electrons of low kinetic energy lies between zero and `N`, and the others number
at most the kinetic energy divided by `E`. -/
theorem lowModes_bounds (S : Lattice) (T : Finset (Fin 2)) {N : ℕ} {E : ℝ} (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) (unit : ‖u‖=1) :
    0 ≤ lowModes S T E u ∧ lowModes S T E u ≤ N ∧
      E*((∫ q, ‖u q‖^2 * ∑ i, spinMark T i q ∂fermionConfigMeasure S N) - lowModes S T E u) ≤
        (sectorKin S u u).re := by
  let f p := ‖sectorCoeff S u (p : SectorIndex N).1 p.2‖^2
  let Q p := f p * lowCount S T E p
  have mass : HasSum f 1 := by simpa only [unit,one_pow] using hasSum_norm_sectorCoeff_sq _ u
  have pos p : 0 ≤ Q p := mul_nonneg (sq_nonneg _) (count_bounds _).1
  have upper p : Q p ≤ f p*N := mul_le_mul_of_nonneg_left (count_bounds _).2 (sq_nonneg _)
  have hQ : Summable Q := Summable.of_nonneg_of_le pos upper (mass.mul_right (N:ℝ)).summable
  change 0 ≤ ∑' p, Q p ∧ (∑' p, Q p) ≤ N ∧ E*(_-∑' p, Q p) ≤ _
  refine ⟨tsum_nonneg pos,by simpa only [one_mul] using hasSum_le upper hQ.hasSum (mass.mul_right (N:ℝ)),?_⟩
  have h := ((spin_parseval S T u).sub hQ.hasSum).mul_left E
  apply hasSum_le _ h (coeff_kinetic S u hu)
  intro p
  have H := mul_le_mul_of_nonneg_left (highCount_le_kinetic S T E p) (show 0 ≤ f p from sq_nonneg _)
  dsimp only [Q] at *
  linarith only [H]

end ThermalCrystals.Spectator
