import ThermalCrystals.SectorKinetic

/-! Fourier truncation of the actual measured canonical kets. The kinetic
cutoff is in physical units and is chosen independently of the supercell. -/

noncomputable section
open MeasureTheory Filter
open scoped ComplexConjugate
namespace ThermalCrystals.PhysicalSpectator
abbrev TaggedFrequency (N : ℕ) := SectorSpin N × SectorFreq N

/-- Number of occupied single-particle rows below a fixed physical kinetic
energy in one Fourier configuration, counting all particle labels. -/
def lowCount (S : Lattice) {N : ℕ} (E : ℝ) (n : SectorFreq N) : ℝ :=
  ∑ i, if S.kin 0 (n i) ≤ E then (1:ℝ) else 0

private theorem lowCount_bounds (S : Lattice) {N : ℕ} (E : ℝ) (n : SectorFreq N) :
    0 ≤ lowCount S E n ∧ lowCount S E n ≤ N := by
  classical
  constructor
  · apply Finset.sum_nonneg; intros; split_ifs <;> norm_num
  · exact (Finset.sum_le_sum (g:=fun _ : Fin N => (1:ℝ)) (fun _ _ => by split_ifs <;> norm_num)).trans_eq (by simp)

private theorem gap_cost (S : Lattice) {N : ℕ} {E : ℝ} (_hE : 0 < E) (n : SectorFreq N) :
    E * (N - lowCount S E n) ≤ sectorSymbol S n := by
  have count : (N:ℝ) = ∑ _ : Fin N, (1:ℝ) := by simp
  rw [count,lowCount,←Finset.sum_sub_distrib, Finset.mul_sum,sectorSymbol]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : S.kin 0 (n i) ≤ E
  · simpa [hi] using (show 0 ≤ S.kin 0 (n i) by unfold Lattice.kin; positivity)
  · simpa [hi] using (le_of_not_ge hi : E ≤ S.kin 0 (n i))

theorem donor_coeff_mass {S : Lattice} {N : ℕ} (u : SpaceSpinL2 S N) :
    HasSum (fun p : TaggedFrequency N => ‖sectorCoeff S u p.1 p.2‖^2) (‖u‖^2) := by
  convert Complex.hasSum_re (sector_parseval S u u) using 1
  · funext p
    rw [Complex.conj_mul']
    simp [←Complex.ofReal_pow]
  · simp [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]

private theorem coeff_kinetic (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    HasSum (fun p : TaggedFrequency N => ‖sectorCoeff S u p.1 p.2‖^2 * sectorSymbol S p.2) (sectorKin S u u).re := by
  convert Complex.hasSum_re (sector_parseval S u (sectorKinOp S u hu)) using 1
  · funext p
    rw [sectorCoeff_kinOp,←mul_assoc,mul_comm (conj _),mul_assoc,Complex.conj_mul',Complex.re_ofReal_mul]
    simp [←Complex.ofReal_pow,mul_comm]
  · rw [sectorKin_eq_inner_kinOp S u u hu.memH1 hu]

/-- Expected number of retained physical momentum rows in the given
many-electron ket. -/
def lowModes (S : Lattice) {N : ℕ} (E : ℝ) (u : SpaceSpinL2 S N) : ℝ :=
  ∑' p : TaggedFrequency N, ‖sectorCoeff S u p.1 p.2‖^2 * lowCount S E p.2

theorem lowModes_bounds (S : Lattice) {N : ℕ} {E : ℝ} (hE : 0 < E) (u : SpaceSpinL2 S N)
    (hu : sectorMemH2 S u) (unit : ‖u‖=1) :
    0 ≤ lowModes S E u ∧ lowModes S E u ≤ N ∧
      E*((N:ℝ)-lowModes S E u) ≤ (sectorKin S u u).re := by
  let f p := ‖sectorCoeff S u (p : TaggedFrequency N).1 p.2‖^2
  let Q p := f p * lowCount S E p.2
  have mass : HasSum f 1 := by simpa only [unit,one_pow] using donor_coeff_mass u
  have pos p : 0 ≤ Q p := mul_nonneg (sq_nonneg _) (lowCount_bounds S E _).1
  have upper p : Q p ≤ f p*N := mul_le_mul_of_nonneg_left (lowCount_bounds S E _).2 (sq_nonneg _)
  have hQ : Summable Q := Summable.of_nonneg_of_le pos upper (mass.mul_right (N:ℝ)).summable
  change 0 ≤ ∑' p, Q p ∧ (∑' p, Q p) ≤ N ∧ E*((N:ℝ)-∑' p, Q p) ≤ _
  refine ⟨tsum_nonneg pos,by simpa only [one_mul] using hasSum_le upper hQ.hasSum (mass.mul_right (N:ℝ)),?_⟩
  have h := ((mass.mul_right (N:ℝ)).sub hQ.hasSum).mul_left E
  rw [one_mul] at h
  apply hasSum_le _ h (coeff_kinetic S u hu)
  intro p
  have H := mul_le_mul_of_nonneg_left (gap_cost S hE p.2) (show 0 ≤ f p from sq_nonneg _)
  dsimp only [Q] at *
  linarith only [H]

end ThermalCrystals.PhysicalSpectator
