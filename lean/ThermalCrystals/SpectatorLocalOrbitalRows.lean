module

public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorOccupationBound
public import ThermalCrystals.SpectatorLocalOrbitalPlaneWaves

/-!
# The number of electrons of low energy as a sum of occupations

In an antisymmetric state every electron has the same distribution over the Fourier modes. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.Spectator
/-- The label of a plane wave: a spin and a reciprocal lattice vector. -/
abbrev OrbitalIndex := Fin 2 × (Fin 3 → ℤ)

/-- The mean of the function `a` of the Fourier mode of electron `i`. -/
def tagFourierMean (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) (a : OrbitalIndex → ℝ) (i : Fin N) : ℝ :=
  ∑' p : SectorIndex N, ‖sectorCoeff S u p.1 p.2‖^2*a (p.1 i,p.2 i)

private theorem row_summable (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    {a : OrbitalIndex → ℝ} (ha : ∀ h, 0 ≤ a h ∧ a h ≤ 1) (i : Fin N) :
    Summable (fun p : SectorIndex N => ‖sectorCoeff S u p.1 p.2‖^2*a (p.1 i,p.2 i)) :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (ha _).1)
    (fun _ => mul_le_of_le_one_right (sq_nonneg _) (ha _).2) (hasSum_norm_sectorCoeff_sq _ u).summable

theorem tagFourierMean_eq (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) (hu : u ∈ FermionSpace S N)
    (a : OrbitalIndex → ℝ) (i j : Fin N) : tagFourierMean S u a i = tagFourierMean S u a j := by
  let σ := Equiv.swap i j
  let r := (sectorRelabel (α:=Fin 2) σ).prodCongr (sectorRelabel (α:=Fin 3 → ℤ) σ)
  let f (p : SectorIndex N) := ‖sectorCoeff S u p.1 p.2‖^2 * a (p.1 i,p.2 i)
  have re := r.tsum_eq f
  refine re.symm.trans (tsum_congr fun p => ?_)
  change ‖sectorCoeff S u (sectorRelabel σ p.1) (sectorRelabel σ p.2)‖^2 *
      a (p.1 (σ.symm i),p.2 (σ.symm i)) = _
  rw [coeff_relabel_norm S hu]
  simp only [σ, Equiv.symm_swap, Equiv.swap_apply_left]

theorem head_removal_observable (S : Lattice) {n : ℕ} (u : SpaceSpinL2 S (n+1)) {a : OrbitalIndex → ℝ}
    (ha : ∀ h, 0 ≤ a h ∧ a h ≤ 1) :
    HasSum (fun h : OrbitalIndex => ‖(insertMode S n (planeWaveMode S h.1 h.2)).adjoint u‖^2*a h)
      (tagFourierMean S u a 0) := by
  have full := (headTailFrequency n).hasSum_iff.mpr (row_summable S u ha 0).hasSum
  apply full.prod_fiberwise
  intro h
  simpa only [headTailFrequency,Equiv.coe_fn_mk,Function.comp_apply,Fin.cons_zero] using
    (fourier_removal_hasSum S u h.1 h.2).mul_right (a h)

/-- The number of electrons with spin in `T` and kinetic energy at most `E` is the sum of the
occupations of the plane waves with these labels. -/
theorem lowMode_occupations (S : Lattice) (T : Finset (Fin 2)) {n : ℕ} (u : SpaceSpinL2 S (n+1))
    (hu : u ∈ FermionSpace S (n+1)) (E : ℝ) :
    HasSum (fun h : OrbitalIndex => if h.1 ∈ T ∧ S.kin 0 h.2 ≤ E then annihilatorSquare S (planeWaveMode S h.1 h.2) u else 0)
      (lowModes S T E u) := by
  let a (p : OrbitalIndex) := if p.1 ∈ T ∧ S.kin 0 p.2 ≤ E then (1:ℝ) else 0
  have ha p : 0 ≤ a p ∧ a p ≤ 1 := by dsimp [a]; split_ifs <;> norm_num
  let N : ℝ := n+1
  have obs := (head_removal_observable S u ha).mul_left N
  have ids := hasSum_sum (s:=Finset.univ) (fun i _ => (row_summable S u ha i).hasSum)
  have hmass : lowModes S T E u = N*tagFourierMean S u a 0 := by
    have id : lowModes S T E u = ∑ i : Fin (n+1), tagFourierMean S u a i :=
      (ids.congr_fun (fun p => by change _ * (∑ i, _) = _; rw [Finset.mul_sum])).tsum_eq
    rw [id]
    calc
      _ = ∑ _ : Fin (n+1), tagFourierMean S u a 0 := Finset.sum_congr rfl (fun i _ => tagFourierMean_eq S u hu a i 0)
      _ = _ := by simp [N]
  rw [hmass]
  apply obs.congr_fun
  intro p
  dsimp only [a,N,annihilatorSquare]
  split_ifs <;> simp

end ThermalCrystals.Spectator
