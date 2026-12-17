import ThermalCrystals.PhysicalSpectatorLocalDonorKinetic
import ThermalCrystals.GibbsMeanKinetic
import ThermalCrystals.EuclideanWeyl
import ThermalCrystals.NewtonPoint

/-! A cutoff in physical momentum retains a fixed positive fraction of
the actual Gibbs particles in either spin trace, uniformly in size. -/
noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator

theorem GibbsCell.retained_fourier_mass {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) {E : ℝ} (hE : 0 < E)
    (ke : Summable fun j => canonicalGibbs B.levels j * B.levelKineticEnergy j) :
    let S := Λ.supercell l hl
    let R j := canonicalGibbs B.levels j * lowModes S E (B.ψ j)
    Summable R ∧ E*((M.q*l^3:ℕ) - ∑' j, R j) ≤ ∑' j, canonicalGibbs B.levels j * B.levelKineticEnergy j := by
  intro S R
  let w := canonicalGibbs B.levels
  let N := M.q*l^3
  have h j := lowModes_bounds S hE (B.ψ j) (B.graph j) (B.ortho.norm_eq_one j)
  have prob : HasSum w 1 := (canonicalGibbs_summable B.levels).hasSum_iff.mpr (canonicalGibbs_sum_one B.levels)
  have np j : 0 ≤ w j := (canonicalGibbs_pos B.levels j).le
  have sum : Summable R := Summable.of_nonneg_of_le (fun j => mul_nonneg (np j) (h j).1)
    (fun j => mul_le_mul_of_nonneg_left (h j).2.1 (np j)) (prob.mul_right (N:ℝ)).summable
  refine ⟨sum,?_⟩
  have ls := ((prob.mul_right (N:ℝ)).sub sum.hasSum).mul_left E
  rw [one_mul] at ls
  apply hasSum_le _ ls ke.hasSum
  intro j
  have H := mul_le_mul_of_nonneg_left (h j).2.2 (np j)
  dsimp only [R,w,N] at *
  change E*(canonicalGibbs B.levels j * (M.q*l^3:ℕ)-canonicalGibbs B.levels j * lowModes S E (B.ψ j)) ≤ _
  change canonicalGibbs B.levels j * (E * ((M.q*l^3:ℕ)-lowModes S E (B.ψ j))) ≤ canonicalGibbs B.levels j * B.levelKineticEnergy j at H
  linarith only [H]

theorem uniform_retained_fourier_mass {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (hN : NewtonEnclosedMassLaw) : ∃ E > (0:ℝ), ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    let S := Λ.supercell l hl
    let R j := canonicalGibbs B.levels j * lowModes S E (B.ψ j)
    Summable R ∧ (M.q:ℝ)*(l:ℝ)^3*(3/4) ≤ ∑' j, R j := by
  obtain ⟨C,bound⟩ := physical_mean_kinetic M hβ hN euclidean_newton_poisson euclidean_harmonic_weyl (fun _ _ => 0)
  let E := 4*|C|/(M.q:ℝ)+1
  have hq : 0 < (M.q:ℝ) := by exact_mod_cast M.q_pos
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨E,hE,fun l hl B => ?_⟩
  obtain ⟨kin,cap⟩ := bound l hl B
  obtain ⟨sum,ctl⟩ := B.retained_fourier_mass hE kin
  refine ⟨sum,?_⟩
  have hc : C ≤ E*(M.q:ℝ)/4 := by
    dsimp [E]
    field_simp [hq.ne']
    nlinarith only [le_abs_self C,hq]
  have sz := mul_le_mul_of_nonneg_right hc (show 0 ≤ (l:ℝ)^3 by positivity)
  push_cast at ctl
  apply (mul_le_mul_iff_right₀ hE).mp
  linarith only [ctl,cap,sz]

end ThermalCrystals.PhysicalBoundary
