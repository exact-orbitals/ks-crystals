module

public import ThermalCrystals.SpectatorLocalOrbitalKinetic
public import ThermalCrystals.SpinDensity
public import ThermalCrystals.GibbsMeanKinetic
public import ThermalCrystals.EuclideanWeyl
public import ThermalCrystals.NewtonPoint

/-! # Most electrons of the Gibbs state have bounded kinetic energy -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
namespace ThermalCrystals.Interacting
open Spectator

/-- In the Gibbs state, the number of electrons with spin in `T` and kinetic energy above `E` is
at most the mean kinetic energy divided by `E`. -/
theorem GibbsCell.retained_fourier_mass {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) (T : Finset (Fin 2)) {E : ℝ}
    (ke : Summable fun j => canonicalGibbs B.levels j * B.levelKineticEnergy j) :
    let S := Λ.supercell l hl
    let R j := canonicalGibbs B.levels j * lowModes S T E (B.ψ j)
    Summable R ∧ E*((l:ℝ)^3*(B.spinMeasure T).real univ - ∑' j, R j) ≤
      ∑' j, canonicalGibbs B.levels j * B.levelKineticEnergy j := by
  intro S R
  let w := canonicalGibbs B.levels
  let N := M.q*l^3
  have h j := lowModes_bounds S T (E:=E) (B.ψ j) (B.graph j) (B.ortho.norm_eq_one j)
  have prob : HasSum w 1 := (canonicalGibbs_summable B.levels).hasSum_iff.mpr (canonicalGibbs_sum_one B.levels)
  have np j : 0 ≤ w j := (canonicalGibbs_pos B.levels j).le
  have sum : Summable R := Summable.of_nonneg_of_le (fun j => mul_nonneg (np j) (h j).1)
    (fun j => mul_le_mul_of_nonneg_left (h j).2.1 (np j)) (prob.mul_right (N:ℝ)).summable
  refine ⟨sum,?_⟩
  have count := B.bounded_observable _ (Finset.measurable_sum _ fun i _ => measurable_spinMark T i)
    fun q => count_bounds fun i => (q i).2 ∈ T
  rw [B.spinMeasure_mass]
  have ls := ((count.1.hasSum_iff.mpr count.2).sub sum.hasSum).mul_left E
  apply hasSum_le _ ls ke.hasSum
  intro j
  have H := mul_le_mul_of_nonneg_left (h j).2.2 (np j)
  calc
    _ = w j * (E * ((∫ q, ‖B.ψ j q‖^2 * ∑ i, spinMark T i q ∂fermionConfigMeasure S N) -
        lowModes S T E (B.ψ j))) := by dsimp only [R,w,N]; ring
    _ ≤ _ := H

/-- If the electrons with spin in `T` have mass at least `q₀` per primitive cell, then three
quarters of this mass has kinetic energy at most `E`, with one `E` for all supercells and Gibbs
states. -/
theorem uniform_retained_fourier_mass {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (T : Finset (Fin 2)) {q₀ : ℝ} (hq : 0 < q₀) :
    ∃ E > (0:ℝ), ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl), q₀ ≤ (B.spinMeasure T).real univ →
    let S := Λ.supercell l hl
    let R j := canonicalGibbs B.levels j * lowModes S T E (B.ψ j)
    Summable R ∧ q₀*(l:ℝ)^3*(3/4) ≤ ∑' j, R j := by
  obtain ⟨C,bound⟩ := gibbs_mean_kinetic_le M hβ
  let E := 4*|C|/q₀+1
  have hE : 0 < E := by dsimp only [E]; positivity
  refine ⟨E,hE,fun l hl B hm => ?_⟩
  obtain ⟨kin,cap⟩ := bound l hl B
  obtain ⟨sum,ctl⟩ := B.retained_fourier_mass T (E:=E) kin
  refine ⟨sum,?_⟩
  have hc : C ≤ E*q₀/4 := by
    dsimp [E]
    field_simp [hq.ne']
    nlinarith only [le_abs_self C,hq]
  have sz := mul_le_mul_of_nonneg_right hc (show 0 ≤ (l:ℝ)^3 by positivity)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (show 0 ≤ (l:ℝ)^3 by positivity)) hE.le
  apply (mul_le_mul_iff_right₀ hE).mp
  linarith only [ctl,cap,sz,hm]

end ThermalCrystals.Interacting
