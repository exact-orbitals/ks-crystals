module

public import ThermalCrystals.TaggedHessianPositionExchange
public import ThermalCrystals.GibbsShortRangeGreenTransfer

/-! # The smeared and the short-range part of the Coulomb energy

With the smeared kernel `K_η = symmetricSmearPair S G η` the Coulomb energy is the sum of the
energy with the kernel `K_η`, which is a continuous function, and the energy with the kernel `G -
K_η`. Up to a constant, `G - K_η` is almost everywhere nonnegative and supported within twice the
radius of the smeared charge. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-! ### Measurability of the Coulomb energy -/

/-- The Coulomb energy of any a.e.-measurable kernel is a.e.-measurable on
configuration space. -/
theorem coulomb_aestronglyMeasurable (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : AEStronglyMeasurable G μcell) :
    AEStronglyMeasurable (coulomb M l hl G) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
  classical
  let _ := M.fintypeSite
  have e : coulomb M l hl G = fun x => (∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)) -
      ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
        M.charge b * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j b))) := by
    funext x; rfl
  rw [e]
  have h1 : AEStronglyMeasurable (fun x : SectorConfig (M.q*l^3) => ∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
    exact hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_pair_difference _ i j (Finset.mem_Iio.mp hj).ne)
  have h2 : AEStronglyMeasurable (fun x : SectorConfig (M.q*l^3) => ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
        M.charge b * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j b))))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun b _ => ?_
    exact aestronglyMeasurable_const.mul (hG.comp_quasiMeasurePreserving ((quasiMeasurePreserving_position_sub _ _).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (M.q*l^3) => spaceSpinMeasure (Λ.supercell l hl)) i)))
  exact h1.sub h2

/-! ### The splitting -/

theorem smearPair_continuous (S' : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S' G) (η : NeutralSmear) :
    Continuous (smearPair S' G η) := by
  have c1 : Continuous (periodizedSmear S' η.profile) :=
    continuous_of_isSmoothCell (periodizedSmear_smooth S' η.smooth η.compact)
  have c2 : Continuous (smearedPotential S' G η [(1,0)]) :=
    continuous_of_isSmoothCell (smearedPotential_contDiff S' hG η _)
  have hc : Continuous (fun p : Cell × Cell => periodizedSmear S' η.profile (p.2 - p.1) *
      smearedPotential S' G η [(1,0)] p.2) :=
    (c1.comp (continuous_snd.sub continuous_fst)).mul (c2.comp continuous_snd)
  have := continuous_parametric_integral_of_continuous (μ := cellMeasure S') (s := univ)
    (f := fun d θ => periodizedSmear S' η.profile (θ - d) * smearedPotential S' G η [(1,0)] θ) hc isCompact_univ
  have e : smearPair S' G η = fun d => ∫ θ, periodizedSmear S' η.profile (θ - d) *
      smearedPotential S' G η [(1,0)] θ ∂cellMeasure S' := rfl
  rw [e]
  simpa only [Measure.restrict_univ] using this

theorem symmetricSmearPair_continuous (S' : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S' G)
    (η : NeutralSmear) : Continuous (symmetricSmearPair S' G η) :=
  ((smearPair_continuous S' hG η).add ((smearPair_continuous S' hG η).comp continuous_neg)).div_const 2

/-- The smeared part of the Coulomb energy. -/
def smearedCoulomb (η : NeutralSmear) : CellPotential Λ M β :=
  fun l hl B => coulomb M l hl (symmetricSmearPair (Λ.supercell l hl) B.green η)

/-- The short-range part of the Coulomb energy, with the kernel `G - K_η`. -/
def shortCoulomb (η : NeutralSmear) : CellPotential Λ M β :=
  fun l hl B => coulomb M l hl (fun θ => B.green θ - symmetricSmearPair (Λ.supercell l hl) B.green η θ)

/-- The Coulomb energy is the sum of its smeared and its short-range part. -/
theorem coulomb_smear_split (η : NeutralSmear) (B : GibbsCell M β l hl) (x : SectorConfig (M.q*l^3)) :
    coulomb M l hl B.green x = smearedCoulomb η l hl B x + shortCoulomb η l hl B x := by
  have e : B.green = symmetricSmearPair (Λ.supercell l hl) B.green η +
      fun θ => B.green θ - symmetricSmearPair (Λ.supercell l hl) B.green η θ := by
    funext θ; simp
  rw [e, coulomb_add]
  simp only [smearedCoulomb, shortCoulomb]

end ThermalCrystals.Interacting
