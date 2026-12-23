module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights

/-! Null sets of relative positions. If two even kernels agree almost everywhere on the cell, they
agree at all relative positions of almost every configuration. -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Interacting

/-- The position of electron `i` relative to a measurable function of the other electrons maps
null sets of the cell to null sets of configurations under preimage. -/
theorem exterior_centered_tag (S : Lattice) {n : ℕ} (i : Fin (n+1))
    (c : SectorConfig n → Cell) (hc : Measurable c) :
    QuasiMeasurePreserving (fun x : SectorConfig (n+1) => (x i).1 - c (fun j => x (i.succAbove j)))
      (fermionConfigMeasure S (n+1)) μcell := by
  let f := fun p : (Cell × Fin 2) × SectorConfig n => p.1.1-c p.2
  have proj : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have fst_qmp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) μcell :=
    ⟨measurable_fst.aemeasurable,proj.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  have h : QuasiMeasurePreserving f ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) μcell := by
    apply QuasiMeasurePreserving.prod_of_left ((measurable_fst.comp measurable_fst).sub (hc.comp measurable_snd)).aemeasurable
    apply ae_of_all
    intro y
    have trans : MeasurePreserving (fun θ : Cell => θ + -c y) μcell μcell := by
      unfold μcell; exact measurePreserving_add_right _ _
    change QuasiMeasurePreserving (fun x : Cell × Fin 2 => x.1 - c y) _ _
    simpa only [sub_eq_add_neg, Function.comp_def] using trans.quasiMeasurePreserving.comp fst_qmp
  exact h.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) i).quasiMeasurePreserving

private theorem samples {S : Lattice} {N : ℕ} {G H : Cell → ℝ} (eqn : G =ᵐ[μcell] H)
    (i : Fin N) (b : Cell) :
    (∀ᵐ x ∂fermionConfigMeasure S N, G ((x i).1-b) = H ((x i).1-b)) ∧
    ∀ j : Fin N, j ≠ i → ∀ᵐ x ∂fermionConfigMeasure S N,
      G ((x i).1-(x j).1) = H ((x i).1-(x j).1) := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    refine ⟨(exterior_centered_tag S i (fun _ => b) measurable_const).ae_eq_comp eqn,?_⟩
    intro j hj
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    exact (exterior_centered_tag S i (fun y => (y k).1) (measurable_fst.comp (measurable_pi_apply k))).ae_eq_comp eqn

/-- If `G = H` almost everywhere, then for almost every configuration `G` and `H` agree at all
electron–electron and electron–nucleus differences. -/
theorem radial_kernel_arguments {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G H : Cell → ℝ} (eqn : G =ᵐ[μcell] H) :
    let S := Λ.supercell l hl
    ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3),
      (∀ i j, j < i → G ((x i).1-(x j).1) = H ((x i).1-(x j).1)) ∧
      (∀ i (j : Fin 3 → Fin l) (a : M.Site), G ((x i).1-toCell (toCoord S (M.nuclearPosition l j a))) =
        H ((x i).1-toCell (toCoord S (M.nuclearPosition l j a)))) := by
  let := M.fintypeSite
  intro S
  apply Filter.Eventually.and
  · apply ae_all_iff.2; intro i; apply ae_all_iff.2; intro j
    by_cases h : j < i
    · exact ((samples (S:=S) eqn i 0).2 j h.ne).mono fun x hx _ => hx
    · exact ae_of_all _ fun _ hj => (h hj).elim
  · exact ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun a =>
      (samples (S:=S) eqn i (toCell (toCoord S (M.nuclearPosition l j a)))).1

end ThermalCrystals.Interacting
