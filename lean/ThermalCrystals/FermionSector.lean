module

public import ThermalCrystals.SupercellGeometry
public import ThermalCrystals.ReferenceMeasure

/-! The Hilbert space of `N` electrons with spin on a supercell, its antisymmetric subspace, and
the sectors with a fixed number of electrons with spin up. The measure is volume on the supercell
times counting measure on the two spin values. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ComplexInnerProductSpace

namespace ThermalCrystals

/-- The position and the spin of one electron. -/
abbrev SpaceSpin := Cell × Fin 2

/-- The positions and the spins of `N` electrons. -/
abbrev SectorConfig (N : ℕ) := Fin N → Cell × Fin 2

/-- The space `L²` of the states of one electron. -/
abbrev SpinOrbital (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

variable {S : Lattice} {N : ℕ}

theorem fermionPerm_one (f : SpaceSpinL2 S N) : fermionPerm S 1 f = f := permPull_one S f

theorem fermionPerm_mul (σ τ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N) :
    fermionPerm S (σ * τ) f = fermionPerm S σ (fermionPerm S τ f) := permPull_mul S σ τ f

theorem fermionPerm_unitary (σ : Equiv.Perm (Fin N)) (f g : SpaceSpinL2 S N) :
    inner ℂ (fermionPerm S σ f) (fermionPerm S σ g) = inner ℂ f g :=
  (fermionPerm S σ).inner_map_map f g

theorem fermionPerm_apply_ae (σ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N) :
    ⇑(fermionPerm S σ f) =ᵐ[fermionConfigMeasure S N] fun x => f (x ∘ σ) :=
  Lp.coeFn_compMeasurePreserving f (perm_preserving S σ)

theorem mem_fermionSpace (f : SpaceSpinL2 S N) :
    f ∈ FermionSpace S N ↔ ∀ σ : Equiv.Perm (Fin N),
      fermionPerm S σ f = ((Equiv.Perm.sign σ : ℤ) : ℂ) • f := by
  simp [FermionSpace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem fermionSpace_isClosed (S : Lattice) (N : ℕ) :
    IsClosed (FermionSpace S N : Set (SpaceSpinL2 S N)) := by
  unfold FermionSpace
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

instance (S : Lattice) (N : ℕ) : CompleteSpace (FermionSpace S N) :=
  (fermionSpace_isClosed S N).completeSpace_coe

/-- The sign of a permutation as a complex number. -/
abbrev permSign (σ : Equiv.Perm (Fin N)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem permSign_mul_self (σ : Equiv.Perm (Fin N)) : permSign σ * permSign σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSign, h]

theorem norm_permSign (σ : Equiv.Perm (Fin N)) : ‖permSign σ‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem measurable_upSpinCount :
    Measurable (upSpinCount : (Fin N → Cell × Fin 2) → ℕ) := by
  let spin : (Fin N → Cell × Fin 2) → (Fin N → Fin 2) := fun x i => (x i).2
  have hspin : Measurable spin :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  exact (measurable_of_finite (fun s : Fin N → Fin 2 =>
    (Finset.univ.filter fun i => s i = 0).card)).comp hspin

theorem mem_spinSector (f : SpaceSpinL2 S N) (k : ℕ) :
    f ∈ SpinSector S N k ↔ f ∈ FermionSpace S N ∧
      ∀ᵐ x ∂fermionConfigMeasure S N, upSpinCount x ≠ k → f x = 0 := Iff.rfl

theorem spinSector_isClosed (S : Lattice) (N k : ℕ) :
    IsClosed (SpinSector S N k : Set (SpaceSpinL2 S N)) := by
  apply (fermionSpace_isClosed S N).inter
  let μ := fermionConfigMeasure S N
  let E : Set (Fin N → Cell × Fin 2) := {x | upSpinCount x ≠ k}
  have hE : MeasurableSet E := (measurable_upSpinCount (N := N) (measurableSet_singleton k)).compl
  have hle : μ.restrict E ≤ (1 : ℝ≥0∞) • μ := by simp [Measure.restrict_le_self]
  let R : SpaceSpinL2 S N →L[ℝ] Lp ℂ 2 (μ.restrict E) := Lp.LpToLpOfMeasureLeSMul (by simp) hle
  have heq : (spinSupport S N k : Set (SpaceSpinL2 S N)) = (R.ker : Set _) := by
    ext f
    change (∀ᵐ x ∂μ, x ∈ E → f x = 0) ↔ R f = 0
    rw [← ae_restrict_iff' hE]
    have hc : ⇑(R f) =ᵐ[μ.restrict E] f := Lp.coeFn_LpToLpOfMeasureLeSMul _ hle f
    have hz := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ.restrict E)
    constructor
    · intro h
      exact Lp.ext ((hc.trans h).trans hz.symm)
    · intro h
      rw [h] at hc
      exact hc.symm.trans hz
  rw [heq]
  exact R.isClosed_ker

/-- The configuration with every electron translated by `t`. -/
abbrev shifted {N : ℕ} (t : Cell) (x : Fin N → Cell × Fin 2) (i : Fin N) :
    Cell × Fin 2 := (t + (x i).1, (x i).2)

theorem shift_preserving (S : Lattice) (N : ℕ) (t : Cell) :
    MeasurePreserving (shifted (N := N) t) (fermionConfigMeasure S N) (fermionConfigMeasure S N) := by
  have h : MeasurePreserving (t + ·) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_left _ t
  have hh : MeasurePreserving (t + ·) (cellMeasure S) (cellMeasure S) := h.smul_measure _
  exact measurePreserving_pi (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S) (fun _ => hh.prod
    (MeasurePreserving.id (Measure.count : Measure (Fin 2))))

/-- Translation of all electrons by `t`, as an isometry of `L²`. -/
def spatialTranslate (S : Lattice) {N : ℕ} (t : Cell) :
    SpaceSpinL2 S N →ₗᵢ[ℂ] SpaceSpinL2 S N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shift_preserving S N t)

theorem spatialTranslate_zero (f : SpaceSpinL2 S N) : spatialTranslate S 0 f = f := by
  have hz : shifted (N := N) 0 = id := by funext x i; simp [shifted]
  change Lp.compMeasurePreserving (shifted 0) _ f = f
  rw! [hz]
  exact Lp.compMeasurePreserving_id_apply f

theorem spatialTranslate_add (s t : Cell) (f : SpaceSpinL2 S N) :
    spatialTranslate S (s + t) f = spatialTranslate S s (spatialTranslate S t f) := by
  have hadd : shifted (N := N) (s + t) = shifted t ∘ shifted s := by
    funext x i
    simp [shifted, add_left_comm, add_comm]
  change Lp.compMeasurePreserving _ _ f = _
  rw! [hadd]
  exact Lp.compMeasurePreserving_comp_apply f (shift_preserving S N t) (shift_preserving S N s)

/-- Translations preserve each spin sector. -/
theorem spinSector_translate (t : Cell) (k : ℕ) {f : SpaceSpinL2 S N}
    (hf : f ∈ SpinSector S N k) : spatialTranslate S t f ∈ SpinSector S N k := by
  obtain ⟨hAlt, hspin⟩ := (mem_spinSector f k).mp hf
  apply (mem_spinSector _ _).mpr
  constructor
  · apply (mem_fermionSpace _).mpr
    intro σ
    have hcomm : fermionPerm S σ (spatialTranslate S t f) =
        spatialTranslate S t (fermionPerm S σ f) :=
      (Lp.compMeasurePreserving_comp_apply f (shift_preserving S N t) (perm_preserving S σ)).symm.trans
        (Lp.compMeasurePreserving_comp_apply f (perm_preserving S σ) (shift_preserving S N t))
    rw [hcomm, (mem_fermionSpace f).mp hAlt σ, map_smul]
  · have hshift := (shift_preserving S N t).quasiMeasurePreserving.ae hspin
    filter_upwards [hshift, Lp.coeFn_compMeasurePreserving f (shift_preserving S N t)] with x hx hy
    exact fun h => hy.trans (hx h)

end ThermalCrystals
