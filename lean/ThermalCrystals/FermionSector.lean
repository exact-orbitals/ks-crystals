import ThermalCrystals.SupercellGeometry
import ThermalCrystals.WeakDensityFloor

/-!
# Spin sectors on a finite physical supercell

The canonical sector
uses the reduced coordinates of `Λ.supercell L hL`. Below, `S` denotes the
supercell lattice itself. The measure on its torus has mass `S.vol`, and
each spin label has counting mass one.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ComplexInnerProductSpace

namespace ThermalCrystals

/-- Product of physical spatial volume and counting measure on the two spin labels. -/
abbrev spaceSpinMeasure (S : Lattice) : Measure (Cell × Fin 2) :=
  (cellMeasure S).prod Measure.count

/-- Product measure for distinguishable space-spin coordinates on the supercell. -/
abbrev fermionConfigMeasure (S : Lattice) (N : ℕ) : Measure (Fin N → Cell × Fin 2) :=
  Measure.pi fun _ => spaceSpinMeasure S

/-- The ambient complex Hilbert space before antisymmetrization. -/
abbrev SpaceSpinL2 (S : Lattice) (N : ℕ) := Lp ℂ 2 (fermionConfigMeasure S N)

variable {S : Lattice} {N : ℕ}

/-- On configurations the left action of σ sends x to x ∘ σ⁻¹. The
pullback on wavefunctions uses its inverse, hence evaluates at x ∘ σ. -/
theorem perm_preserving (S : Lattice) (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun x : Fin N → Cell × Fin 2 => x ∘ σ)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
  measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
    σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)

private abbrev permPull (S : Lattice) (σ : Equiv.Perm (Fin N)) :
    SpaceSpinL2 S N →ₗᵢ[ℂ] SpaceSpinL2 S N :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (perm_preserving S σ)

private theorem permPull_mul (S : Lattice) (σ τ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N) :
    permPull S (σ * τ) f = permPull S σ (permPull S τ f) :=
  Lp.compMeasurePreserving_comp_apply f (perm_preserving S τ) (perm_preserving S σ)

private theorem permPull_one (S : Lattice) (f : SpaceSpinL2 S N) : permPull S 1 f = f :=
  Lp.compMeasurePreserving_id_apply f

/-- Unitary action of a particle permutation on complex L². -/
def fermionPerm (S : Lattice) (σ : Equiv.Perm (Fin N)) :
    SpaceSpinL2 S N ≃ₗᵢ[ℂ] SpaceSpinL2 S N :=
  LinearIsometryEquiv.ofSurjective (permPull S σ) fun f =>
    ⟨permPull S σ⁻¹ f, by rw [← permPull_mul, mul_inv_cancel, permPull_one]⟩

theorem fermionPerm_one (f : SpaceSpinL2 S N) : fermionPerm S 1 f = f := permPull_one S f

theorem fermionPerm_mul (σ τ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N) :
    fermionPerm S (σ * τ) f = fermionPerm S σ (fermionPerm S τ f) := permPull_mul S σ τ f

theorem fermionPerm_unitary (σ : Equiv.Perm (Fin N)) (f g : SpaceSpinL2 S N) :
    inner ℂ (fermionPerm S σ f) (fermionPerm S σ g) = inner ℂ f g :=
  (fermionPerm S σ).inner_map_map f g

theorem fermionPerm_apply_ae (σ : Equiv.Perm (Fin N)) (f : SpaceSpinL2 S N) :
    ⇑(fermionPerm S σ f) =ᵐ[fermionConfigMeasure S N] fun x => f (x ∘ σ) :=
  Lp.coeFn_compMeasurePreserving f (perm_preserving S σ)

/-- Antisymmetric L², the simultaneous sign eigenspace of all particle permutations. -/
def FermionSpace (S : Lattice) (N : ℕ) : Submodule ℂ (SpaceSpinL2 S N) :=
  ⨅ σ : Equiv.Perm (Fin N), LinearMap.ker
    ((fermionPerm S σ).toContinuousLinearEquiv.toContinuousLinearMap -
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • ContinuousLinearMap.id ℂ (SpaceSpinL2 S N)).toLinearMap

theorem mem_fermionSpace (f : SpaceSpinL2 S N) :
    f ∈ FermionSpace S N ↔ ∀ σ : Equiv.Perm (Fin N),
      fermionPerm S σ f = ((Equiv.Perm.sign σ : ℤ) : ℂ) • f := by
  simp [FermionSpace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem fermionSpace_isClosed (S : Lattice) (N : ℕ) :
    IsClosed (FermionSpace S N : Set (SpaceSpinL2 S N)) := by
  unfold FermionSpace
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

/-- Spin 0 means up. -/
def upSpinCount (x : Fin N → Cell × Fin 2) : ℕ :=
  (Finset.univ.filter fun i => (x i).2 = 0).card

private theorem measurable_upSpinCount :
    Measurable (upSpinCount : (Fin N → Cell × Fin 2) → ℕ) := by
  let spin : (Fin N → Cell × Fin 2) → (Fin N → Fin 2) := fun x i => (x i).2
  have hspin : Measurable spin :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  exact (measurable_of_finite (fun s : Fin N → Fin 2 =>
    (Finset.univ.filter fun i => s i = 0).card)).comp hspin

/-- Vanishing almost everywhere off the requested spin configurations. -/
private def spinSupport (S : Lattice) (N k : ℕ) : Submodule ℂ (SpaceSpinL2 S N) where
  carrier := {f | ∀ᵐ x ∂fermionConfigMeasure S N, upSpinCount x ≠ k → f x = 0}
  zero_mem' := (Lp.coeFn_zero ..).mono fun _ h _ => h
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hx hy hz
    intro h
    exact hz.trans (by simp [hx h, hy h])
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with x hx hy
    intro h
    simp [hy, hx h]

/-- The alternating functions with exactly k up spins. For k > N the
support condition still has a meaning and forces the zero subspace. -/
def SpinSector (S : Lattice) (N k : ℕ) : Submodule ℂ (SpaceSpinL2 S N) :=
  FermionSpace S N ⊓ spinSupport S N k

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

/-- Pullback by a simultaneous spatial shift, leaving every spin label fixed. -/
private abbrev shifted {N : ℕ} (t : Cell) (x : Fin N → Cell × Fin 2) (i : Fin N) :
    Cell × Fin 2 := (t + (x i).1, (x i).2)

private theorem shift_preserving (S : Lattice) (N : ℕ) (t : Cell) :
    MeasurePreserving (shifted (N := N) t) (fermionConfigMeasure S N) (fermionConfigMeasure S N) := by
  have h : MeasurePreserving (t + ·) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_left _ t
  have hh : MeasurePreserving (t + ·) (cellMeasure S) (cellMeasure S) := h.smul_measure _
  exact measurePreserving_pi (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S) (fun _ => hh.prod
    (MeasurePreserving.id (Measure.count : Measure (Fin 2))))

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

/-- Simultaneous translations preserve every spin sector. -/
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

alias perm_unitary := fermionPerm_unitary
alias sector_closed := spinSector_isClosed

/-! ## Opposite-spin two-electron probe -/

/-- Value of the normalized constant spatial orbital on the physical cell. -/
def constantOrbitalValue (S : Lattice) : ℂ := ((Real.sqrt S.vol)⁻¹ : ℝ)

end ThermalCrystals
