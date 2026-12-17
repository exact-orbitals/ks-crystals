import ThermalCrystals.Ground.TwoHoleInsertionLaw
import ThermalCrystals.Ground.TwoHoleFrozenCoulomb

/-! # Physical Coulomb law of the two-orbital trial -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

variable {S : Lattice} {n : ℕ}

/-- The spin-resolved two-packet product measure, in the exact order consumed by
`twoTagJoin`. -/
def twoHoleProductLaw (f₁ f₂ : OneMode S) (u : SpaceSpinL2 S n) :=
  ((twoHoleOrbitalLaw S f₁).prod (twoHoleOrbitalLaw S f₂)).prod (twoHoleKetLaw S u)

private theorem measurePreserving_labelledTrial (f₁ f₂ : OneMode S) (u : SpaceSpinL2 S n) :
    MeasurePreserving (twoTagJoin (n := n) rfl) (twoHoleProductLaw f₁ f₂ u)
      (twoHoleKetLaw S (insertMode S (n+1) f₁ (insertMode S n f₂ u))) :=
  (measurePreserving_twoHoleInsert f₁ (insertMode S n f₂ u)).comp
    (((MeasurePreserving.id (twoHoleOrbitalLaw S f₁)).prod (measurePreserving_twoHoleInsert f₂ u)).comp
      (measurePreserving_prodAssoc (twoHoleOrbitalLaw S f₁) (twoHoleOrbitalLaw S f₂) (twoHoleKetLaw S u)))

/-- The observable may have arbitrary pointwise values on an ambient null set. Its measurable
symmetric representative governs the physical trial law. The number-of-electrons cast and
the product of the orbitals appear explicitly. -/
theorem map_twoHoleKetLaw_physical {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : N = n+2)
    {C₁ C₂ : Set (Cell × Fin 2)} (hdis : Disjoint C₁ C₂) (f₁ f₂ : OneMode S)
    (u : FermionSpace S n) (vac₁ : VacantSpinHole C₁ u) (vac₂ : VacantSpinHole C₂ u)
    (supp₁ : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C₁ → f₁ p = 0)
    (supp₂ : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C₂ → f₂ p = 0)
    (T V : (Fin N → Cell × Fin 2) → α) (hV : Measurable V)
    (aeV : T =ᵐ[fermionConfigMeasure S N] V) (sym : ∀ (σ : Equiv.Perm (Fin N)) q, V (q ∘ σ) = V q) :
    Measure.map (fun q => T (q ∘ Fin.cast hN)) (twoHoleKetLaw S (createMode f₁ (createMode f₂ u)).val) =
      Measure.map (T ∘ twoTagJoin hN) (twoHoleProductLaw f₁ f₂ u.val) := by
  subst N
  let μ := twoHoleProductLaw f₁ f₂ u.val
  let a := (createMode f₁ (createMode f₂ u)).val
  let b := insertMode S (n+1) f₁ (insertMode S n f₂ u.val)
  have ha : T =ᵐ[twoHoleKetLaw S a] V := (withDensity_absolutelyContinuous _ _).ae_le aeV
  have hb : T =ᵐ[twoHoleKetLaw S b] V := (withDensity_absolutelyContinuous _ _).ae_le aeV
  have hj := measurePreserving_labelledTrial f₁ f₂ u.val
  have hprod := hj.quasiMeasurePreserving.ae_eq_comp hb
  change Measure.map T (twoHoleKetLaw S a) = Measure.map (T ∘ twoTagJoin (n := n) rfl) μ
  rw [Measure.map_congr ha, Measure.map_congr hprod]
  have h := map_twoHoleKetLaw_doubleCreate hdis f₁ f₂ u vac₁ vac₂ supp₁ supp₂ V hV sym
  let J (p : (Cell × Fin 2) × (Cell × Fin 2) × (Fin n → Cell × Fin 2)) :=
    tagJoin (n := n+1) rfl (p.1,tagJoin (n := n) rfl p.2)
  have hJ : Measurable J := (tagJoin (n := n+1) rfl).measurable.comp
    (measurable_fst.prodMk ((tagJoin (n := n) rfl).measurable.comp measurable_snd))
  have reassoc := measurePreserving_prodAssoc (twoHoleOrbitalLaw S f₁) (twoHoleOrbitalLaw S f₂) (twoHoleKetLaw S u.val)
  refine h.trans ?_
  change Measure.map (V ∘ J) _ = _
  rw [← reassoc.map_eq, Measure.map_map (hV.comp hJ) reassoc.measurable]
  rfl

/-- Exact pushforward law for the actual conducting-Ewald potential, with both physical
creation operators and the `N−2` spectator. It requires only vacant holes and support,
and so applies on the entire common exterior H¹ form domain. -/
theorem GroundCell.twoHoleCoulomb_trialLaw {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) {n : ℕ} (hN : M.q * l^3 = n+2)
    {C₁ C₂ : Set (Cell × Fin 2)} (hdis : Disjoint C₁ C₂) (f₁ f₂ : OneMode (Λ.supercell l hl))
    (u : FermionSpace (Λ.supercell l hl) n) (vac₁ : VacantSpinHole C₁ u) (vac₂ : VacantSpinHole C₂ u)
    (supp₁ : ∀ᵐ p ∂spaceSpinMeasure (Λ.supercell l hl), p ∉ C₁ → f₁ p = 0)
    (supp₂ : ∀ᵐ p ∂spaceSpinMeasure (Λ.supercell l hl), p ∉ C₂ → f₂ p = 0) :
    Measure.map (fun q => coulomb M l hl E.cell.green (q ∘ Fin.cast hN))
        (twoHoleKetLaw (Λ.supercell l hl) (createMode f₁ (createMode f₂ u)).val) =
      Measure.map (coulomb M l hl E.cell.green ∘ twoTagJoin hN) (twoHoleProductLaw f₁ f₂ u.val) :=
  map_twoHoleKetLaw_physical hN hdis f₁ f₂ u vac₁ vac₂ supp₁ supp₂ _ _
    (coulomb_measurable_of M l hl (evenGreen_measurable E.cell.green_eq))
    (coulomb_congr_ae M l hl (evenGreen_ae E.cell.green_eq).symm)
    (ThermalCrystals.Ground.coulomb_perm_of_even M l hl (evenGreen_neg E.cell.green_eq))

end ThermalCrystals.Ground
