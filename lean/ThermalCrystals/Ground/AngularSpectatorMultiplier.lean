module

public import ThermalCrystals.Ground.TwoTagExteriorCutoff

/-! # Two-hole spectator multiplication on a closed form realization -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground.ColumnRegularity.TransverseDomain

/-- A kinetic operator preserving the range of a Banach form embedding acts
continuously on the form space, by its closed graph. -/
theorem lift_range_operator {B Q K : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (E : Q →L[ℂ] K) (inj : Function.Injective E)
    (T : B →L[ℂ] K) (preserves : ∀ q, ∃ z, E z=T q) :
    ∃ A : B →L[ℂ] Q, ∀ q, E (A q)=T q := by
  choose a ha using preserves
  let L : B →ₗ[ℂ] Q := {
    toFun := a
    map_add' := fun x y => inj (by rw [ha,map_add,map_add,ha,ha])
    map_smul' := fun c x => inj (by change E (a (c • x))=E (c • a x); rw [ha,map_smul,map_smul,ha]) }
  have eqn : (L.graph : Set (B × Q)) = {p | E p.2 = T p.1} := by
    ext p
    rw [SetLike.mem_coe,LinearMap.mem_graph_iff,Set.mem_ofPred_eq,←ha]
    exact inj.eq_iff.symm
  refine ⟨ContinuousLinearMap.ofIsClosedGraph (g:=L) (eqn ▸ ?_),ha⟩
  exact isClosed_eq (E.continuous.comp continuous_snd) (T.continuous.comp continuous_fst)

open Interacting SmoothMultiplier

/-- The symmetric spectator multiplier acts on *any* complete realization
of the exterior form with the stated evaluation range. No uniform bound on
the realization norm or on the fixed-system kinetic multiplier is assumed. -/
theorem lift_twoHole_spectator {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ}
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] ColumnSpace' S n) (inj : Function.Injective E)
    (range : ∀ v, TwoHoleFormDomain c R δ v ↔ ∃ q, E q=v)
    {g : Rep n} (D : FirstDerivatives S g) (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q) :
    ∃ A : Q →L[ℂ] Q, ∀ q, E (A q) = twoHoleColumnMult S g (E q) :=
  lift_range_operator E inj ((twoHoleColumnMult S g).comp E) fun q =>
    (range _).mp (((range _).mpr ⟨q,rfl⟩).mult D symm)

end ThermalCrystals.Ground.ColumnRegularity.TransverseDomain
