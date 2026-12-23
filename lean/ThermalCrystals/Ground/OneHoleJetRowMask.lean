module

public import ThermalCrystals.Ground.OneTagRow
public import Mathlib.Analysis.Normed.Operator.Banach
public import ThermalCrystals.Ground.OneHoleJetTop

/-! A symmetric smooth spectator multiplier preserves the one-hole form domain and acts as a bounded
mask on the realized form space. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground

open ColumnRegularity SmoothMultiplier

namespace NormingFormRealization

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {domain : Set K} {pair : K → K → ℂ} (Q : NormingFormRealization K domain pair)

/-- The linear lift of an ambient operator that preserves the realized domain. -/
def liftLinear (T : K →L[ℂ] K) (hT : ∀ f, T (Q.evaluation f) ∈ Set.range Q.evaluation) :
    Q.Carrier →ₗ[ℂ] Q.Carrier :=
  ((LinearEquiv.ofInjective Q.evaluation.toLinearMap Q.evaluation_injective).symm.toLinearMap).comp
    ({ toFun := fun f => ⟨T (Q.evaluation f), hT f⟩
       map_add' := fun f g => Subtype.ext (by simp only [map_add, Submodule.coe_add])
       map_smul' := fun a f => Subtype.ext (by
        simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]) } :
      Q.Carrier →ₗ[ℂ] LinearMap.range Q.evaluation.toLinearMap)

omit [CompleteSpace K] in
theorem evaluation_liftLinear (T : K →L[ℂ] K)
    (hT : ∀ f, T (Q.evaluation f) ∈ Set.range Q.evaluation) (f : Q.Carrier) :
    Q.evaluation (Q.liftLinear T hT f) = T (Q.evaluation f) := by
  let e := LinearEquiv.ofInjective Q.evaluation.toLinearMap Q.evaluation_injective
  let y : LinearMap.range Q.evaluation.toLinearMap := ⟨T (Q.evaluation f), hT f⟩
  have h := congrArg Subtype.val (e.apply_symm_apply y)
  rw [LinearEquiv.ofInjective_apply] at h
  exact h

/-- **Closed-graph lift.** An ambient operator preserving the realized domain is a
continuous operator of the realization carrier. -/
def liftCLM (T : K →L[ℂ] K) (hT : ∀ f, T (Q.evaluation f) ∈ Set.range Q.evaluation) :
    Q.Carrier →L[ℂ] Q.Carrier :=
  ⟨Q.liftLinear T hT, by
    apply LinearMap.continuous_of_isClosed_graph
    have hset : ((Q.liftLinear T hT).graph : Set (Q.Carrier × Q.Carrier)) =
        (fun p : Q.Carrier × Q.Carrier => Q.evaluation p.2 - T (Q.evaluation p.1)) ⁻¹' {0} := by
      ext ⟨f, h⟩
      rw [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
      constructor
      · intro e
        rw [e]
        exact Q.evaluation_liftLinear T hT f
      · intro e
        exact Q.evaluation_injective (e.trans (Q.evaluation_liftLinear T hT f).symm)
    rw [hset]
    exact isClosed_singleton.preimage
      ((Q.evaluation.continuous.comp continuous_snd).sub
        ((T.continuous.comp Q.evaluation.continuous).comp continuous_fst))⟩

omit [CompleteSpace K] in
@[simp] theorem evaluation_liftCLM (T : K →L[ℂ] K)
    (hT : ∀ f, T (Q.evaluation f) ∈ Set.range Q.evaluation) (f : Q.Carrier) :
    Q.evaluation (Q.liftCLM T hT f) = T (Q.evaluation f) :=
  Q.evaluation_liftLinear T hT f

end NormingFormRealization

section Gate

variable {S : Lattice} {n : ℕ}

/-- A real spectator multiplier as a bounded self-adjoint operator of the column space. -/
def columnMultCLM (S : Lattice) (n : ℕ) (gate : Rep n) : ColumnSpace S n →L[ℂ] ColumnSpace S n :=
  spectatorMul S n (fun p => gate p.2.2)

theorem measurable_symbol (gate : Rep n) :
    Measurable (fun p : ColumnIndex n => gate p.2.2) :=
  gate.continuous.measurable.comp (measurable_snd.comp measurable_snd)

theorem abs_symbol_le (gate : Rep n) (p : ColumnIndex n) : |gate p.2.2| ≤ ‖gate‖ := by
  simpa only [Real.norm_eq_abs] using gate.norm_coe_le_norm p.2.2

theorem columnMultCLM_apply (gate : Rep n) (v : ColumnSpace S n) : columnMultCLM S n gate v = columnMult S gate v := by
  apply Lp.ext
  filter_upwards [spectatorMul_coe (S := S) (measurable_symbol gate) (abs_symbol_le gate) v,
    columnMult_ae (S := S) gate v] with p h₁ h₂
  rw [columnMultCLM, h₁, h₂]

theorem columnMultCLM_adjoint (gate : Rep n) : (columnMultCLM S n gate).adjoint = columnMultCLM S n gate :=
  (isSelfAdjoint_spectatorMul (S := S) (measurable_symbol gate) (abs_symbol_le gate)).adjoint_eq

end Gate

section Mask

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- A permutation-symmetric C¹ spectator multiplier preserves the realized one-hole form domain. -/
theorem columnMult_preserves_range {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q)
    (f : Q.Carrier) :
    columnMultCLM (Λ.supercell l hl) (spectators M l) gate (Q.evaluation f) ∈ Set.range Q.evaluation := by
  rw [Q.range_eq, columnMultCLM_apply]
  have hf : Q.evaluation f ∈ {v | OneHoleFormDomain z width v} :=
    (Set.ext_iff.mp Q.range_eq _).mp (Set.mem_range_self f)
  exact OneHoleFormDomain.mult hf d sym

/-- The spectator multiplier lifted to the realization carrier. -/
def multForm {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) :
    Q.Carrier →L[ℂ] Q.Carrier :=
  Q.liftCLM (columnMultCLM _ _ gate) (columnMult_preserves_range Q d sym)

theorem evaluation_multForm {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) (f : Q.Carrier) :
    Q.evaluation (multForm Q d sym f) = columnMult _ gate (Q.evaluation f) := by
  rw [multForm, NormingFormRealization.evaluation_liftCLM, columnMultCLM_apply]

/-- The spectator multiplier as a mask of the scaled one-tag chart. -/
def multMask {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) :
    (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).Mask :=
  AngularChartDomain.oneTagMask (multForm Q d sym) (columnMultCLM _ _ gate)
    (fun q => by
      simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, evaluation_multForm, columnMultCLM_apply])
    (columnMultCLM_adjoint gate)

theorem multMask_value {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    (multMask Q inj d sym).value v = columnMult _ gate v :=
  columnMultCLM_apply gate v

theorem multMask_form {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) (f : Q.Carrier) :
    Q.evaluation ((multMask Q inj d sym).form f) = columnMult _ gate (Q.evaluation f) :=
  evaluation_multForm Q d sym f

end Mask

end ThermalCrystals.Ground
