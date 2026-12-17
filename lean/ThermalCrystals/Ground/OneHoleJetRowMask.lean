import ThermalCrystals.Ground.OneHoleJetRowStatements
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Spectator gates as masks of the one-tag chart (row step R3)

A continuous operator of the ambient column space that preserves the realized form
domain lifts to a continuous operator of the realization carrier, by the closed graph
theorem. A spectator gate with continuous first derivatives preserves the one-hole form
domain, so it defines a mask of the one-tag chart whose value is the gate itself.
-/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground

open ColumnEngine GateKinetic

namespace NormingFormRealization

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {domain : Set K} {pair : K → K → ℂ} (Q : NormingFormRealization K domain pair)

omit [CompleteSpace K] in
/-- The evaluation of a realization is injective: its carrier norm is the form norm. -/
theorem evaluation_injective' : Function.Injective Q.evaluation := by
  intro a b h
  have hz : Q.evaluation (a - b) = 0 := by rw [map_sub, h, sub_self]
  have h0 : inner ℂ (a - b) (a - b) = pair 0 0 := by rw [Q.represents, hz]
  have h00 : inner ℂ (0 : Q.Carrier) 0 = pair 0 0 := by
    rw [Q.represents, map_zero]
  rw [← h00, inner_zero_left, inner_self_eq_zero] at h0
  exact sub_eq_zero.mp h0

/-- The linear lift of an ambient operator that preserves the realized domain. -/
def liftLinear (T : K →L[ℂ] K) (hT : ∀ f, T (Q.evaluation f) ∈ Set.range Q.evaluation) :
    Q.Carrier →ₗ[ℂ] Q.Carrier :=
  ((LinearEquiv.ofInjective Q.evaluation.toLinearMap Q.evaluation_injective').symm.toLinearMap).comp
    ({ toFun := fun f => ⟨T (Q.evaluation f), hT f⟩
       map_add' := fun f g => Subtype.ext (by simp only [map_add, Submodule.coe_add])
       map_smul' := fun a f => Subtype.ext (by
        simp only [map_smul, Submodule.coe_smul, RingHom.id_apply]) } :
      Q.Carrier →ₗ[ℂ] LinearMap.range Q.evaluation.toLinearMap)

omit [CompleteSpace K] in
theorem evaluation_liftLinear (T : K →L[ℂ] K)
    (hT : ∀ f, T (Q.evaluation f) ∈ Set.range Q.evaluation) (f : Q.Carrier) :
    Q.evaluation (Q.liftLinear T hT f) = T (Q.evaluation f) := by
  let e := LinearEquiv.ofInjective Q.evaluation.toLinearMap Q.evaluation_injective'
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
        exact Q.evaluation_injective' (e.trans (Q.evaluation_liftLinear T hT f).symm)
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

/-- A spectator gate as a bounded self-adjoint operator of the column space. -/
def gateCLM (S : Lattice) (n : ℕ) (gate : Rep n) : ColumnSpace S n →L[ℂ] ColumnSpace S n :=
  spectatorMul S n (fun p => gate p.2.2)

theorem measurable_gate (gate : Rep n) :
    Measurable (fun p : ColumnIndex n => gate p.2.2) :=
  gate.continuous.measurable.comp (measurable_snd.comp measurable_snd)

theorem abs_gate_le (gate : Rep n) (p : ColumnIndex n) : |gate p.2.2| ≤ ‖gate‖ := by
  simpa only [Real.norm_eq_abs] using gate.norm_coe_le_norm p.2.2

theorem gateCLM_apply (gate : Rep n) (v : ColumnSpace S n) : gateCLM S n gate v = columnMult S gate v := by
  apply Lp.ext
  filter_upwards [spectatorMul_coe (S := S) (measurable_gate gate) (abs_gate_le gate) v,
    columnMult_ae (S := S) gate v] with p h₁ h₂
  rw [gateCLM, h₁, h₂]

theorem gateCLM_adjoint (gate : Rep n) : (gateCLM S n gate).adjoint = gateCLM S n gate :=
  (isSelfAdjoint_spectatorMul (S := S) (measurable_gate gate) (abs_gate_le gate)).adjoint_eq

end Gate

section Mask

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- A gate with continuous first derivatives and spectator permutation symmetry preserves
every one-hole realized domain, so it lifts to the realization carrier. -/
theorem gate_preserves_range {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q)
    (f : Q.Carrier) :
    gateCLM (Λ.supercell l hl) (spectators M l) gate (Q.evaluation f) ∈ Set.range Q.evaluation := by
  rw [Q.range_eq, gateCLM_apply]
  have hf : Q.evaluation f ∈ {v | OneHoleFormDomain z width v} :=
    (Set.ext_iff.mp Q.range_eq _).mp (Set.mem_range_self f)
  exact OneHoleFormDomain.mult hf d sym

/-- The gate on the realization carrier. -/
def gateForm {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) :
    Q.Carrier →L[ℂ] Q.Carrier :=
  Q.liftCLM (gateCLM _ _ gate) (gate_preserves_range Q d sym)

theorem evaluation_gateForm {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) (f : Q.Carrier) :
    Q.evaluation (gateForm Q d sym f) = columnMult _ gate (Q.evaluation f) := by
  rw [gateForm, NormingFormRealization.evaluation_liftCLM, gateCLM_apply]

/-- **The gate mask (R3).** The spectator gate as a mask of the scaled one-tag chart. -/
def gateMask {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) :
    (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).Mask :=
  AngularChartDomain.oneTagMask (gateForm Q d sym) (gateCLM _ _ gate)
    (fun q => by
      simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, evaluation_gateForm, gateCLM_apply])
    (gateCLM_adjoint gate)

theorem gateMask_value {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    (gateMask Q inj d sym).value v = columnMult _ gate v :=
  gateCLM_apply gate v

theorem gateMask_form {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell} {width shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g z width shift)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)) {gate : Rep (spectators M l)}
    (d : FirstDerivatives (Λ.supercell l hl) gate)
    (sym : ∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) (f : Q.Carrier) :
    Q.evaluation ((gateMask Q inj d sym).form f) = columnMult _ gate (Q.evaluation f) :=
  evaluation_gateForm Q d sym f

end Mask

end ThermalCrystals.Ground
