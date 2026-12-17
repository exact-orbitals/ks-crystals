import ThermalCrystals.Ground.TwoHoleTailExport
import ThermalCrystals.Ground.PhysicalConormalColumn
import ThermalCrystals.Ground.GenericTwoTagExteriorOperator

/-! One linear lift for all statement-scale representatives. The
closed subspace is cut out by the sharp exterior projection. Equality
of evaluations is required only on that subspace. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine TransverseDomain PhysicalBoundary
open private mask_fixed_iff from ThermalCrystals.Ground.GenericTwoTagExteriorOperator

private theorem lift_on_fixed_space {B Q K : Type*}
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (U : B →L[ℂ] K) (P : K →L[ℂ] K) (V : Q →L[ℂ] K) (inj : Function.Injective V)
    (lift : ∀ b, P (U b) = U b → ∃ z, V z = U b) :
    ∃ A : B →L[ℂ] Q, ∀ b, P (U b) = U b → V (A b) = U b := by
  let D := (P.comp U - U).ker
  letI : CompleteSpace D := (P.comp U - U).isClosed_ker.completeSpace_coe
  have ok (b : D) : ∃ z, V z = (U.comp D.subtypeL) b := by
    have h : P (U b.val) - U b.val = 0 := b.property
    exact lift b.val (sub_eq_zero.mp h)
  obtain ⟨L, hL⟩ := lift_range_operator V inj (U.comp D.subtypeL) ok
  refine ⟨L.comp D.orthogonalProjectionOnto, ?_⟩
  intro b hb
  have mem : b ∈ D := show P (U b) - U b = 0 from sub_eq_zero.mpr hb
  let z : D := ⟨b, mem⟩
  change V (L (D.orthogonalProjectionOnto z.val)) = U z.val
  rw [D.orthogonalProjectionOnto_mem_subspace_eq_self z]
  exact hL z

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δf δs Cf Cs α : ℝ}
    (Qf : Γ.NormingExteriorForm hN gr X Y δf Cf)
    (Qs : Γ.NormingExteriorForm hN gr X Y δs Cs)

local notation "S" => Λ.supercell l hl

/-- Only exterior support changes with the hole width. All Sobolev,
kinetic summability and fermion fields come from the fine domain. -/
theorem physical_statement_domain (ha : 0 < α) (w : Qf.Carrier)
    (hfix : twoHoleMask S n X Y δs (conormalEvaluation Qf α w) = conormalEvaluation Qf α w) :
    TwoHoleFormDomain X Y δs (conormalEvaluation Qf α w) := by
  have fine := (conormalEvaluation_domain Qf ha _).mpr ⟨w, rfl⟩
  exact { fermion := fine.fermion
          memH1 := fine.memH1
          kin_summable := fine.kin_summable
          exterior := (mask_fixed_iff _).mp hfix }

/-- The form readout uses the normalized embedding of the fine chart,
whereas the conclusion uses the statement's unscaled evaluation. -/
theorem physical_statement_lift (ha : 0 < α) :
    ∃ A : Qf.Carrier →L[ℂ] Qs.Carrier, ∀ w,
      twoHoleMask S n X Y δs (conormalEvaluation Qf α w) = conormalEvaluation Qf α w →
      Qs.evaluation (A w) = conormalEvaluation Qf α w := by
  exact lift_on_fixed_space (conormalEvaluation Qf α) (twoHoleMask S n X Y δs)
    Qs.evaluation (physicalEvaluation_injective Qs)
    (fun w hw => NormingExteriorForm.exists_preimage Qs (physical_statement_domain Qf ha w hw))

/-- Compare only common vectors. The operator norm of the auxiliary
extension off the fixed subspace is absent from this bound. -/
theorem physical_statement_norm (ha : 0 < α) {Δ : ℝ} (hΔ : 0 ≤ Δ) (shift : Cs - Cf ≤ Δ)
    (w : Qf.Carrier) (v : Qs.Carrier) (read : Qs.evaluation v = conormalEvaluation Qf α w) :
    ‖v‖ ^ 2 ≤ ((1 + Δ) * α) * ‖w‖ ^ 2 := by
  let z := Real.sqrt α • w
  have same : Qs.evaluation v = Qf.evaluation z := by
    rw [read]
    exact (Qf.evaluation.map_smul_of_tower (Real.sqrt α) w).symm
  have size : ‖z‖ ^ 2 = α * ‖w‖ ^ 2 := by
    unfold z
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha.le]
  have eval : ‖Qf.evaluation z‖ ≤ ‖z‖ :=
    (Qf.evaluation.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) Qf.contractive)
  calc
    ‖v‖ ^ 2 = ‖z‖ ^ 2 + (Cs - Cf) * ‖Qf.evaluation z‖ ^ 2 :=
      NormingExteriorForm.norm_sq_eq_of_evaluation Qs Qf v z same
    _ ≤ ‖z‖ ^ 2 + Δ * ‖z‖ ^ 2 :=
      add_le_add le_rfl (mul_le_mul shift (pow_le_pow_left₀ (norm_nonneg _) eval 2)
        (sq_nonneg _) hΔ)
    _ = ((1 + Δ) * α) * ‖w‖ ^ 2 := by rw [size]; ring

end ThermalCrystals.Ground.GroundCell
