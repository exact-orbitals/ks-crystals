import ThermalCrystals.Ground.TwoHoleTailPhysicalStatementMask
import ThermalCrystals.Ground.TwoHoleJointRepresentative
import ThermalCrystals.Ground.GenericAngularEnergy

/-! Joint statement-scale readout from a localized kinetic limit. A
fine graph lift of the unmasked derivative is unnecessary here. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine TransverseDomain

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

private theorem supported_joint_rep {Q : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace Q] {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (v : Phys → supported Q mY) (hv : MemLp v 2 μ) :
    ∃ w : Phys × Phys → Q, MemLp w 2 ν ∧
      ∀ᵐ x ∂μ, ⇑((v x).val) =ᵐ[μ] fun y => w (x,y) := by
  have m : MemLp (fun x => (v x).val) 2 μ := (supported Q mY).subtypeL.comp_memLp' hv
  obtain ⟨w, _, hw, read⟩ := jointRepresentative_uncurry_holds Q (m.toLp _)
  refine ⟨w, hw, ?_⟩
  filter_upwards [read, m.coeFn_toLp] with x hx he
  change (m.toLp _) x = (v x).val at he
  rw [he] at hx
  exact hx

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δf δs Cf Cs α Δ : ℝ}
    (Qf : Γ.NormingExteriorForm hN gr X Y δf Cf)
    (Qs : Γ.NormingExteriorForm hN gr X Y δs Cs)

local notation "S" => Λ.supercell l hl
local notation "Kₛ" => ColumnSpace' S n
local notation "Hₛ" => Lp Kₛ 2 μ

/-- Use the same fine representative for the norm estimate and the
evaluation. The statement representative belongs to global product L².
The numerical bound applies on the sharp support and is independent
of the norm of the auxiliary extension. -/
theorem physical_statement_representatives (ha : 0 < α) (hΔ : 0 ≤ Δ) (shift : Cs - Cf ≤ Δ)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (v : Phys → supported Qf.Carrier mY)
    (hv : MemLp v 2 μ) (u : Phys → Hₛ)
    (read : ∀ᵐ x ∂μ, embed (conormalEvaluation Qf α) mY (v x) = u x)
    (fixed : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, twoHoleMask S n X Y δs (u x y) = u x y) :
    ∃ (w : Phys × Phys → Qf.Carrier) (z : Phys × Phys → Qs.Carrier),
      MemLp w 2 ν ∧ MemLp z 2 ν ∧ MemLp (fun p => Qs.evaluation (z p)) 2 ν ∧
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, w (x,y) = (v x).val y ∧ Qs.evaluation (z (x,y)) = u x y ∧
        ‖z (x,y)‖ ^ 2 ≤ ((1 + Δ) * α) * ‖w (x,y)‖ ^ 2 := by
  letI : TopologicalSpace.SeparableSpace Qf.Carrier :=
    separable_of_embedding Qf.evaluation (physicalEvaluation_injective Qf)
  obtain ⟨w, hw, joint⟩ := supported_joint_rep mY v hv
  obtain ⟨A, lift⟩ := physical_statement_lift Qf Qs ha
  have hz : MemLp (fun p => A (w p)) 2 ν := A.comp_memLp' hw
  refine ⟨w, fun p => A (w p), hw, hz, Qs.evaluation.comp_memLp' hz, ?_⟩
  filter_upwards [read, fixed, joint] with x hx hfix hj
  have h := embed_ae (conormalEvaluation Qf α) mY (v x)
  rw [hx] at h
  filter_upwards [h, hfix, hj] with y hy hp hw'
  have same : conormalEvaluation Qf α (w (x,y)) = u x y := by
    rw [← hw']
    exact hy.symm
  have he := lift (w (x,y)) (by rw [same]; exact hp)
  exact ⟨hw'.symm, he.trans same, physical_statement_norm Qf Qs ha hΔ shift _ _ he⟩

end ThermalCrystals.Ground.GroundCell
