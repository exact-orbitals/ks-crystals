import ThermalCrystals.Ground.TwoHoleTailPhysicalStatementSection
import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-! Remove the positive angular regularizer on a compact output
plateau. A second copy of the x cutoff makes the scalar bounded. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    {ny k : ℕ} {a δ : ℝ} {A : AngularEnergyFibre H Q ny}

def physicalBareForm (D : AngularEnergySection A k a δ) (x : Phys) : Q :=
  (D.χ ‖x‖ * (angularWeight a δ ‖x‖)⁻¹) • D.formRep x

theorem physical_bare_form_mem (D : AngularEnergySection A k a δ) (hδ : 0 < δ)
    (hc : Continuous (fun x : Phys => D.χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => D.χ ‖x‖)) :
    MemLp (physicalBareForm D) 2 μ := by
  let g := fun x : Phys => (angularWeight a δ ‖x‖)⁻¹
  have cg : Continuous g := ((weight_continuous a hδ).comp continuous_norm).inv₀
    (fun x => (angularWeight_pos a hδ ‖x‖).ne')
  have m : MemLp ((fun x : Phys => D.χ ‖x‖) * g) ⊤ μ :=
    (hc.mul cg).memLp_top_of_hasCompactSupport (cp.mul_right (f' := g)) μ
  exact m.smul (r := 2) D.form_mem

theorem physical_bare_form_read (D : AngularEnergySection A k a δ) (hδ : 0 < δ) :
    ∀ᵐ x ∂μ, A.embed (physicalBareForm D x) =
      (D.χ ‖x‖) ^ 2 • D.J (angularTail k D.u x) := by
  filter_upwards [D.form_coe, D.J.coeFn_compLp (angularTail k D.u)] with x hv hj
  unfold physicalBareForm
  rw [A.embed.map_smul_of_tower, hv, localizedTail, hj, Complex.coe_smul, smul_smul]
  have cancel : D.χ ‖x‖ * (angularWeight a δ ‖x‖)⁻¹ *
      (angularWeight a δ ‖x‖ * D.χ ‖x‖) = (D.χ ‖x‖) ^ 2 := by
    rw [mul_assoc, ← mul_assoc (angularWeight a δ ‖x‖)⁻¹, inv_mul_cancel₀
      (angularWeight_pos a hδ ‖x‖).ne', one_mul, sq]
  rw [cancel]

/-- A single representative suffices as the angular regularizer varies,
even when the section was selected independently at each parameter. -/
theorem physical_bare_form_unique {a' δ' : ℝ} (D : AngularEnergySection A k a δ)
    (D' : AngularEnergySection A k a' δ') (hδ : 0 < δ) (hδ' : 0 < δ')
    (hu : D.u = D'.u) (hJ : D.J = D'.J) (hχ : D.χ = D'.χ) :
    physicalBareForm D =ᵐ[μ] physicalBareForm D' := by
  filter_upwards [physical_bare_form_read D hδ, physical_bare_form_read D' hδ'] with x hx hy
  apply A.injective
  rw [hx, hy, hu, hJ, hχ]

private theorem bare_section_data (E : Q →L[ℂ] H) (emb : A.embed = E)
    (D : AngularEnergySection A k a δ) (hδ : 0 < δ)
    (P : H → Prop) (gate : ∀ p, P (D.J p)) {r : ℝ}
    (flat : ∀ x ∈ ball (0:Phys) r, D.χ ‖x‖ = 1) :
    ∃ u : Phys → H, (∀ᵐ x ∂μ, E (physicalBareForm D x) = u x) ∧
      (∀ᵐ x ∂μ, P (u x)) ∧ ∀ x ∈ ball (0:Phys) r, u x = D.J (angularTail k D.u x) := by
  refine ⟨fun x => (D.χ ‖x‖) ^ 2 • D.J (angularTail k D.u x), ?_, ?_, ?_⟩
  · filter_upwards [physical_bare_form_read D hδ] with x hx
    exact (congrArg (fun L : Q →L[ℂ] H => L (physicalBareForm D x)) emb.symm).trans hx
  · filter_upwards with x
    let c := (D.χ ‖x‖) ^ 2
    let p := angularTail k D.u x
    have same : c • D.J p = D.J (c • p) := (D.J.map_smul_of_tower c p).symm
    exact Eq.mpr (congrArg P same) (gate (c • p))
  · intro x hx
    simp only [flat x hx, one_pow, one_smul]

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine TransverseDomain

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δf δs Cf Cs α Δ : ℝ}
    (Qf : Γ.NormingExteriorForm hN gr X Y δf Cf)
    (Qs : Γ.NormingExteriorForm hN gr X Y δs Cs)

local notation "S" => Λ.supercell l hl
local notation "Kₛ" => ColumnSpace' S n
local notation "Hₛ" => Lp Kₛ 2 μ

private theorem bare_lift_on_plateau {B F S₁ : Type} [NormedAddCommGroup B]
    [NormedAddCommGroup F] [NormedAddCommGroup S₁]
    (ev : S₁ → B) (q : Phys → Phys → F) (u v : Phys → Lp B 2 μ) (r C : ℝ)
    (plateau : ∀ x ∈ ball (0:Phys) r, u x = v x)
    (lift : ∃ (w : Phys × Phys → F) (z : Phys × Phys → S₁),
      MemLp w 2 ν ∧ MemLp z 2 ν ∧ MemLp (fun p => ev (z p)) 2 ν ∧
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, w (x,y) = q x y ∧ ev (z (x,y)) = u x y ∧
        ‖z (x,y)‖ ^ 2 ≤ C * ‖w (x,y)‖ ^ 2) :
    ∃ (w : Phys × Phys → F) (z : Phys × Phys → S₁),
      MemLp w 2 ν ∧ MemLp z 2 ν ∧ MemLp (fun p => ev (z p)) 2 ν ∧
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, w (x,y) = q x y ∧
        (x ∈ ball (0:Phys) r → ev (z (x,y)) = lpValue (B := B) (v x) y) ∧
        ‖z (x,y)‖ ^ 2 ≤ C * ‖w (x,y)‖ ^ 2 := by
  refine lift.elim fun w hw => hw.elim fun z hz => ⟨w, z, hz.1, hz.2.1, hz.2.2.1, ?_⟩
  filter_upwards [hz.2.2.2] with x hx
  filter_upwards [hx] with y hy
  exact ⟨hy.1, fun inside => hy.2.1.trans
    (congrArg (fun p : Lp B 2 μ => lpValue (B := B) p y) (plateau x inside)), hy.2.2⟩

/-- The output is globally square integrable. Inside the plateau the
evaluation is the actual angular tail under the kinetic gate, with no
regularization factor. -/
theorem physical_statement_bare (ha : 0 < α) (hΔ : 0 ≤ Δ) (shift : Cs - Cf ≤ Δ)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) {ny k : ℕ} {a δ r : ℝ}
    {A : AngularEnergyFibre Hₛ (supported Qf.Carrier mY) ny}
    (emb : A.embed = embed (conormalEvaluation Qf α) mY)
    (D : AngularEnergySection A k a δ) (hδ : 0 < δ)
    (hc : Continuous (fun x : Phys => D.χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => D.χ ‖x‖))
    (flat : ∀ x ∈ ball (0:Phys) r, D.χ ‖x‖ = 1)
    (gate : ∀ p : Hₛ, ∀ᵐ y ∂μ, twoHoleMask S n X Y δs
      (physicalGateValue (B := Kₛ) D.J p y) = physicalGateValue (B := Kₛ) D.J p y) :
    ∃ (w : Phys × Phys → Qf.Carrier) (z : Phys × Phys → Qs.Carrier),
      MemLp w 2 ν ∧ MemLp z 2 ν ∧ MemLp (fun p => Qs.evaluation (z p)) 2 ν ∧
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, w (x,y) = (physicalBareForm D x).val y ∧
        (x ∈ ball (0:Phys) r → Qs.evaluation (z (x,y)) =
          physicalGateValue (B := Kₛ) D.J (angularTail k D.u x) y) ∧
        ‖z (x,y)‖ ^ 2 ≤ ((1 + Δ) * α) * ‖w (x,y)‖ ^ 2 := by
  let fixed : Hₛ → Prop := fun p => ∀ᵐ y ∂μ,
    twoHoleMask S n X Y δs (lpValue (B := Kₛ) p y) = lpValue (B := Kₛ) p y
  refine (bare_section_data (H := Hₛ) (Q := ↥(supported Qf.Carrier mY))
    (embed (conormalEvaluation Qf α) mY) emb D hδ fixed gate flat).elim fun u data => ?_
  exact bare_lift_on_plateau (B := Kₛ) (F := Qf.Carrier) (S₁ := Qs.Carrier) Qs.evaluation
    (fun x y => (physicalBareForm D x).val y) u (fun x => D.J (angularTail k D.u x))
    r ((1 + Δ) * α) data.2.2
    (physical_statement_representatives Qf Qs ha hΔ shift mY
      (physicalBareForm D) (physical_bare_form_mem D hδ hc cp) u data.1 data.2.1)

end ThermalCrystals.Ground.GroundCell
