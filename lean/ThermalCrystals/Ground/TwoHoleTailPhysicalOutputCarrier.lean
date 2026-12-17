import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSlot
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputChart

/-! The carrier is selected once at regularizer one. Every subsequent
payment uses its original fine section, compared through uniqueness
of the bare form on that same chart. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δf δs Cf Cs α : ℝ}
    (Qf : Γ.NormingExteriorForm hN gr X Y δf Cf)
    (Qs : Γ.NormingExteriorForm hN gr X Y δs Cs)

local notation "S" => Λ.supercell l hl
local notation "Kₛ" => ColumnSpace' S n

theorem physical_output_carrier (ha : 0 < α) (hf : 0 ≤ Cf) (hs : 0 ≤ Cs)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {A : AngularEnergyFibre (Lp Kₛ 2 μ) (supported Qf.Carrier mY) 3}
    (emb : A.embed = embed (conormalEvaluation Qf α) mY)
    {J : PhysicalStatementGate Kₛ}
    (gate : ∀ p, ∀ᵐ y ∂μ, twoHoleMask S n X Y δs (physicalGateValue (B := Kₛ) J p y) =
      physicalGateValue (B := Kₛ) J p y)
    {χ : ℝ → ℝ} (hc : Continuous (fun x : Phys => χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (r s : ℝ) (flat : ∀ x ∈ ball (0:Phys) r, χ ‖x‖ = 1)
    {k : ℕ} {a C : ℝ} (U : Lp (Lp Kₛ 2 μ) 2 μ)
    (paid : PhysicalOutputSections A J χ U k a C) :
    PhysicalStatementSlot Qs.evaluation (J.compLp (angularTail k U)) r s a
      (max 1 ((1 + Cs) * α) * C) := by
  refine (paid 1 zero_lt_one le_rfl).elim fun D hD => ?_
  have hu := hD.1
  have hj := hD.2.1
  have hχ := hD.2.2.1
  have core (x : Phys) (hx : x ∈ ball (0:Phys) r) : D.χ ‖x‖ = 1 :=
    by rw [hχ]; exact flat x hx
  refine (physical_statement_bare Qf Qs ha hs (sub_le_self Cs hf)
    mY emb D zero_lt_one (by rw [hχ]; exact hc) (by rw [hχ]; exact cp) core
    (by rw [hj]; exact gate)).elim fun w hw => ?_
  refine hw.elim fun z hz => ?_
  have mz := hz.2.1
  have reps := hz.2.2.2
  rw [← hu, ← hj]
  refine physical_output_slot D (B := (1 + Cs) * α) (C := C)
    (mul_nonneg (add_nonneg zero_le_one hs) ha.le) r s core Qs.evaluation z mz ?_ ?_
  · filter_upwards [reps] with x hx
    filter_upwards [hx] with y hy
    exact ⟨hy.2.1, by rw [← hy.1]; exact hy.2.2⟩
  · intro δ hd small
    exact (paid δ hd small).elim fun d hdd =>
      ⟨d, hdd.1.trans hu.symm, hdd.2.1.trans hj.symm, hdd.2.2.1.trans hχ.symm, hdd.2.2.2⟩

end ThermalCrystals.Ground.GroundCell
