import ThermalCrystals.Ground.LocalGateHole
import ThermalCrystals.Ground.LocalGateBarrier
import ThermalCrystals.Ground.DetectorLocal

/-! The late detector and its operator image on the exact tested hole. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- Apply to the same test in testAt. Both physical columns are unchanged,
with the same graph relation when tested on the smaller form domain. -/
theorem retained_at_two {hn : M.q*l^3 = n+2} {gr : GreenLocalRepresentative S E.cell.green}
    {X Y : Cell} {s β C K τ ε U : ℝ} {f : Fin 2 → Rep n} {v w : ColumnSpace' S n}
    (hs : 0 < s) (hb : β ≤ s/2) (hK : 0 < K)
    (Q : E.NormingExteriorForm hn gr X Y (β/(l:ℝ)) C)
    (t : PhysicalNormingTest Q (16*s/(l:ℝ)) K τ ε U f v w) :
    let σ := 2*s/(l:ℝ)
    let χ := LocalGate.physical X Y s l K f
    ∃ R : E.NormingExteriorForm hn gr X Y σ C, ∃ i : R.Carrier →ₗᵢ[ℂ] Q.Carrier,
      ∃ a b : R.Carrier, (∀ z, Q.evaluation (i z) = R.evaluation z) ∧
        i a = t.test ∧ i b = t.image ∧
        R.evaluation a = Q.evaluation t.test ∧ R.evaluation b = Q.evaluation t.image ∧
        (∀ z, inner ℂ a z = inner ℂ (R.evaluation b) (R.evaluation z)) ∧
        twoHoleSmoothMask S n X Y σ (R.evaluation a) = R.evaluation a ∧
        twoHoleSmoothMask S n X Y σ (R.evaluation b) = R.evaluation b ∧
        (∀ᵐ p ∂columnMeasure' S n, R.evaluation a p ≠ 0 ∨ R.evaluation b p ≠ 0 →
          LocalGate.terminal χ p.2.2.2 = 1) ∧
        (∀ z : Q.Carrier, (∀ᵐ p ∂columnMeasure' S n, Q.evaluation z p ≠ 0 → 0 < χ p.2.2.2) →
          twoHoleSmoothMask S n X Y σ (Q.evaluation z) = Q.evaluation z ∧
          TwoHoleFormDomain X Y σ (Q.evaluation z) ∧ ∃ y, i y = z) := by
  intro σ χ
  obtain ⟨R,i,ev,inside⟩ := E.retained_test_hole hs hb Q
  have one : ∀ᵐ p ∂columnMeasure' S n, Q.evaluation t.test p ≠ 0 ∨ Q.evaluation t.image p ≠ 0 →
      χ p.2.2.2 = 1 := by
    filter_upwards [t.support] with p hp
    intro h
    exact LocalGate.test_one hl hs hK f p (hp h).1 (hp h).2.1
  obtain ⟨ha,_,a,ea⟩ := inside K f t.test
    (one.mono fun _ h nz => zero_lt_one.trans_eq (h (Or.inl nz)).symm)
  obtain ⟨hb',_,b,eb⟩ := inside K f t.image
    (one.mono fun _ h nz => zero_lt_one.trans_eq (h (Or.inr nz)).symm)
  have va : R.evaluation a = Q.evaluation t.test := by rw [←ev,ea]
  have vb : R.evaluation b = Q.evaluation t.image := by rw [←ev,eb]
  refine ⟨R,i,a,b,ev,ea,eb,va,vb,?_,?_,?_,?_,inside K f⟩
  · intro z
    rw [←i.inner_map_map,ea,t.graph,ev,vb]
  · rw [va]
    exact ha
  · rw [vb]
    exact hb'
  · rw [va,vb]
    exact one.mono fun _ h nz => LocalGate.terminal_one (h nz)

end ThermalCrystals.Ground.GroundCell
