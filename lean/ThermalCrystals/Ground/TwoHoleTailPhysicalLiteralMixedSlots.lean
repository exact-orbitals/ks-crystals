import ThermalCrystals.Ground.TwoHoleTailPhysicalMixedSlot
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftPad

/-! Specialize the test and source of the mixed drift to consecutive
literal gates. The contraction shifts only the count exponent. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

theorem physical_literal_mixed_slots {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {r C α b : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y r C) (ha : 0 < α)
    (mY : MeasurableSet (ball (0:Phys) b))
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile)
    (c R : Phys) (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (width : h₀ ≤ b/32)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) {j₀ m₀ N : ℕ} (depth : 2*N+3 ≤ top)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (small : ‖h‖+‖k‖ < h₀) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (cₛ cₜ : ℝ) (hs : |cₛ| * ‖h‖ ≤ 1) (ks : |cₜ| * ‖k‖ ≤ 1)
    {χ : ℕ → ℝ → ℝ} {t c₀ ε δ E₁ : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (hδ : 0 < δ) (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0)
    (unit : ∀ m, |step m| ≤ 1) (lim : Tendsto step atTop (𝓝 0)) :
    let E := conormalEvaluation Q α
    let inj := conormalEvaluation_injective Q ha
    let G := conormalTransverseChart Q ha mY
    let d := fun j : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let sg := fun j : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let J := fun j => conormalDriftRadialGate Q ha mY (d j) (sg j) hh₀ j
    let S := graphShift E mY η sm cp off
    let T' := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let Dᵢ := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier mY)) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E mY)
    ∀ j ≤ 2*N+2, PhysicalMixedSlot (ipF := ip) G J χ j₀ m₀ N j ε δ E₁ step S (S k) T' Dᵢ cₛ cₜ := by
  intro E inj G d sg J S T' Dᵢ j hj
  let T := fun n : ℕ => twoHoleColumnMult (Λ.supercell l hl)
    (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(n:ℝ)/2) δg n)
  let L := twoHoleColumnMult (Λ.supercell l hl)
    (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs 0 (-1/2) δg j)
  have factor : (T j).adjoint = T j ∧ (∀ v, L (T (j+1) v) = T j v) ∧ ‖L‖ ≤ 1 :=
    Γ.physical_literal_mixed_factor ηs hηs c R Z ζ r_obs p q δg hδg j
  intro Ncol
  have key := physical_mixed_slot E inj mY (Ncol := Ncol) (j₀ := j₀) (m₀ := m₀) (N := N)
    (ε := ε) (E₁ := E₁)
    hh₀ width room depth j hj η sm cp off flat h k small ok (T j) (T (j+1)) L factor
    cₛ cₜ hs ks J
    (plateau_conormalGate_value_ae Q ha mY (d j) (sg j)
      (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2)
    (plateau_conormalGate_value_ae Q ha mY (d (j+1)) (sg (j+1))
      (rootRadialCut h₀ (j+1)) (radial_pad_smooth hh₀ (j+1)).1 (radial_pad_smooth hh₀ (j+1)).2)
    cuts hδ step nz unit lim
  convert key using 1

end ThermalCrystals.Ground.GroundCell
