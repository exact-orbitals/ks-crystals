import ThermalCrystals.Ground.TwoHoleTailPhysicalSourceGrid
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralMixedSlots
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedScales
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns

/-! Complete the mixed slot at the actual pair pad. The translated
reverse cutoff and first drift are shared by the two proofs. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Both displacements are individually small. The joint displacement
is used only to compare with the next wider gate. -/
theorem physical_literal_pair_slots {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {r C α b : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y r C) (ha : 0 < α)
    (mY : MeasurableSet (ball (0:Phys) b))
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile)
    (c R : Phys) (Z ζ r_obs p q δg : ℝ) (hδg : 0 < δg)
    {top j₀ m₀ N K₂ Ncol : ℕ} {t : ℝ} (p₀ : PhysicalPairScales top b t)
    (depth : 2*N+3 ≤ top)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (hh : ‖h‖ < p₀.h₀/2) (hk : ‖k‖ < p₀.h₀/2)
    (oh : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (cₛ cₜ : ℝ) (hs : |cₛ| * ‖h‖ ≤ 1) (ks : |cₜ| * ‖k‖ ≤ 1)
    {ε E₁ Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb B : ℝ} :
    let E := conormalEvaluation Q α
    let inj := conormalEvaluation_injective Q ha
    let G := conormalTransverseChart Q ha mY
    let d := fun j : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let sg := fun j : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let J := fun j => conormalDriftRadialGate Q ha mY (d j) (sg j) p₀.pos j
    let J₂ := fun z j => conormalDriftRadialGateShift Q ha mY (d j) (sg j) p₀.pos j z
    let S := graphShift E mY η sm cp off
    let S' := graphShift E mY _ (contDiff_shift sm h) (hasCompactSupport_shift cp h) oh (-h)
    let R' := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let Dᵢ := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    let Dⱼ := driftForm E inj mY η k (contDiff_shift sm k) (hasCompactSupport_shift cp k)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E mY)) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier mY)) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E mY)
    ∀ (Cr Ci Cj Cij : PhysicalChartColumns (ipF := ip) G.kinetic Ncol)
      (s : ℕ → ConormalInteriorStep G),
      PhysicalPairPad (ipF := ip) G Cr Ci Cj Cij J (J₂ h) (J₂ k) (J₂ (h+k)) p₀.χ s
        (S h) S' (S k) R' Dᵢ Dⱼ cₛ cₜ Z ζ K₂ (2*N+4)
        Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb t B p₀.c →
      PhysicalPairSlots (ipF := ip) G Cr Ci Cj Cij J J₂ p₀.χ s S p₀.step h k cₛ cₜ Z ζ
        j₀ m₀ N K₂ ε E₁ Zmax ζmax κmax C₁ C₂ Cy Cy₂ Dcut Rb t B p₀.c := by
  intro E inj G d sg J J₂ S S' R' Dᵢ Dⱼ Cr Ci Cj Cij s pair
  refine ⟨S', R', Dᵢ, Dⱼ, pair, ?_⟩
  intro δ hd
  have small : ‖h‖+‖k‖ < p₀.h₀ := by linarith only [hh, hk]
  have key := Γ.physical_literal_mixed_slots Q ha mY ηs hηs c R Z ζ r_obs p q δg hδg
    (j₀ := j₀) (m₀ := m₀) (ε := ε) (E₁ := E₁) (N := N)
    p₀.pos p₀.width p₀.room depth η sm cp off flat h k small ok cₛ cₜ hs ks
    p₀.cuts hd p₀.step p₀.nz p₀.unit p₀.lim
  convert key using 1

end ThermalCrystals.Ground.GroundCell
