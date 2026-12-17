import ThermalCrystals.Ground.TwoHoleTailPhysicalRadialCaps
import ThermalCrystals.Ground.TwoHoleTailPhysicalPlainQuotient
import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate
import ThermalCrystals.Ground.TwoHoleTailPhysicalUniformDom

/-! Choose a single Bd before the cell for the three displaced
masks and both finite quotient stages. Specialize the graph norm
and the plain quotient at the same kinetic projection. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {b : ℝ} (mY : MeasurableSet (ball (0:Phys) b))

local notation "Gₛ" => (supportedChart E inj mY)

theorem physical_supported_radial_caps
    (J : ℕ → (Gₛ).Mask) (J₂ : Phys → ℕ → (Gₛ).Mask)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0)
    {χ : ℕ → ℝ → ℝ} {top : ℕ} {r c h₀ Bd α : ℝ}
    (cuts : PhysicalRootCutoffs top r c χ) (hh₀ : 0 < h₀) (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (T : ℕ → K →L[ℂ] K)
    (read : ∀ j u, ⇑((J j).value u) =ᵐ[μ] fun y => rootRadialCut h₀ j y • T j (u y))
    (gate : ∀ (i : Fin 3) (t : ℝ), ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀ →
      ∀ j v, ‖(J j).value (yQuot i t v)‖ ≤ ‖yQuot i t ((J (j+1)).value v)‖)
    (hBd : 0 ≤ Bd) (emb : ‖(Gₛ).embed‖^2 ≤ α)
    (dom : ∀ h : Phys, ‖h‖ < h₀ → ∀ j ≤ top,
      ScaledMaskDom (J₂ h j).full (J (j+1)).full (χ j) (χ (j+1)) Bd) :
    PhysicalRadialCaps
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q mY)) (K := K) (embed E mY))
      Gₛ J (fun h j => (J₂ h j).full) (graphShift E mY η sm cp off)
      η (cutMul η sm cp) χ top h₀ Bd α := by
  let V := ↥(graph (embed E mY))
  let H := Lp K 2 μ
  let G : AngularChartDomain V (supported Q mY) H 3 := Gₛ
  letI ip : InnerProductSpace ℂ V :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q mY)) (K := K) (embed E mY)
  letI : TopologicalSpace.SeparableSpace V :=
    @separable_of_embedding V H _ ip _ _ _ _ _ G.kinetic (G.embed_inj.comp G.spec_inj)
  exact physical_radial_caps (ipF := ip) Gₛ J (fun h j => (J₂ h j).full)
    (graphShift E mY η sm cp off) η (cutMul η sm cp)
    (fun h => graphShift_kinetic E mY η sm cp off h inj) cuts hh₀ room flat T read
    (chart_norming (embed E mY) (embed_injective E inj mY))
    (fun i t nz z => physical_plain_quotient_le_mass E inj mY z i t nz)
    gate hBd emb dom

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Keep p, q, the root, the word, the regularizer and both steps
inside the uniform bound. A single application supplies h, k and h+k
by the strict half-width choices. -/
theorem physical_literal_caps {Λ : Lattice} (M : NeutralMotif Λ)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile)
    (r_obs δg : ℝ) (hδg : 0 < δg) (top : ℕ)
    {α h₀ b A : ℝ} (ha : 0 < α) (hh₀ : 0 < h₀) (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A) :
    ∃ Bd ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      {hN : M.q*l^3 = (M.q*l^3-2)+2}
      {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {X Y : Cell} {width C : ℝ}
      (Q : Γ.NormingExteriorForm hN gr X Y width C) (mY : MeasurableSet (ball (0:Phys) b))
      (c R : Phys) (Z ζ p q : ℝ) {χ : ℕ → ℝ → ℝ} {r c₀ : ℝ},
      PhysicalRootCutoffs top r c₀ χ →
      ∀ (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
        (off : ∀ y ∉ ball (0:Phys) b, η y = 0),
      EqOn η (fun _ => 1) (ball (0:Phys) (b/2)) →
      let E := conormalEvaluation Q α
      let d := fun j : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
      let sg := fun j : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
      let J := fun j => conormalDriftRadialGate Q ha mY (d j) (sg j) hh₀ j
      let J₂ := fun h j => conormalDriftRadialGateShift Q ha mY (d j) (sg j) hh₀ j h
      PhysicalRadialCaps
        (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
          (Q := ↥(supported Q.Carrier mY)) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
          (embed E mY))
        (conormalTransverseChart Q ha mY) J (fun h j => (J₂ h j).full)
        (graphShift E mY η sm cp off) η (cutMul η sm cp) χ top h₀ Bd α := by
  have budget := physical_uniform_radial_dom M ηs hηs r_obs δg hδg top ha hh₀ bound
  let Bd : ℝ := budget.choose
  have hBd : 0 ≤ Bd := budget.choose_spec.1
  have threshold := budget.choose_spec.2
  let L : ℕ := threshold.choose
  have dom := threshold.choose_spec
  refine ⟨Bd, hBd, L, ?_⟩
  intro l hlL hl Γ hN gr X Y width C Q mY c R Z ζ p q χ r c₀ cuts η sm cp off flat E d sg J J₂
  let T := fun j : ℕ => twoHoleColumnMult (Λ.supercell l hl)
    (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(j:ℝ)/2) δg j)
  exact physical_supported_radial_caps E (conormalEvaluation_injective Q ha) mY J J₂
    η sm cp off cuts hh₀ room flat T
    (fun j => plateau_conormalGate_value_ae Q ha mY (d j) (sg j)
      (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2)
    (Γ.physical_literal_quot_gate Q ha mY ηs hηs c R Z ζ r_obs p q δg hδg hh₀)
    hBd (physical_embed_sq_le Q ha mY) (dom l hlL hl Γ Q mY c R Z ζ p q χ cuts.nest)

end ThermalCrystals.Ground.GroundCell
