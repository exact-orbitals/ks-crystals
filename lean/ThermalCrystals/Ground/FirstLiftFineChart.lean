import ThermalCrystals.Ground.PhysicalGroundCuspModes
import ThermalCrystals.Ground.PhysicalPrincipalGaugedModes

/-! # The fine principal chart for a prescribed Green representative -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
local notation "volP" => (volume : Measure (Phys × Phys))

/-- Choose the chart constants before the cell. Retain the joint matrix on
the very carrier used by the principal equation, for the representative
supplied by the source producer. This permits a common smaller G1/2B (`twoHole_conormal_tail_2B_statement`) ball. -/
theorem firstLift_fine_principal_chart {Λ : Lattice} (M : NeutralMotif Λ)
    {c R : Phys} (ne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ a : ℝ, ∃ ha : 0 < a, ∃ b > (0:ℝ), b ≤ a ∧
    ∃ C ≥ (0:ℝ), ∃ D : ℝ, ∃ hD : 1 ≤ D, ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
    ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l → ∀ (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3),
    let S := Λ.supercell l hl
    let n := M.q*l^3-2
    let hN : M.q*l^3 = n+2 := by dsimp [n]; omega
    let X := greenProjection S c
    let Y := greenProjection S R
    ∀ gr : GreenLocalRepresentative S Γ.cell.green,
    ∃ Q : Γ.NormingExteriorForm hN gr X Y ((δ/2)/(l:ℝ)) C, JointPotentialMatrix Q b ∧
    ∃ F : PhysicalSecondTagFields Q a D K, ∃ G : FullSpectatorFields Q b K,
    ∃ cut : FieldTagCutoffs S, (∀ x ∈ ball (0 : Phys) b, cut.χ (x+c) = 1) ∧
      (∀ y ∈ ball (0 : Phys) b, cut.η (y+R) = 1) ∧
    ∃ U : Lp Q.Carrier 2 volP,
      ((fun z => Q.evaluation (U z)) =ᵐ[volP] (Γ.physicalFrozenModeData hn F G cut U).value) ∧
      PrincipalGaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q)
        (F.lp 0 Fin.elim0) (F.varyingDomain ha hD) (measurableSet_ball (x:=(0:Phys)) (ε:=b)) b C
        (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
        (Γ.physicalFrozenModeData hn F G cut U) := by
  obtain ⟨δ₀,h₀,pick⟩ := exists_physical_jointPotentialMatrix M ne
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ sm
  obtain ⟨a,ha,b,hb,small,C,hC,D,hD,K,hK,L₀,physical⟩ :=
    pick (δ/2) (half_pos hδ) ((half_le_self hδ.le).trans sm)
  obtain ⟨A,_,L₁,charts⟩ := exists_fieldTagLadder Λ 0 hb (show b < 2*b by linarith)
  refine ⟨a,ha,b,hb,small,C,hC,D,hD,K,hK,max L₀ L₁,?_⟩
  intro l hl large Γ hn S n hN X Y gr
  obtain ⟨Q,⟨F⟩,mat⟩ := physical l hl ((le_max_left ..).trans large) Γ hN gr
  let G := F.fullFields mat hb small hK
  obtain ⟨p⟩ := charts l ((le_max_right ..).trans large) hl c R
  have geo := p.tensor_chart 0
  have width : 0 < (δ/2)/(l:ℝ) := div_pos (half_pos hδ) (by exact_mod_cast (show 0 < l from hl))
  obtain ⟨U,rep,law⟩ := Γ.twoColumn_gauged_mode_equation hn F G ha hD hb small width (p.cut 0)
    geo.1 geo.2.1 geo.2.2.1 geo.2.2.2
  refine ⟨Q,mat,F,G,p.cut 0,fun x hx => (geo.2.2.1 x hx).eq_of_nhds,
    fun y hy => (geo.2.2.2 y hy).eq_of_nhds,U,rep,?_⟩
  exact GaugedFrozenModes.split_principal _ _ _ _ _ (Γ.physicalFrozenModeData hn F G (p.cut 0) U)
    law (Γ.twoColumn_physical_principal_source hn F G ha hD width (p.cut 0) U)

end ThermalCrystals.Ground
