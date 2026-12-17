import ThermalCrystals.Ground.OneHoleJetLiftFifthPhysical
import ThermalCrystals.Ground.OneHoleJetLiftFifthExtend
import ThermalCrystals.Ground.OneHoleJetLiftFifthProjected
import ThermalCrystals.Ground.OneHoleJetLiftModeFour
import ThermalCrystals.Ground.OneHoleJetLiftLowerPhysical

/-! # The fifth graph on the original one-hole mode in degree at least two

The outer physical tag cutoff is identically one on the tested ball.
It serves only to supply a global physical increment for the two free
resolvents. The four lifted pads stay inside the original tested ball.
The fourth graph on the middle pad has the same mask as the target.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- Read the raw physical fourth columns with exactly the normalization
required by the signed test. -/
theorem oneHole_projection_four_of_tag (d : ℕ) (a : Fin (2*d+1))
    (K : H →L[ℝ] H) (u : Column 3 H) (ζ : Cutoff 3)
    {R T : ℝ} (hR : 0 < R) (sub : tsupport (⇑ζ) ⊆ ball 0 R)
    (paid : OneHoleFourthColumns (tagMaskedColumn ζ K u) T) :
    OneHoleProjectionFour (jetColumn (normalizedRealMode d a (tagMaskedColumn ζ K u)))
      (oneHoleModeFourCost d R T) := by
  obtain ⟨p,⟨g,weak,grad⟩,cap⟩ := paid
  refine oneHole_mode_four d a _ g p weak grad hR ?_ cap
  filter_upwards [tagMaskedColumn_ae ζ K u] with x e out
  have off : x ∉ tsupport (⇑ζ) := fun hx => out (sub hx)
  rw [e,image_eq_zero_of_notMem_tsupport off,zero_smul]

end LiftRegularity

/-- Fifth energy rows with the target mask m+6. The m+5, q+1 IMS
error is exactly the one in oneHole_lift_fifth_ready. The common cost
and threshold precede the cell, mode and lifted cutoffs. -/
theorem oneHole_lift_fifth_paid {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (shift D : ℝ) (d p q m : ℕ), 2 ≤ d →
    ∃ (U : ℝ) (L : ℕ), 0 ≤ U ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+6)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ ζ₁ ξ ψ φ : Cutoff (2*d+3),
            tsupport (⇑ζ₁) ⊆ ball 0 R → tsupport (⇑ξ) ⊆ ball 0 R →
            tsupport (⇑ψ) ⊆ ball 0 R → tsupport (⇑φ) ⊆ ball 0 R →
            (∀ x ∈ tsupport (⇑ξ), ⇑ζ₁ =ᶠ[𝓝 x] fun _ => 1) →
            (∀ x ∈ tsupport (⇑ψ), ⇑ξ =ᶠ[𝓝 x] fun _ => 1) →
            (∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1) →
            (∃ b : ℝ → ℝ, ∀ x, ξ x = b ‖x‖) → (∃ b : ℝ → ℝ, ∀ x, ψ x = b ‖x‖) →
            OneHoleRegularCut ζ₁ D → OneHoleRegularCut ξ D → OneHoleRegularCut ψ D →
            OneHoleRegularCut φ D → (∀ j, OneHoleRegularCut (cutDeriv j φ) D) →
            OneHoleEnergyRows 5 I K w φ U := by
  by_contra hne1
  obtain ⟨r₀,h₀,c₀,o₀,ready⟩ := oneHole_lift_fifth_ready M c hc hδ η hη hr hfit hclear
  obtain ⟨r₁,h₁,_,_,fourth⟩ := oneHole_lift_fourth_paid M c hc hδ η hη hr hfit hclear
  obtain ⟨r₂,h₂,_,_,lower⟩ := oneHole_lower_physical M c hc hδ η hη hr hfit hclear
  apply hne1
  refine ⟨min r₀ (min r₁ (r₂/2)),lt_min h₀ (lt_min h₁ (by positivity)),
    (min_le_left _ _).trans c₀,(min_le_left _ _).trans o₀,?_⟩
  intro R hR le shift D d p q m hd
  by_contra hne2
  obtain ⟨le₀,le₁,le₂⟩ := (show R ≤ r₀ ∧ R ≤ r₁ ∧ R ≤ r₂/2 by
    simpa only [le_min_iff] using le)
  apply hne2
  have hn : 4 < 2*d+3 := by omega
  have h₂R : 0 < 2*R := by positivity
  by_contra hne3
  obtain ⟨ζ,sub,one,_⟩ := oneHole_regular_pad 3 hR (show R < 3*R/2 by linarith)
    (show 3*R/2 < 2*R by linarith)
  obtain ⟨N,_,L₀,nuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  obtain ⟨B,C,Y,A,T,L₁,hB,_,_,target⟩ := ready R hR le₀ shift D d p q m hn
  obtain ⟨B₀,L₂,_,pad⟩ := fourth R hR le₁ shift D d p q (m+1) hn
  obtain ⟨_,T₀,L₃,_,_,physical⟩ := lower (2*R) h₂R (by linarith) ζ sub p q m
  apply hne3
  have projPos : 0 ≤ oneHoleModeFourCost d (2*R) T₀ := by unfold oneHoleModeFourCost; positivity
  by_contra hne4
  obtain ⟨X,_,test⟩ := oneHole_fifth_signed_of_projection d hd hc.charge_nonneg
    projPos B₀ (|shift|+N) D
  apply hne4
  refine ⟨max B (oneHoleFourthCost C Y X),max L₀ (max L₁ (max L₂ L₃)),
    hB.trans (le_max_left _ _),?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode ζ₁ ξ ψ φ far wide outer inside top high flat
    radξ radψ hζ₁ hξ hψ hφ h₆
  by_contra hne5
  obtain ⟨l₀,l₁,l₂,l₃⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l by
    simpa only [max_le_iff] using hL)
  apply hne5
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₀ E.cell.green_eq g))
  have hI : ∀ v, ‖I v‖ ≤ ‖v‖ :=
    fun v => (Q.evaluation.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have rows : OneHoleEnergyRows 4 I K w ψ B₀ :=
    pad l hl l₂ E g Q a χ w F mode ζ₁ ξ ψ far wide outer top high radξ hζ₁ hξ hψ
  have base := target l hl l₁ E g Q a χ w F mode ξ ψ φ wide outer inside high flat radψ hξ hψ hφ
  by_contra hne6
  obtain ⟨v,A₀,read,act,_,paid,_⟩ := physical l hl l₃ E g shift Q
  apply hne6
  have proj := oneHole_projection_four_of_tag d a K (A₀ - t • energyValue I v) ζ h₂R sub paid
  have cover : ball (0:Phys) R ⊆ ball (0:Phys) (2*R) := ball_subset_ball (by linarith)
  have eq := oneHole_double_tag_projection mode hR K v A₀ ζ
    (fun x hx => (one x hx).eq_of_nhds)
    (read.mono fun _ e hx => e (cover hx)) (act.mono fun _ e hx => e (cover hx)) φ inside
  exact oneHole_fifth_extend I K w φ base
    (test Q.Carrier (ColumnSpace S (spectators M l)) I hI K w χ ψ φ (fun x hx => mode.plateau x (inside hx)) flat hφ h₆ rows
      (fun _ => oneHole_regular_mode_radial mode K ψ outer radψ) t ht F _ proj eq)

end ThermalCrystals.Ground
