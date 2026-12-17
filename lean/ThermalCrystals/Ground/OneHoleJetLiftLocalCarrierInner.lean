import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierPoly
import ThermalCrystals.Ground.OneHoleJetLiftLocalPolyGraph
import ThermalCrystals.Ground.OneHoleJetLiftLocalPolyZero
import ThermalCrystals.Ground.OneHoleJetLiftFourthPaid
import ThermalCrystals.Ground.SobolevJetNative

/-! # Inner gauged regularity at every harmonic degree

The two low-dimensional readouts use their original graphs. In every
higher dimension the physical induction supplies the depth-indexed
polynomial table used by the inner graph and its masked form readout.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
open private restrict_mode from ThermalCrystals.Ground.OneHoleJetLiftCommon
open private fifth_at from ThermalCrystals.Ground.OneHoleJetLiftLocalSevenPaid
local notation "Word" => List (Fin 3)

section
attribute [local instance] InnerProductSpace.complexToReal

/-- The lifted regularity for the real restriction of the complex L² structure. All degrees
share the smear, the mode row, the form shift and the gradient bound; degree zero reads the
third graph, degree one the fourth, and every higher degree the physical polynomial table. -/
private theorem lifted_regularity_real {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (ρ_c Z δ : ℝ) (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (d : ℕ) :
      ∃ (r_lift C_K C_F : ℝ) (L₀ : ℕ),
        0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C_K ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * d + 1)),
          let S := Λ.supercell l hl
          let n := spectators M l
          let receiver := Transport.cellPoint S c
          let b := oneHoleSmoothMask S n receiver (δ / (l : ℝ))
          ∃ J : List (Fin (2 * d + 3)) → PartialWaveSpace d → ColumnSpace S n,
            IsHilbertSobolevJet (d + 4) J ∧
            (∃ V : ℝ → ColumnSpace S n,
              J [] =ᵐ[(volume : Measure (PartialWaveSpace d))] fun X => V ‖X‖) ∧
            (∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 r_lift →
              J [] X = oneHoleInnerLiftedProfile E c Z δ d a X) ∧
            hilbertJetNormSq J (d + 4) ≤ C_K ∧
            ∀ w : List (Fin (2 * d + 3)), w.length ≤ d + 3 →
              (∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)),
                OneHoleFormDomain receiver (δ / (l : ℝ)) (b (J w X))) ∧
              Integrable (fun X => Transport.holeForm E receiver (b (J w X)))
                (volume : Measure (PartialWaveSpace d)) ∧
              (∫ X : PartialWaveSpace d, Transport.holeForm E receiver (b (J w X))) ≤ C_F := by
  let N := ‖toCoordCLM Λ‖
  have hN : 0 ≤ N := norm_nonneg _
  let a₀ := min ρ_c (δ / 2 / (N+1))
  have ha : 0 < a₀ := lt_min hc.radius_pos (by positivity)
  have len : a₀ * (N+1) ≤ δ/2 :=
    (le_div_iff₀ (by positivity : 0 < N+1)).mp (min_le_right _ _)
  let ρ := a₀ / 4
  have hr : 0 < ρ := by unfold ρ; positivity
  have hfit : ‖toCoordCLM Λ‖ * (ρ + 2 * ρ) < δ/2 := by
    change N * (ρ + 2 * ρ) < δ/2
    unfold ρ
    nlinarith only [ha,len,mul_nonneg hN ha.le]
  have hclear : ρ + 2*ρ ≤ 4*ρ_c := by
    unfold ρ
    linarith only [ha,show a₀ ≤ ρ_c from min_le_left _ _]
  obtain ⟨η,hη⟩ := small_green_smear hr
  have half : 0 < δ/2 := by positivity
  obtain ⟨s,L₀,hs,hsc,_,row⟩ := oneHole_lift_mode_exists M c hc half η hη hr hfit hclear
  obtain ⟨shift,L₁,hshift,form⟩ := oneHole_shifted_form_realization_holds M c (δ/2/4) (by positivity)
  obtain ⟨K,hK,grad⟩ := oneHoleSmoothFirstDerivatives_grad_sq_le
  let L := K * ‖toCoordCLM Λ‖ ^ 2 / δ ^ 2
  have hL : 0 ≤ L := by unfold L; positivity
  rcases Nat.lt_or_ge d 2 with hd | hd
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · obtain ⟨r,hpos,_,_,third⟩ := oneHole_lift_zero_third M c hc half η hη hr hfit hclear
      let R := min s r
      have hR : 0 < R := lt_min hs hpos
      have rs : R ≤ s := min_le_left _ _
      have hRc := rs.trans hsc
      let bump : ContDiffBump (0 : PartialWaveSpace 0) := ⟨s,2*s,hs,by linarith⟩
      let χ : Cutoff (2*0+3) := ⟨bump,bump.contDiff,bump.hasCompactSupport,fun _ _ => trivial⟩
      have plateau : ∀ X ∈ ball (0 : PartialWaveSpace 0) s, ⇑χ =ᶠ[𝓝 X] fun _ => 1 :=
        fun _ hx => bump.eventuallyEq_one_of_mem_ball hx
      obtain ⟨φ,inside,low,radφ⟩ := oneHole_regular_pad (2*0+3)
        (a := R/2) (b := 5*R/8) (R := R) (by positivity) (by linarith) (by linarith)
      obtain ⟨B,L₂,hB,paid⟩ := third R hR (min_le_right _ _) 0 0 0 shift φ inside
      refine ⟨R/2,oneHoleEnergyJetBudget (2*0+3) 3 B,(4+L)*B^2,max L₀ (max L₁ L₂),
        by positivity,by linarith,by unfold oneHoleEnergyJetBudget; positivity,?_⟩
      intro l hl lower E a S n z b
      obtain ⟨h₀,h₁,h₂⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l by simpa only [max_le_iff] using lower)
      obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
      obtain ⟨Q⟩ := form l hl h₁ E g shift le_rfl
      obtain ⟨w,F,hmode⟩ := row l hl h₀ E g shift Q 0 a χ plateau
      have mode := restrict_mode rs hmode
      have rows := paid l hl h₂ E g Q a χ w F mode
      have unit : E.oneHoleWeightRep η hη c ρ (↑(0:ℕ)) (↑(0:ℕ)) = 1 := by
        apply ContinuousMap.ext
        intro q
        rw [GroundCell.oneHoleWeightRep_apply]
        simp
      rw [unit] at rows
      exact oneHole_lift_inner_read mode hδ hR hshift φ inside low radφ 3 4 hB hL
        (grad Λ l hl z δ hδ n) rows
    · obtain ⟨r,hpos,_,_,fourth⟩ := oneHole_lift_fourth_paid M c hc half η hη hr hfit hclear
      let R := min s r
      have hR : 0 < R := lt_min hs hpos
      have rs : R ≤ s := min_le_left _ _
      have hRc := rs.trans hsc
      let outer : ContDiffBump (0 : PartialWaveSpace 1) := ⟨s,2*s,hs,by linarith⟩
      let χ : Cutoff (2*1+3) := ⟨outer,outer.contDiff,outer.hasCompactSupport,fun _ _ => trivial⟩
      have plateau : ∀ X ∈ ball (0 : PartialWaveSpace 1) s, ⇑χ =ᶠ[𝓝 X] fun _ => 1 :=
        fun _ hx => outer.eventuallyEq_one_of_mem_ball hx
      obtain ⟨ξ,far,high,_⟩ := oneHole_regular_pad (2*1+3)
        (a := 15*R/16) (b := 31*R/32) (R := R) (by positivity) (by linarith) (by linarith)
      obtain ⟨ψ,mid,flat,rad⟩ := oneHole_regular_pad (2*1+3)
        (a := 3*R/4) (b := 7*R/8) (R := 15*R/16) (by positivity) (by linarith) (by linarith)
      obtain ⟨φ,sub,low,radφ⟩ := oneHole_regular_pad (2*1+3)
        (a := R/2) (b := 5*R/8) (R := 3*R/4) (by positivity) (by linarith) (by linarith)
      have support : tsupport (⇑ψ) ⊆ ball 0 R := mid.trans (ball_subset_ball (by linarith))
      have inside : tsupport (⇑φ) ⊆ ball 0 R := sub.trans (ball_subset_ball (by linarith))
      obtain ⟨U,hξ⟩ := oneHole_regular_cut_exists ξ
      obtain ⟨V,hψ⟩ := oneHole_regular_cut_exists ψ
      obtain ⟨A,hφ⟩ := oneHole_regular_cut_exists φ
      let D := max U (max V A)
      have cξ : OneHoleRegularCut ξ D := oneHole_regular_cut_mono hξ (le_max_left _ _)
      have cψ : OneHoleRegularCut ψ D :=
        oneHole_regular_cut_mono hψ ((le_max_left _ _).trans (le_max_right _ _))
      have cφ : OneHoleRegularCut φ D :=
        oneHole_regular_cut_mono hφ ((le_max_right _ _).trans (le_max_right _ _))
      have hn : 4 < 2*1+3 := by norm_num
      obtain ⟨B,L₂,hB,paid⟩ := fourth R hR (min_le_right _ _) shift D 1 0 0 0 hn
      refine ⟨R/2,oneHoleEnergyJetBudget (2*1+3) 4 B,(4+L)*B^2,max L₀ (max L₁ L₂),
        by positivity,by linarith,by unfold oneHoleEnergyJetBudget; positivity,?_⟩
      intro l hl lower E a S n z b
      obtain ⟨h₀,h₁,h₂⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l by simpa only [max_le_iff] using lower)
      obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
      obtain ⟨Q⟩ := form l hl h₁ E g shift le_rfl
      obtain ⟨w,F,hmode⟩ := row l hl h₀ E g shift Q 1 a χ plateau
      have mode := restrict_mode rs hmode
      have rows := paid l hl h₂ E g Q a χ w F mode ξ ψ φ far support inside
        (fun x hx => high x (mid hx)) (fun x hx => flat x (sub hx)) rad cξ cψ cφ
      have unit : E.oneHoleWeightRep η hη c ρ (↑(0:ℕ)) (↑(0:ℕ)) = 1 := by
        apply ContinuousMap.ext
        intro q
        rw [GroundCell.oneHoleWeightRep_apply]
        simp
      rw [unit] at rows
      exact oneHole_lift_inner_read mode hδ hR hshift φ inside low radφ 4 5 hB hL
        (grad Λ l hl z δ hδ n) rows
  · obtain ⟨r,hpos,_,_,fifth⟩ := fifth_at M c hc half η hη hr hfit hclear
    obtain ⟨u,hu,_,_,rows⟩ := oneHole_carrier_poly M c hc half η hη hr hfit hclear
    let R := min s (min r u)
    have hR : 0 < R := lt_min hs (lt_min hpos hu)
    have rs : R ≤ s := min_le_left _ _
    have hRc := rs.trans hsc
    let bump : ContDiffBump (0 : PartialWaveSpace d) := ⟨s,2*s,hs,by linarith⟩
    let χ : Cutoff (2*d+3) := ⟨bump,bump.contDiff,bump.hasCompactSupport,fun _ _ => trivial⟩
    have plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) s, ⇑χ =ᶠ[𝓝 X] fun _ => 1 :=
      fun _ hx => bump.eventuallyEq_one_of_mem_ball hx
    obtain ⟨φ,inside,low,radφ⟩ := oneHole_regular_pad (2*d+3)
      (a := R/2) (b := 5*R/8) (R := R) (by positivity) (by linarith) (by linarith)
    have small : R ≤ r ∧ R ≤ u := le_min_iff.mp (min_le_right _ _)
    have top := oneHole_poly_graph M c hc half η hη hr hfit hclear hR d 0 0 0 hd
      (fun b j => fifth R hR small.1 d 0 (0+b) (0+j) hd) (fun r b j eq => rows R hR small.2 d 0 (0+b) (0+j) r (by omega))
    rw [Nat.zero_add] at top
    obtain ⟨B,L₂,hB,paid⟩ := top shift φ inside
    refine ⟨R/2,oneHoleEnergyJetBudget (2*d+3) (d+3) B,(4+L)*B^2,max L₀ (max L₁ L₂),
      by positivity,by linarith,by unfold oneHoleEnergyJetBudget; positivity,?_⟩
    intro l hl lower E a S n z b
    obtain ⟨h₀,h₁,h₂⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l by simpa only [max_le_iff] using lower)
    obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
    obtain ⟨Q⟩ := form l hl h₁ E g shift le_rfl
    obtain ⟨w,F,hmode⟩ := row l hl h₀ E g shift Q d a χ plateau
    have mode := restrict_mode rs hmode
    have rows := paid l hl h₂ E g Q a χ w F mode
    have unit : E.oneHoleWeightRep η hη c ρ (↑(0:ℕ)) (↑(0:ℕ)) = 1 := by
      apply ContinuousMap.ext
      intro q
      rw [GroundCell.oneHoleWeightRep_apply]
      simp
    rw [unit] at rows
    exact oneHole_lift_inner_read mode hδ hR hshift φ inside low radφ (d+3) (d+4) hB hL
      (grad Λ l hl z δ hδ n) rows

end

theorem oneHole_lifted_regularity_holds : oneHole_lifted_regularity_statement := by
  intro Λ M c ρ_c Z δ hc hδ d
  obtain ⟨r,CK,CF,L,h₁,h₂,h₃,h⟩ := lifted_regularity_real M c ρ_c Z δ hc hδ d
  refine ⟨r,CK,CF,L,h₁,h₂,h₃,fun l hl hL E a => ?_⟩
  obtain ⟨J,hJ,rest⟩ := h l hl hL E a
  exact ⟨J,IsHilbertSobolevJet.native hJ,rest⟩

end ThermalCrystals.Ground
