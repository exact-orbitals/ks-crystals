import ThermalCrystals.Ground.OneHoleJetLiftLower

/-! # The signed physical trace with one derivative

Cut the physical tag once, inside the common coordinate chart. The
same trace represents the signed increment on every concentric ball
in the plateau. No mode or form-domain trace is an input.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cut_budget_three from ThermalCrystals.Ground.OneHoleJetLiftThree
open private LiftRegularity.trace_law from ThermalCrystals.Ground.OneHoleJetLiftSignedTrace
attribute [local instance] InnerProductSpace.complexToReal

/-- The actual signed column u and a common H¹ representative of
(1 − Z/r − Δ/2)u. The cost precedes the cell, mode and shift. -/
theorem oneHole_signed_physical_trace {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ p q m : ℕ,
      ∃ (T : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ))
          (E.oneHoleWeightRep η hη c r_obs p q) (m+5)).restrictScalars ℝ
        ∃ (u f : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN u (fun i => du i) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 r →
            u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x)))) ∧
          (∀ R : ℝ, R ≤ r → OneHoleTagTrace Z R u f du) ∧ ‖f‖ ≤ T ∧ OneHoleGradient f T := by
  obtain ⟨s,hs,hsc,hso,rows⟩ := oneHole_signed_pole_gradient M c hc hδ η hη hr hfit hclear
  obtain ⟨C,L₁,hC,symbol⟩ := oneHole_trace_symbol_bounds M c hc hδ η hη hr hfit hclear hs hso
  let core : ContDiffBump (0 : Phys) := ⟨s/2,3*s/4,by positivity,by linarith⟩
  let φ : Cutoff 3 := ⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩
  have sub : tsupport (⇑φ) ⊆ ball 0 s := by
    change tsupport (⇑core) ⊆ ball (0:Phys) s
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change 3*s/4 < s; linarith)
  have one (x : Phys) (hx : x ∈ ball 0 (s/2)) : φ x = 1 :=
    (core.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  obtain ⟨D,h₀,h₁,h₂,h₃⟩ := cut_budget_three φ
  have cap : OneHoleCutBudget φ D := ⟨h₀,h₁,h₂⟩
  have dcap (i : Fin 3) : OneHoleCutBudget (cutDeriv i φ) D := ⟨h₁ i,h₂ i,h₃ i⟩
  have le := half_le_self hs.le
  refine ⟨s/2,half_pos hs,le.trans hsc,le.trans hso,?_⟩
  intro p q m
  obtain ⟨B,T,U,J,Y,L₂,paid⟩ := rows φ sub p q m
  let P := Y + oneHoleHardyCost Z (3*Y) + (1/2)*(3*(9*Y))
  let G := 3*Y + (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y)) +
    (1/2)*(3*(24*(D*C*B)) + U)
  refine ⟨max P G,max L₁ L₂,?_⟩
  intro l hl hL E S n z b K
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hL
  obtain ⟨V,v,u,f₀,hv,_,read,rep,principal,mass,grad,second,_,gf,pole,dpole,_⟩ := paid l hl l₂ E
  obtain ⟨pay,dpay,spay,diag⟩ := symbol l hl l₁ E
  have data : ‖V‖ ≤ B ∧ OneHoleGradient V B := by
    obtain ⟨g,_,w,_,r,t,_,_,_⟩ := hv
    exact ⟨r,g,w,t⟩
  let a := δ / 2 / (l : ℝ)
  let L := (gateCLM S n (oneHoleSmoothRep z a n *
    E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let β := E.oneHoleIncrementRep η hη c
  let d := fun i => E.oneHoleLowerWord η hη c [i]
  let dd := fun i j => E.oneHoleLowerWord η hη c [j, i]
  obtain ⟨du,k,weak,kin,mk,gk⟩ := oneHole_lower_kinetic L φ β d dd
    (E.continuous_oneHoleIncrementRep η hη c)
    (fun i => E.oneHoleLowerWord_continuous η hη c [i])
    (fun i j => E.oneHoleLowerWord_continuous η hη c [j, i])
    (fun i => E.oneHoleIncrementRep_line η hη c i)
    (fun i j => E.oneHoleLowerWord_line η hη c [i] j)
    hC sub cap dcap pay dpay spay V v u f₀ hv read principal second gf
    (diag φ D B sub cap V data.1 data.2)
  let f := u - parentPrimaryPole Z u + k
  have size : ‖f‖ ≤ P := (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add mass pole)) mk)
  have reg : OneHoleGradient f G := oneHole_gradient_add (oneHole_gradient_sub grad dpole) gk
  refine ⟨u,f,du,weak,?_,?_,size.trans (le_max_left _ _),?_⟩
  · filter_upwards [rep] with x r hx
    rw [r (ball_subset_ball le hx),one x hx,one_smul]
  · intro R hR
    exact LiftRegularity.trace_law Z u k du (R := R) (fun ψ sm cp h =>
      kin ψ sm cp (h.trans (ball_subset_ball (hR.trans le))))
  · obtain ⟨g,w,bd⟩ := reg
    exact ⟨g,w,fun i => (bd i).trans (le_max_right _ _)⟩

end ThermalCrystals.Ground
