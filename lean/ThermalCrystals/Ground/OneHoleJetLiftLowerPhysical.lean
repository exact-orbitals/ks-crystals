import ThermalCrystals.Ground.OneHoleJetLiftLowerPaid

/-! # The complete fourth increment on the original two-step row

Keep the quarter-width gauged value, the signed increment and the main
IMS equation together. The physical estimate concerns the increment
before the normalized angular coefficient and the change of gauge.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

theorem oneHole_lower_physical {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ χ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R → ∀ p q m : ℕ,
    ∃ (C T : ℝ) (L₀ : ℕ), 0 ≤ C ∧ 0 ≤ T ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let s := δ / 2 / (l : ℝ)
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let I := Q.evaluation.restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        let K := (oneHoleLiftGateMap S z s (E.oneHoleWeightRep η hη c r_obs p q)
          (m+6)).restrictScalars ℝ
        let J := (oneHoleLiftGateMap S z s (E.oneHoleWeightRep η hη c r_obs p
          ((q+1 : ℕ) : ℝ)) (m+5)).restrictScalars ℝ
        let β := E.oneHoleIncrementRep η hη c
        ∃ (v : energyGraph 3 I) (A : Column 3 (ColumnSpace S n)),
          let V := energyValue I v
          let P := tagMaskedColumn χ K (A - t • V)
          let reg := originalDriftForcing I Z (⇑(t • V)) v
          let U := K.compLpL 2 volume (cutColumn χ reg - chartError I χ v)
          (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = cuspGauge Z x • b (E.chartColumn c x)) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R → A x = (t : ℂ) • V x - columnMult S (β x) (V x)) ∧
          OneHoleDoubleEnergy I C (tagMaskedColumn χ K V) (P+U) (tagMaskedColumn χ J V) ∧
          OneHoleFourthColumns P T ∧
          ∀ f : Fin 3 → Fin 3 → Column 3 (ColumnSpace S n), OneHoleHessianRows P f →
          ∀ (a b i k : Fin 3) (τ h : ℝ), ‖oneHoleDouble i k τ h (f a b)‖ ≤ T := by
  -- Eliminators and projections rather than `obtain`: `cases` on this goal times out.
  refine (oneHole_double_tag M c hc hδ η hη hr hfit hclear).elim fun r₁ e₁ => ?_
  have h₁ := e₁.1
  have c₁ := e₁.2.1
  have o₁ := e₁.2.2.1
  have row := e₁.2.2.2
  clear e₁
  refine (oneHole_lower_paid M c hc hδ η hη hr hfit hclear).elim fun r₂ e₂ => ?_
  have h₂ := e₂.1
  have pay := e₂.2.2.2
  clear e₂
  refine ⟨min r₁ r₂,lt_min h₁ h₂,(min_le_left _ _).trans c₁,(min_le_left _ _).trans o₁,?_⟩
  intro R hR le χ inside p q m
  have le₁ := (le_min_iff.mp le).1
  have le₂ := (le_min_iff.mp le).2
  refine (row p q m).elim fun C e₃ => e₃.elim fun _ e₃ => e₃.elim fun L₁ e₃ => ?_
  have hC := e₃.1
  have tag := e₃.2.2
  clear e₃
  refine (pay χ (inside.trans (ball_subset_ball le₂)) p q m).elim
    fun T e₄ => e₄.elim fun L₂ bound => ?_
  refine ⟨C,|T|,max L₁ L₂,hC,abs_nonneg _,?_⟩
  intro l hl hL E g shift Q S n z s b I t K J β
  have l₁ := (max_le_iff.mp hL).1
  have l₂ := (max_le_iff.mp hL).2
  refine (tag R hR le₁ l hl l₁ E g shift Q).elim fun v e₅ => e₅.elim fun A e₅ => ?_
  have read := e₅.1
  have act := e₅.2.1
  have all := e₅.2.2
  clear e₅
  have signed := (all χ inside).1
  have law := (all χ inside).2.2.1
  let V := energyValue I v
  let P := tagMaskedColumn χ K (A - t • V)
  have col : OneHoleFourthColumns P T :=
    bound l hl l₂ E V (read.mono fun _ hx hx' => hx (inside hx')) P signed
  have paid : OneHoleFourthColumns P |T| := by
    obtain ⟨f,hf,bd⟩ := col
    refine ⟨f,hf,?_⟩
    intro i j
    obtain ⟨u,y,w,d,cost⟩ := bd i j
    exact ⟨u,y,w,d,fun a b => (cost a b).trans (le_abs_self _)⟩
  exact ⟨v,A,read,act,law,paid,oneHole_fourth_columns_double paid⟩

end ThermalCrystals.Ground
