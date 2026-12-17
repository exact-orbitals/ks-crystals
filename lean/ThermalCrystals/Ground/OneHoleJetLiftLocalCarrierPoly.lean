import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierInduction
import ThermalCrystals.Ground.OneHoleJetLiftLocalWordTable

/-! # Read the order-indexed rows at every depth of the lifted graph

At depth r use source order r+3. Raise the angular floor of shorter
words to d only after obtaining the physical estimates. The terminal
word remains unprojected. The same outer pad works for every depth.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)
open private fifth_at from ThermalCrystals.Ground.OneHoleJetLiftLocalSevenPaid

theorem oneHole_carrier_poly {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ρ_c ∧ a ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ a → ∀ d p q m r : ℕ, r+3 ≤ d →
      OneHolePolyAt M c δ Z R r_obs η hη d (r+5) (r+1) p q (m+r+3) := by
  obtain ⟨a,h,ac,ao,paid⟩ := oneHole_carrier_induction M c hc hδ η hη hr hfit hclear
  have le : a/2 ≤ a := half_le_self h.le
  refine ⟨a/2,half_pos h,le.trans ac,le.trans ao,?_⟩
  intro R hR small d p q m r depth
  obtain ⟨τ,supp,flat,rad⟩ := oneHole_regular_pad 3 hR
    (show R < (R+a)/2 by linarith) (show (R+a)/2 < a by linarith)
  refine oneHole_word_poly_at M c δ Z R r_obs η hη d (r+5) (r+1) p q (m+r) τ
    (supp.trans (ball_subset_ball ao)) (fun x hx => (flat x hx).eq_of_nhds) ?_
  have rows := paid a h le_rfl (r+3) (by omega) p q m τ supp rad
  have shift : oneHoleCarrierFamily M c δ Z η hη r_obs p q (m+(r+3)+3) =
      oneHoleCubicFamily M c δ Z η hη r_obs (p+1) q (m+r) (some 0) := by
    rw [show m+(r+3)+3 = m+r+6 by omega]
    rfl
  rw [shift] at rows
  refine ⟨(rows [] (by simp)).2,?_⟩
  intro w _ hw
  have v := (rows w (by omega)).1
  have floor : oneHoleLedgerFloor (r+3) w ≤ (if w.length = r+1+1 then 0 else d) := by
    unfold oneHoleLedgerFloor
    split <;> split <;> omega
  exact v.raise floor

theorem oneHole_carrier_graphs {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ ρ_c ∧ a ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ a → ∀ d p q m : ℕ, 2 ≤ d →
      OneHoleGraphsAt M c δ Z R r_obs η hη d (d+3) p q (m+d+4) := by
  obtain ⟨a,h,ac,ao,paid⟩ := oneHole_carrier_poly M c hc hδ η hη hr hfit hclear
  obtain ⟨b,hb,_,_,base⟩ := fifth_at M c hc hδ η hη hr hfit hclear
  refine ⟨min a b,lt_min h hb,(min_le_left _ _).trans ac,(min_le_left _ _).trans ao,?_⟩
  intro R hR le d p q m hd
  obtain ⟨u,v⟩ := le_min_iff.mp le
  exact oneHole_poly_graph M c hc hδ η hη hr hfit hclear hR d p q m hd
    (fun b j => base R hR v d p (q+b) (m+j) hd)
    (fun r b j eq => paid R hR u d p (q+b) (m+j) r (by omega))

end ThermalCrystals.Ground
