import ThermalCrystals.Ground.OneHoleJetLiftLocalPolyIncrement
import ThermalCrystals.Ground.OneHoleJetLiftCoordinateRows
import ThermalCrystals.Ground.OneHoleJetLiftLocalTwo
import ThermalCrystals.Ground.OneHoleJetLiftMixed
import ThermalCrystals.Ground.OneHoleJetLiftRegularCut

/-! # The three-dimensional endpoint of the inner jet

Degree zero needs the critical radial drift at source order two.
Use the physical Hessian at p+1 and one Taylor step. There is no
angular deletion and no assumption about higher lifted derivatives.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

private theorem mixed_words {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : F →L[ℝ] H} {K : H →L[ℝ] H} {w : energyGraph n I} {φ : Cutoff n} {B : ℝ}
    (h : OneHoleMixedRows I K w φ B) : OneHoleEnergyRows 2 I K w φ B := by
  refine Classical.byContradiction fun hne1 => ?_
  obtain ⟨b,v,z,root,hb,dv,hv,dz,hz⟩ := h
  apply hne1
  let U : List (Fin n) → energyGraph n I
    | [] => b
    | [i] => v i
    | j::i::_ => z i j
  refine ⟨U,root,?_,?_⟩
  · intro a ha j
    cases a with
    | nil => exact dv j
    | cons i a =>
      cases a with
      | nil => exact dz i j
      | cons k a =>
        simp only [List.length_cons] at ha
        omega
  · intro a _
    cases a with
    | nil => exact hb
    | cons j a =>
      cases a with
      | nil => exact hv j
      | cons i a => exact hz i j

private theorem zero_poly_rows {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ p q m : ℕ,
      OneHolePolyAt M c δ Z R r_obs η hη 0 2 0 p q m := by
  refine Classical.byContradiction fun hne2 => ?_
  obtain ⟨s,h,sc,so,two⟩ := oneHole_tag_local_two M c hc hδ η hη hr hfit hclear
  apply hne2
  refine ⟨s/2,by positivity,by linarith,by linarith,?_⟩
  intro R hR le p q m
  have small : 2*R ≤ s := by linarith
  refine Classical.byContradiction fun hne3 => ?_
  obtain ⟨τ,sub,flat,_⟩ := oneHole_regular_pad 3 hR
    (show R < 5*R/4 by linarith) (show 5*R/4 < 3*R/2 by linarith)
  apply hne3
  have inside : tsupport (⇑τ) ⊆ ball 0 (r_obs/4) :=
    sub.trans (ball_subset_ball (by linarith))
  refine Classical.byContradiction fun hne4 => ?_
  obtain ⟨B,L,hB,paid⟩ := two (2*R) (by positivity) small (3*R/2)
    (by positivity) (by linarith) (p+1) q m
  apply hne4
  choose d hd cap using fun i => oneHole_local_cap 2 (oneHoleCoordCut τ i)
  refine Classical.byContradiction fun hne5 => ?_
  obtain ⟨D,bound⟩ := (Set.finite_range d).bddAbove
  apply hne5
  have hD : 0 ≤ D := (hd 0).trans (bound ⟨0,rfl⟩)
  refine ⟨τ,inside,fun x hx => (flat x hx).eq_of_nhds,2^2*(D*B),L,by positivity,?_⟩
  intro l hl hL E S n z V Y U
  refine Classical.byContradiction fun hne6 => ?_
  obtain ⟨v,⟨g,f,w,wg,b,bg,bf⟩,rep⟩ := paid l hl hL E
  apply hne6
  have order : OneHoleModeOrder 2 v B := by
    rw [OneHoleModeOrder]
    refine ⟨b,g,w,?_⟩
    intro i
    rw [OneHoleModeOrder]
    exact ⟨bg i,f i,wg i,bf i⟩
  refine ⟨cutColumn τ v,?_,?_⟩
  · filter_upwards [cutColumn_ae τ v,rep] with x e r
    rw [e]
    by_cases hx : x ∈ tsupport (⇑τ)
    · rw [r (sub hx)] <;> rfl
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
      exact zero_smul _ _
  · intro i
    refine ⟨cutColumn (oneHoleCoordCut τ i) v,?_,
      oneHole_local_order_cut (LiftRegularity.oneHole_cap_up (cap i) (bound ⟨i,rfl⟩)) order⟩
    filter_upwards [cutColumn_ae (oneHoleCoordCut τ i) v,cutColumn_ae τ v] with x e r
    rw [e,r,show oneHoleCoordCut τ i x = τ x * x i from rfl,mul_comm]
    exact mul_smul _ _ _

/-- A third graph for degree zero on the same ball, with any count
and field weights. Its base and loss are the two physical mixed rows. -/
theorem oneHole_lift_zero_third {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ p q m : ℕ,
      OneHoleGraphsAt M c δ Z R r_obs η hη 0 3 p q (m+4) := by
  refine Classical.byContradiction fun hne7 => ?_
  obtain ⟨s,h,sc,so,mix⟩ := oneHole_lift_second_paid M c hc hδ η hη hr hfit hclear
  obtain ⟨u,hu,_,_,rows⟩ := zero_poly_rows M c hc hδ η hη hr hfit hclear
  apply hne7
  refine ⟨min s u,lt_min h hu,(min_le_left _ _).trans sc,(min_le_left _ _).trans so,?_⟩
  intro R hR le p q m
  refine Classical.byContradiction fun hne8 => ?_
  obtain ⟨rs,ru⟩ := le_min_iff.mp le
  apply hne8
  have base (b j : ℕ) : OneHoleGraphsAt M c δ Z R r_obs η hη 0 2 p b (j+3) := by
    intro shift φ inside
    refine Classical.byContradiction fun hne1 => ?_
    obtain ⟨D,hφ⟩ := oneHole_regular_cut_exists φ
    obtain ⟨B,L,hB,paid⟩ := mix R hR rs shift D 0 p b j
    apply hne1
    refine ⟨B,L,hB,?_⟩
    intro l hl hL E g Q S z I W K a χ w F mode
    exact mixed_words (paid l hl hL E g Q a χ w F mode φ inside hφ.cap.1 hφ.cap.2.1
      hφ.cap.2.2 (fun i => (hφ.first i).2.2))
  exact oneHole_lift_graph_step M c hc hδ η hη hR 0 2 p q (m+3) (by decide)
    (base q (m+1)) (base (q+1) m)
    (oneHole_poly_increment M c hc hδ η hη hr hfit hclear hR 0 2 0 p q m (by decide)
      (rows R hR ru p q m))

end ThermalCrystals.Ground
