import ThermalCrystals.Ground.AuxEnergy
import ThermalCrystals.Ground.AuxMixed
import ThermalCrystals.Ground.TwoHoleReceiverStatement

/-! Use the same form realization and M2 jet in the chart and in the M3 equation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- One chart and one late tail suffice for every supported auxiliary test.
Choose the scalar jet before the tolerance on the low trace. -/
theorem aux_cells (hTL : twoHole_receiver_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ → ∃ a > (0 : ℝ),
    ∀ {η : NeutralSmear} {t : ℝ}, GreenSmear t η.profile → t ≤ a →
    ∃ D CT : ℝ, ∀ᶠ j in atTop,
    ∀ {green : T.TestGreen} {β C K U B r L : ℝ} {x : T.TestColumn j}
      {P : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
        (green j) (cellPoint S(j) c) (cellPoint S(j) R) (β/(T.seq.size j : ℝ)) C}
      {d : ℕ} (b : Fin (2*d+1)), 0 < L → L ≤ a → d ≤ T.q →
        T.auxLift green η r s β C K U B j P x →
        (∃ C₀ : ℝ, ∃ JI, TopZeroChartJet (d := d) (d+3) C₀ L L (fun z =>
          (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (s/4/2)
            ((T.seq.ensemble j).twoHoleLiftedMode (T.two j) c R Z (M.charge T.p.1) d b z)) JI) →
        T.auxCell green s L (Real.sqrt ((1+max (D-C) 0)*(B*U)^2)) D CT K r η j x d b := by
  obtain ⟨s₀,hs₀,run⟩ := hTL M c T.p T.r T.r T.pair T.q (1/4) (by norm_num) (by norm_num)
  refine ⟨s₀,hs₀,?_⟩
  intro s hs cut
  obtain ⟨u,hu,_,w,hw,_,D,_,N,CT,_,cell⟩ := run (s/4) (by positivity) (by linarith)
  refine ⟨min u w,lt_min hu hw,?_⟩
  intro η t hη ht
  obtain ⟨N₀,sep⟩ := twoHoleCentres_eventually Λ T.pair.ne_centre
  refine ⟨D,CT,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually_ge_atTop N,
    T.seq.size_tendsto.eventually_ge_atTop N₀] with j hj hsep
  let E := T.seq.ensemble j
  have hcR := (sep _ (T.seq.size_pos j) hsep).2
  obtain ⟨g,Q,modes,_⟩ := cell _ hj (T.seq.size_pos j) E (T.two j)
  intro green β C K U B r L x P d b hL small hd lift jet
  obtain ⟨C₀,JI,innerJet⟩ := jet
  obtain ⟨hu',hw'⟩ := le_min_iff.mp small
  obtain ⟨θ,ev,bound⟩ := T.aux_transfer hs hcR lift Q
  obtain ⟨⟨JK,JQ,hK2,-,-,-,reg,cap,hQK,base⟩,⟨k,W,hW,hWn,read,law⟩⟩ := modes d hd b
  have eval := hQK [] [] (by simp) (by simp)
  obtain ⟨regJ,capJ,readJ,_⟩ := T.aux_mixed (j := j) (s := s) (d := d) (JK := JK)
    green hcR hu' hw' b Q θ ev bound reg cap eval base
  obtain ⟨cv,trace,lowEv,pair⟩ := T.aux_match (j := j) (s := s) (d := d)
    hs hL hu' hw' b Q θ innerJet hK2 reg eval base
  let J := fun u v z => E.auxFunctional Q θ (JQ u v z)
  let v := fun y : Phys => Real.exp (-(M.charge T.p.1) * ‖y‖) • mixedPointValue JQ 0 y
  refine ⟨J,regJ,capJ,readJ,?_⟩
  intro ε low
  refine ⟨g,Q,θ,v,E.twoHoleSecondTrace (T.two j) c R Z (M.charge T.p.1) (s/4) d b,k,W,
    bound,?_,cv,trace,?_,pair,hW,hWn,?_,?_⟩
  · rw [ev]
    exact lift.2
  · intro y hy
    rw [lowEv y hy]
    exact low y (mem_ball_zero_iff.mp hy)
  · exact read.mono fun _ hz hy => hz (ball_subset_ball hw' hy)
  · intro q fix ψ smooth compact supp
    exact law q fix ψ smooth compact (supp.trans (ball_subset_ball hw'))

end ThermalCrystals.Ground.CFinalGDRetained
