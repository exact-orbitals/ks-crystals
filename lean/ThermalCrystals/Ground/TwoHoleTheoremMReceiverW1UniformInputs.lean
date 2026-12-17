import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1UniformData
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerRetained
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate

/-! # One retained G1 cell and the half-scale kinetic lift -/

noncomputable section
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport M1Tight

private theorem tower_midpoint_cap (m : ℕ) {b : ℝ} (hb : 0 < b) (A D : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ d ≤ m, midpointBudget (window (2*d+3) hb) (d+1) 2 A D ≤ C := by
  let f := fun d : ℕ => midpointBudget (window (2*d+3) hb) (d+1) 2 A D
  obtain ⟨K,hK⟩ := ((Set.finite_Iic m).image f).bddAbove
  exact ⟨max 0 K,le_max_left _ _,fun d hd =>
    (show f d ≤ K from hK ⟨d,hd,rfl⟩).trans (le_max_right _ _)⟩

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport M1Tight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Select the half-scale kinetic family once, alongside the whole
retained G1 family. The measurements of every W₁ weight use the same
observation and the same pre-cell caps. -/
theorem twoHoleTheoremM_uniform_inputs
    (h2B : twoHole_conormal_tail_2B_statement) (first : twoHole_firstLiftLevel_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ) (hc : TwoHoleCentreData M c p r₀ s₀)
    (m : ℕ) (ε : ℝ) (he : 0 < ε) (gap : ε < 1/2) :
    let R := crystalNucleus M p
    let Z := centreCharge M c
    let ζ : ℝ := M.charge p.1
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ rG > (0:ℝ), rG ≤ r₀ ∧ ∃ sG > (0:ℝ), sG ≤ s₀ ∧
    ∃ rB sB : ℝ, rG ≤ rB ∧ sG ≤ sB ∧
    ∃ b > (0:ℝ), b < min rG 1 / 4 ∧ b < sG ∧
    ∃ ρ₀ > (0:ℝ), ∃ oG > (0:ℝ),
    ∀ (μ : NeutralSmear) {ρ : ℝ}, GreenSmear ρ μ.profile → ρ ≤ ρ₀ →
    ∃ Csh CB G C A D : ℝ, 0 ≤ Csh ∧ 0 ≤ CB ∧ 0 ≤ G ∧ 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ D ∧
    ∃ N : ℕ, ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3),
      TwoHoleTailCell M c R Z ζ m (m+1) 1 (ε/2) (δ/4) rB sB oG μ ρ Csh CB l hl E hn ∧
      (∀ g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green,
        ∀ d ≤ m, ∀ i : Fin (2*d+1), ∀ w : TwoHoleWeightW1, ∀ k ≤ 3,
          ∃ Y, TopZeroChartJet (d := d) (d+1) G rG sG (fun z =>
            E.twoHoleDepthSmoothMask c R δ k (E.twoHoleWeightW1Mul μ c R Z ζ (oG+ρ) w
              (E.twoHoleLiftedSource hn g c R Z ζ (δ/2) d i z))) Y) ∧
      ∀ d ≤ m, ∀ i : Fin (2*d+1), ∀ wt : TwoHoleWeightW1,
        E.M1WeightMeasurements wt hn μ c R Z ζ (oG+ρ) δ (b/2)
          (if wt = .field then C else A) A (if wt = .field then D else A) d i := by
  intro R Z ζ
  obtain ⟨δG,pG,source⟩ := twoHole_lifted_sources_G1_retained_of_2B h2B M c p r₀ s₀ hc m ε he gap
  obtain ⟨δL,pL,lift⟩ := first M c p r₀ s₀ hc m ε he gap
  refine ⟨min δG δL,lt_min pG pL,?_⟩
  intro δ hδ small
  obtain ⟨dg,dl⟩ := le_min_iff.mp small
  obtain ⟨rG,hrG,rg,sG,hsG,sg,rB,rb,sB,sb,ρG,hρG,oG,hoG,graded⟩ := source δ hδ dg
  obtain ⟨rL,hrL,_,sL,hsL,_,ρL,hρL,oL,_,wide⟩ :=
    lift (δ/2) (half_pos hδ) ((half_le_self hδ.le).trans dl)
  let t := min (min (min rG 1 / 4) sG) (min rL sL)
  have ht : 0 < t := lt_min (lt_min (div_pos (lt_min hrG zero_lt_one) (by norm_num)) hsG)
    (lt_min hrL hsL)
  let b := t/2
  have hb : 0 < b := half_pos ht
  obtain ⟨⟨br,bs⟩,⟨lr,ls⟩⟩ :
      (b < min rG 1 / 4 ∧ b < sG) ∧ b < rL ∧ b < sL := by
    simpa only [t,lt_min_iff] using (show b < t from half_lt_self ht)
  have fit : b < min rB 1 / 4 :=
    br.trans_le (div_le_div_of_nonneg_right (min_le_min rb le_rfl) (by norm_num))
  refine ⟨rG,hrG,rg,sG,hsG,sg,rB,sB,rb,sb,b,hb,br,bs,
    min ρG ρL,lt_min hρG hρL,oG,hoG,?_⟩
  intro μ ρ hμ hρ
  obtain ⟨ρg,ρl⟩ := le_min_iff.mp hρ
  obtain ⟨Csh,sh,CB,cb,NG,G,pg,cell⟩ := graded μ hμ ρg
  obtain ⟨NL,A,pa,kin⟩ := wide μ hμ ρl
  obtain ⟨D,pd,pair⟩ := g1_retained_field_pair m Z hb fit (bs.trans_le sb) cb he gap
  obtain ⟨C,pc,price⟩ := tower_midpoint_cap m hb A D
  refine ⟨Csh,CB,G,C,A,D,sh,cb,pg,pc,pa,pd,max NG NL,?_⟩
  intro l large hl E hn
  obtain ⟨lg,ll⟩ := max_le_iff.mp large
  obtain ⟨tail,rows⟩ := cell l lg hl E hn
  refine ⟨tail,rows,?_⟩
  intro d hd i wt
  have data := E.m1_tower_retained_mode hn μ hμ c R Z ζ oL oG hδ hb lr.le ls.le d i
    (price d hd) (kin l ll hl E hn d hd i) (pair E hδ hμ tail d hd i)
  exact E.m1_uniform_measurements hn μ c R Z ζ oL oG ρ hδ hb lr.le ls.le d i wt
    (kin l ll hl E hn d hd i) data

end ThermalCrystals.Ground
