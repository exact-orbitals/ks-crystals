import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0PhysicalMode
import ThermalCrystals.Ground.TwoHoleReceiverLifts
import ThermalCrystals.Ground.FirstLiftFineChart
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0WindowCosts

/-! # Joint receiver lifts on the Green representative supplied by 2G -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport LiftRegularity

/-- The retained G₁ modes work for every green. Choose the 2G
representative once and keep the entire principal form. G₂ needs no
weight observation. -/
theorem twoHoleTheoremM_receiver_top_lifts_of_2B_2G_first
    (h2B : twoHole_conormal_tail_2B_statement)
    (h2G : twoHole_lifted_sources_2G_statement)
    (first : twoHole_firstLiftLevel_statement) : TheoremMReceiverTopLifts := by
  intro Λ M c p r₀ s₀ hc m ε he gap R Z ζ
  obtain ⟨δH,pH,upper⟩ := h2G M c p r₀ s₀ hc m ε he gap
  obtain ⟨δg,pg,retained⟩ :=
    twoHoleTheoremM_uniform_inputs h2B first M c p r₀ s₀ hc m ε he gap
  obtain ⟨δb,pb,original⟩ := twoHole_conormal_tail_2B_statement_iff.mp h2B
    M c p r₀ s₀ hc 0 1 1 ε zero_le_one he gap
  obtain ⟨δp,pp,principal⟩ := firstLift_fine_principal_chart M hc.ne_centre.symm
  obtain ⟨δt,pt,tests⟩ := theoremM_test_chart M c p hc
  refine ⟨min δH (min (min δg δb) (min δp δt)),lt_min pH (lt_min (lt_min pg pb) (lt_min pp pt)),?_⟩
  intro δ hδ width
  obtain ⟨dh,⟨dg,db⟩,⟨dp,dt⟩⟩ : δ ≤ δH ∧ (δ ≤ δg ∧ δ ≤ δb) ∧ δ ≤ δp ∧ δ ≤ δt := by
    simpa only [le_min_iff] using width
  obtain ⟨rH,hrH,_,sH,hsH,_,ρH,pρH,_,_,upperCell⟩ := upper δ hδ dh
  obtain ⟨rG,_,_,sG,_,_,_,_,_,_,u,hu,ur,us,ρG,pG,oG,po,rows⟩ := retained δ hδ dg
  obtain ⟨r₂,hr₂,_,s₂,hs₂,_,ρB,pB,oB,_,tail⟩ := original δ hδ db
  obtain ⟨a,ha,b,hb,ba,C,hC,D,hD,B,_,Np,chart⟩ := principal δ hδ dp
  have half := (half_le_self hδ.le).trans dt
  obtain ⟨x,hx,sharp⟩ := tests (δ/2) (half_pos hδ) half
  obtain ⟨y,hy,fine⟩ := tests ((δ/2)/2) (half_pos (half_pos hδ))
    ((half_le_self (half_pos hδ).le).trans half)
  let r := min (min rH sH) (min (min b u) (min (min r₂ s₂) (min (x/2) (y/2))))
  have hr : 0 < r := lt_min (lt_min hrH hsH) (lt_min (lt_min hb hu)
    (lt_min (lt_min hr₂ hs₂) (lt_min (half_pos hx) (half_pos hy))))
  obtain ⟨⟨rh,sh⟩,⟨rb,ru⟩,⟨⟨rr,rs⟩,⟨rx,ry⟩⟩⟩ :
      (r ≤ rH ∧ r ≤ sH) ∧ (r ≤ b ∧ r ≤ u) ∧ (r ≤ r₂ ∧ r ≤ s₂) ∧ r ≤ x/2 ∧ r ≤ y/2 := by
    have h : r ≤ min (min rH sH) (min (min b u) (min (min r₂ s₂) (min (x/2) (y/2)))) := le_rfl
    simpa only [le_min_iff] using h
  obtain ⟨Ns,sharpCell⟩ := sharp (2*r) (by positivity) (by linarith only [rx])
  obtain ⟨Nf,fineCell⟩ := fine (2*r) (by positivity) (by linarith only [ry])
  let L := r/8
  have hL : 0 < L := by unfold L; positivity
  have lw : L ≤ u/2 := by unfold L; linarith only [hr,ru]
  have br : u/2 ≤ rG := by linarith only [hu,ur,min_le_left rG (1:ℝ)]
  have bs : u/2 ≤ sG := (half_le_self hu.le).trans us.le
  have lr : L ≤ r := by unfold L; linarith only [hr]
  let W : ∀ d, M1PhysicalCuts d r L := fun d => Classical.choice (m1_physical_cuts d hr hL)
  refine ⟨L/8/2,by positivity,L/8/2,by positivity,
    min ρH (min ρG ρB),lt_min pρH (lt_min pG pB),?_⟩
  intro μ ρ hμ hρ
  obtain ⟨ρh,ρg,ρb⟩ : ρ ≤ ρH ∧ ρ ≤ ρG ∧ ρ ≤ ρB := by simpa only [le_min_iff] using hρ
  obtain ⟨Nh,M₂,_,source⟩ := upperCell μ hμ ρh
  obtain ⟨_,_,M₁,A,A₁,D₀,_,_,_,_,_,_,Ng,retCell⟩ := rows μ hμ ρg
  obtain ⟨Csh,_,Nb,CB,hCB,tailCell⟩ := tail μ hμ ρb
  obtain ⟨cap,pc,priceH⟩ := m2_receiver_cap Λ m W δ Z ζ C D B A₁ M₂
  refine ⟨C,max Nh (max (max Np (max Ns Nf)) (max Ng Nb)),cap,pc,?_⟩
  intro l large hl E hn S hn'
  obtain ⟨jh,⟨jp,⟨js,jf⟩⟩,⟨jg,jb⟩⟩ :
      Nh ≤ l ∧ (Np ≤ l ∧ Ns ≤ l ∧ Nf ≤ l) ∧ Ng ≤ l ∧ Nb ≤ l := by
    simpa only [max_le_iff] using large
  obtain ⟨g,physical⟩ := source l jh hl E hn
  obtain ⟨Q,mat,F,G,cut,cx,cy,U,rep,modes⟩ := chart l hl jp E hn g
  obtain ⟨sharpTest⟩ := sharpCell l js hl E hn hn' g
  obtain ⟨fineTest⟩ := fineCell l jf hl E hn hn' g
  obtain ⟨_,family,measurements⟩ := retCell l jg hl E hn
  have ordered := tailCell l jb hl E hn
  refine ⟨g,Q,?_⟩
  intro d hd i mode
  obtain ⟨X,_,_,_,unit,_⟩ := measurements d hd i .one
  obtain ⟨Y₂,jet,bd,rad,base,_⟩ := (physical d hd i).2
  exact E.m2_receiver_physical_mode (hN' := hn') (M₁ := M₁) (M₂ := M₂) (A := A₁)
    (U := X) (Y₂ := Y₂) (oB := oB) (Csh := Csh) hn g c R Z ζ
    (twoHoleSiteCharge_cellPoint M l hl c) (twoHoleSiteCharge_cellPoint_nucleus M l hl p)
    hδ Q μ hμ oG sharpTest fineTest d i (W d) F G ha hD mat ba cut U rep cx cy modes
    hr rb hL le_rfl lw (lw.trans br) (lw.trans bs) (lr.trans rh) (lr.trans sh)
    hCB gap rr rs ordered unit (family g d hd i) ⟨jet,bd,rad,base⟩
    (priceH d hd)

end ThermalCrystals.Ground
