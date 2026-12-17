import ThermalCrystals.Ground.TwoHoleTheoremMFinalAxis
import ThermalCrystals.Ground.TwoHoleTheoremMFinalRectangle
import ThermalCrystals.Ground.TwoHoleTheoremMFinalTail
import ThermalCrystals.Ground.TwoHoleReceiverLifts
import ThermalCrystals.Ground.TwoHoleReceiverStatement
import ThermalCrystals.Ground.TwoHoleNeutralSmear
import ThermalCrystals.Ground.SobolevJetNative
import ThermalCrystals.Ground.TheoremJInstanceForm
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifference
import ThermalCrystals.Ground.TheoremJFormTransfer

/-! # Transfer a physical form column between independently chosen shifts -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {wide pad C C' : ℝ}

set_option maxHeartbeats 800000 in
/-- The inclusion of the physical form domains has a bounded linear
realization. In particular the preimage can be chosen measurably for
a whole mixed column. No further spatial or spectator cutoff is used. -/
theorem m2_top_zero_shift_map (hp : pad ≤ wide)
    (Q : E.NormingExteriorForm hn g X Y wide C)
    (P : E.NormingExteriorForm hn g X Y pad C') :
    ∃ T : Q.Carrier →L[ℂ] P.Carrier,
      (∀ v, P.evaluation (T v) = Q.evaluation v) ∧
      ∀ v, ‖T v‖ ≤ Real.sqrt (1 + max (C' - C) 0) * ‖v‖ := by
  choose t eq bd using E.normingExteriorForm_transfer hp Q P
  have inj := NormingFormRealization.evaluation_injective P
    (E.twoHoleShiftedFormPair_zero_zero g X Y C' 0 0)
  let A : Q.Carrier →ₗ[ℂ] P.Carrier :=
    { toFun := t
      map_add' := fun u v => inj (by simp only [eq, map_add])
      map_smul' := fun c u => inj (by simp only [eq, map_smul, RingHom.id_apply]) }
  have bound (v : Q.Carrier) : ‖A v‖ ≤ Real.sqrt (1 + max (C' - C) 0) * ‖v‖ := by
    have h := Real.sqrt_le_sqrt (bd v)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  exact ⟨A.mkContinuous _ bound, eq, bound⟩

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
attribute [local instance] InnerProductSpace.complexToReal

private theorem cap_all (m : ℕ) (B G T : ℝ) (A : ℕ → ℝ) :
    ∃ C : ℝ, B ≤ C ∧ T ≤ C ∧ ∀ d ≤ m, A d * (G^2 + B^2) ≤ C^2 := by
  let f := fun d => Real.sqrt (A d * (G^2+B^2))
  obtain ⟨K,hK⟩ := ((Set.finite_Iic m).image f).bddAbove
  let C := max (max B T) K
  have bc : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, bc, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro d hd
  have h : f d ≤ C := (show f d ≤ K from hK ⟨d, hd, rfl⟩).trans (le_max_right _ _)
  exact (Real.sqrt_le_iff.mp h).2

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 3800000 in
/-- Conditional final implication. The shared first lift is used only at
the finer trace scale. The 2G representative can differ from the one
chosen by the receiver lift. All budgets are chosen before the cell. -/
theorem twoHole_receiver_of_receiver_top_lifts
    (h2B : twoHole_conormal_tail_2B_statement)
    (h2G : twoHole_lifted_sources_2G_statement)
    (first : twoHole_firstLiftLevel_statement)
    (lifts : TheoremMReceiverTopLifts) : twoHole_receiver_statement := by
  intro Λ M c p r₀ s₀ centres m ε he gap R Z ζ
  obtain ⟨δt,pt,tail⟩ := twoHole_conormal_tail_2B_statement_iff.mp h2B
    M c p r₀ s₀ centres m 0 0 ε le_rfl he gap
  obtain ⟨δg,pg,src⟩ := h2G M c p r₀ s₀ centres m ε he gap
  obtain ⟨δk,pk,kin⟩ := first M c p r₀ s₀ centres m ε he gap
  obtain ⟨δu,pu,rect⟩ := lifts M c p r₀ s₀ centres m ε he gap
  obtain ⟨δa,pa,aux⟩ := theoremM_test_chart M c p centres
  obtain ⟨δf,pf,fields⟩ := exists_physical_secondTagFields M centres.ne_centre.symm
  refine ⟨min (min δt δg) (min (min δk δu) (min δa δf)),
    lt_min (lt_min pt pg) (lt_min (lt_min pk pu) (lt_min pa pf)), ?_⟩
  intro δ hδ small
  obtain ⟨⟨dt,dg⟩,⟨⟨dk,du⟩,⟨da,df⟩⟩⟩ :
      (δ ≤ δt ∧ δ ≤ δg) ∧ (δ ≤ δk ∧ δ ≤ δu) ∧ (δ ≤ δa ∧ δ ≤ δf) := by
    simpa only [le_min_iff] using small
  obtain ⟨rt,hrt,rt₀,st,hst,st₀,ρt,hρt,_,_,tcell⟩ := tail δ hδ dt
  obtain ⟨rg,hrg,_,sg,hsg,_,ρg,hρg,_,_,gcell⟩ := src δ hδ dg
  obtain ⟨rk,hrk,_,sk,hsk,_,ρk,hρk,_,_,kcell⟩ :=
    kin (δ/4) (by positivity) (by linarith)
  obtain ⟨ru,hru,su,hsu,ρu,hρu,ucell⟩ := rect δ hδ du
  obtain ⟨t,ht,chart⟩ := aux δ hδ da
  obtain ⟨a,ha,C,hC,D,_,K,_,Nf,fcell⟩ := fields (δ/2) (half_pos hδ) ((half_le_self hδ.le).trans df)
  let L := min (min (min rt st) (min rg sg)) (min (min rk sk) (min (min ru su) (min t a)))
  have hL : 0 < L := lt_min (lt_min (lt_min hrt hst) (lt_min hrg hsg))
    (lt_min (lt_min hrk hsk) (lt_min (lt_min hru hsu) (lt_min ht ha)))
  obtain ⟨⟨⟨tr,ts⟩,⟨gr,gs⟩⟩,⟨⟨kr,ks⟩,⟨⟨ur,us⟩,⟨lt,la⟩⟩⟩⟩ :
      ((L ≤ rt ∧ L ≤ st) ∧ (L ≤ rg ∧ L ≤ sg)) ∧
      (L ≤ rk ∧ L ≤ sk) ∧ (L ≤ ru ∧ L ≤ su) ∧ (L ≤ t ∧ L ≤ a) := by
    have h : L ≤ min (min (min rt st) (min rg sg)) (min (min rk sk) (min (min ru su) (min t a))) :=
      le_rfl
    simpa only [le_min_iff] using h
  obtain ⟨Na,acell⟩ := chart L hL lt
  refine ⟨L, hL, tr.trans rt₀, L, hL, ts.trans st₀, ?_⟩
  obtain ⟨η,hη⟩ := exists_neutralSmear_of_pos (lt_min (lt_min hρt hρg) (lt_min hρk hρu))
  have ρt' := (min_le_left (min ρt ρg) (min ρk ρu)).trans (min_le_left ρt ρg)
  have ρg' := (min_le_left (min ρt ρg) (min ρk ρu)).trans (min_le_right ρt ρg)
  have ρk' := (min_le_right (min ρt ρg) (min ρk ρu)).trans (min_le_left ρk ρu)
  have ρu' := (min_le_right (min ρt ρg) (min ρk ρu)).trans (min_le_right ρk ρu)
  obtain ⟨_,_,Nt,T,pt',htail⟩ := tcell η hη ρt'
  obtain ⟨Ng,G,_,hg⟩ := gcell η hη ρg'
  obtain ⟨Nk,A,_,hk⟩ := kcell η hη ρk'
  obtain ⟨S₀,Nu,H,pH,hu⟩ := ucell η hη ρu'
  let D₀ := Real.sqrt (1 + max (C-S₀) 0)
  let B := max H (D₀ * H)
  have pB : 0 ≤ B := pH.trans (le_max_left _ _)
  choose M₃ hM₃ m3 using fun d => theoremM_forcing_image d ζ L hL
  obtain ⟨Z₀,bz,tz,cap⟩ := cap_all m B G T M₃
  have pz := pB.trans bz
  refine ⟨C,hC,max (max Na Nf) (max (max Nt Ng) (max Nk Nu)),Z₀,pz,?_⟩
  intro l large hl E hn S K₀ hn' J₀
  obtain ⟨⟨ja,jf⟩,⟨⟨jt,jg⟩,⟨jk,ju⟩⟩⟩ :
      (Na ≤ l ∧ Nf ≤ l) ∧ (Nt ≤ l ∧ Ng ≤ l) ∧ (Nk ≤ l ∧ Nu ≤ l) := by
    simpa only [max_le_iff] using large
  obtain ⟨g,P,levels⟩ := hu l ju hl E hn
  obtain ⟨Q,⟨F⟩⟩ := fcell l hl jf E hn' g
  obtain ⟨test⟩ := acell l ja hl E hn hn' g
  obtain ⟨g',sources⟩ := hg l jg hl E hn
  obtain ⟨map,eq,bd⟩ := GroundCell.m2_top_zero_shift_map le_rfl P Q
  refine ⟨g,Q,?_,(htail l jt hl E hn).theoremM_restrict hrt hst tr ts pt' tz⟩
  intro d hd i
  have top := (levels d hd i).transfer ur us Q.evaluation map eq bd (Real.sqrt_nonneg _) pH
    (le_max_left H (D₀ * H)) (le_max_right H (D₀ * H))
  have sq := pow_le_pow_left₀ pB bz 2
  refine ⟨?_,?_⟩
  · obtain ⟨u,v,u₁,n₁,u₂,n₂,v₁,n₃,e,_,b⟩ := top
    exact ⟨u,v,u₁,n₁.trans sq,u₂,n₂.trans sq,v₁,n₃.trans sq,e,b⟩
  obtain ⟨U,V,ux,nx,_,_,v,nv,compat,rad,base⟩ := top
  obtain ⟨W,w,nw,rw',bw⟩ := hk l jk hl E hn d hd i .one
  have fine : TopZeroChartJet (d := d) (d+3) A L L (fun z =>
      E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hn c R Z ζ d i z)) W := by
    refine ⟨w,nw,rw',?_⟩
    filter_upwards [bw] with z h x y
    simpa only [E.twoHoleWeightW1Mul_one, ContinuousLinearMap.id_apply,
      show 2*(δ/4) = δ/2 by ring] using h (ball_subset_ball kr x) (ball_subset_ball ks y)
  have ev := compat [] [] (by simp) (by simp)
  obtain ⟨Y,y,ny,ry,by',_,_⟩ := (sources d hd i).2
  have source : TopZeroChartJet (d := d) (d+2) G L L (fun z =>
      E.twoHoleDepthSmoothMask c R δ 0 (E.twoHoleLiftedSource hn g' c R Z ζ (δ/2) d i z)) Y :=
    ⟨y,ny,ry,by'.mono fun _ e x u => e (ball_subset_ball gr x) (ball_subset_ball gs u)⟩
  have tight : TopZeroChartJet (d := d) (d+4) B L L (fun z =>
      J₀ (E.twoHoleLiftedMode hn c R Z ζ d i z)) U := ⟨ux,nx,rad,base⟩
  have m := E.theoremM_receiver_at_axis hn g g' c R hδ hL test F la Z ζ
    (twoHoleSiteCharge_cellPoint M l hl c) (twoHoleSiteCharge_cellPoint_nucleus M l hl p)
    d i fine source tight v ev
  have contract : ‖J₀.restrictScalars ℝ‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le ..
  obtain ⟨J,j,nj,ej⟩ := m3 d K₀ (J₀.restrictScalars ℝ) contract Y U y ux
  exact ⟨fun t => Real.exp (-ζ * ‖t‖) • twoHoleAxisGaugedForcing Y U t,
    J,@IsHilbertSobolevJet.native _ _ _ _ MeasureTheory.L2.innerProductSpace _ _ _ j,nj.trans ((mul_le_mul_of_nonneg_left (add_le_add ny nx) (hM₃ d)).trans (cap d hd)),ej,m.2⟩

end ThermalCrystals.Ground
