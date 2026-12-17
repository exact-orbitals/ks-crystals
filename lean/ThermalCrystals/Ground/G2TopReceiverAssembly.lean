import ThermalCrystals.Ground.G2TopReceiverPhysical
import ThermalCrystals.Ground.G2TopReceiverUpper
import ThermalCrystals.Ground.TwoHoleFirstLiftStatements

/-! # Conditional assembly on the original G1 representative -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- The only action supplied by the lower lane is at the input orders:
T2 log rows and first-lift rows of the same signed slots. It receives the
physical tail cell and just the field clause of the padded first lift.
The upper projection, target-dimension regularity, common representative,
smaller chart and axis trace are constructed here. -/
theorem twoHole_lifted_sources_2G_of_lower_rows
    (h2B : twoHole_conormal_tail_2B_statement)
    (hG1 : twoHole_lifted_sources_G1_statement)
    (hFirst : twoHole_firstLiftLevel_statement)
    (hLower : ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
      (r₀ s₀ : ℝ), TwoHoleCentreData M c p_R r₀ s₀ →
      ∀ (m₀ : ℕ) (ε δ oB oL : ℝ), 0 < ε → ε < 1/2 → 0 < δ → 0 < oB → 0 < oL →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ u : ℝ, 0 < u ∧ ∃ v : ℝ, 0 < v ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ (r s rB sB rL sL : ℝ), 0 < r → r ≤ u → r ≤ 1 → r ≤ r₀ → r ≤ oB →
        r ≤ rB → r ≤ rL → 0 < s → s ≤ v → s ≤ s₀ → s ≤ sB → s ≤ sL →
      ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
      ∀ (C_shift C B : ℝ), 0 ≤ C_shift → 0 ≤ C → 0 ≤ B →
      ∃ L₀ : ℕ, ∃ BT BL : (d : Fin (m₀+1)) → Fin d.val → ℝ,
        (∀ d e, 0 ≤ BT d e) ∧ (∀ d e, 0 ≤ BL d e) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
          (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
          (d : Fin (m₀+1)) (a : Fin (2*d.val+1)),
          let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
          let J₁ := E.twoHolePhysicalSmoothMask c R (2*δ)
          let W := E.twoHoleWeightW1Mul η c R Z ζ (oL+ρ) .field
          let slot := E.g2TopLowerSlot hN g η c R Z ζ (oL+ρ) δ d.val a
          TwoHoleTailCell M c R Z ζ m₀ (2*m₀+2) 1 ε δ rB sB oB η ρ C_shift C l hl E hN →
          (∀ e : Fin d.val, ∀ β : Fin (2*e.val+1),
            ∃ J : List (Fin (2*e.val+3)) → List (Fin 3) → PartialWaveSpace e.val × Phys → K,
              IsMixedSobolevJet (e.val+3) 2 J ∧ mixedJetNormSq J (e.val+3) 2 ≤ B^2 ∧
              (∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace e.val × Phys)),
                J [] [] z = p (‖z.1‖,z.2)) ∧
              (∀ᵐ z ∂(volume : Measure (PartialWaveSpace e.val × Phys)),
                z.1 ∈ ball 0 rL → z.2 ∈ ball 0 sL →
                J [] [] z = J₁ (W (E.twoHoleLiftedMode hN c R Z ζ e.val β z)))) →
          G2Top.LowerRows d.val r s ε (BT d) (BL d) (fun e t y =>
            ∑ ι : Fin (d.val-e.val) → Fin 3, slot e.val ι t y)) :
    twoHole_lifted_sources_2G_statement := by
  classical
  intro Λ M c p_R r₀ s₀ hc m₀ ε hε hε' R Z ζ
  obtain ⟨δG,hδG,G₁⟩ := hG1 M c p_R r₀ s₀ hc m₀ ε hε hε'
  obtain ⟨δF,hδF,first⟩ := hFirst M c p_R r₀ s₀ hc m₀ ε hε hε'
  obtain ⟨δB,hδB,upper⟩ := g2_top_receiver_upper_of_2B h2B M c p_R r₀ s₀ hc m₀ hε hε'
  refine ⟨min δG (min δF δB),lt_min hδG (lt_min hδF hδB),?_⟩
  intro δ hδ hδ'
  obtain ⟨δg,hδ''⟩ := le_min_iff.mp hδ'
  obtain ⟨δf,δb⟩ := le_min_iff.mp hδ''
  obtain ⟨rG,hrG,hrG₀,sG,hsG,hsG₀,ρG,hρG,oG,hoG,g1⟩ := G₁ δ hδ δg
  obtain ⟨rL,hrL,_,sL,hsL,_,ρF,hρF,oL,hoL,lift⟩ := first δ hδ δf
  obtain ⟨rB,sB,oB,hoB,rU,hrU,_,hrUB,hrU1,sU,hsU,_,hsUB,ρU,hρU,up⟩ := upper δ hδ δb
  obtain ⟨u,hu,v,hv,ρA,hρA,act⟩ := hLower M c p_R r₀ s₀ hc m₀ ε δ oB oL hε hε' hδ hoB hoL
  obtain ⟨L,hL,LS,join⟩ := g2_top_receiver_physical M c R hc.ne_centre
    (mul_pos (by norm_num : (0:ℝ) < 4) hc.r₀_pos) hc.sep_c hδ
  let r := min (min rG rL) (min (min rU L) (min u oB))
  let s := min (min sG sL) (min (min sU L) v)
  let ρ₀ := min (min ρG ρF) (min (min ρU ρA) (L/2))
  have hr : 0 < r := lt_min (lt_min hrG hrL) (lt_min (lt_min hrU hL) (lt_min hu hoB))
  have hs : 0 < s := lt_min (lt_min hsG hsL) (lt_min (lt_min hsU hL) hv)
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hρG hρF) (lt_min (lt_min hρU hρA) (half_pos hL))
  have hrg : r ≤ rG := (min_le_left _ _).trans (min_le_left _ _)
  have hsg : s ≤ sG := (min_le_left _ _).trans (min_le_left _ _)
  have hru : r ≤ rU := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsu : s ≤ sU := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr' : r/2 ≤ r := half_le_self hr.le
  have hs' : s/2 ≤ s := half_le_self hs.le
  refine ⟨r/2,half_pos hr,hr'.trans (hrg.trans hrG₀),s/2,half_pos hs,hs'.trans (hsg.trans hsG₀),
    ρ₀,hρ₀,oG,hoG,?_⟩
  intro η ρ hη hρ
  obtain ⟨hg,hrest⟩ := le_min_iff.mp hρ
  obtain ⟨hρg,hρf⟩ := le_min_iff.mp hg
  obtain ⟨ha,hρs⟩ := le_min_iff.mp hrest
  obtain ⟨hρu,hρa⟩ := le_min_iff.mp ha
  obtain ⟨LG,CG,hCG,read⟩ := g1 η hη hρg
  obtain ⟨LF,B,hB,field⟩ := lift η hη hρf
  obtain ⟨C_shift,C,hshift,hC,LU,A,_,source⟩ := up r s hr hru hs hsu η hη hρu
  obtain ⟨LA,BT,BL,hT,hBL,action⟩ := act r s rB sB rL sL hr
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hru.trans hrU1)
    (hrg.trans hrG₀) ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hru.trans hrUB) ((min_le_left _ _).trans (min_le_right _ _))
    hs ((min_le_right _ _).trans (min_le_right _ _)) (hsg.trans hsG₀)
    (hsu.trans hsUB) ((min_le_left _ _).trans (min_le_right _ _))
    η hη hρa C_shift C B hshift hC hB
  have hrS : r ≤ L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsS : s ≤ L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  choose cost hcost pay using fun d : Fin (m₀+1) => join r s ε hr hrS hs hsS hε hε' η hη hρs
    Z ζ (oG+ρ) (oB+ρ) (oL+ρ) d.val CG (A d) (BT d) (BL d) (hT d) (hBL d)
  let T := ∑ d, cost d
  have hT' : 0 ≤ T := Finset.sum_nonneg fun d _ => hcost d
  let N := max CG (Real.sqrt T)
  have hCG' : CG^2 ≤ N^2 := pow_le_pow_left₀ hCG (le_max_left _ _) 2
  have hN' : T ≤ N^2 := (Real.sq_sqrt hT').symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  refine ⟨max (max LG LF) (max LU (max LA LS)),N,hCG.trans (le_max_left _ _),?_⟩
  intro l hl₀ hl E hN S K
  obtain ⟨hlG,hlF⟩ := max_le_iff.mp (max_le_iff.mp hl₀).1
  obtain ⟨hlU,hlAS⟩ := max_le_iff.mp (max_le_iff.mp hl₀).2
  obtain ⟨hlA,hlS⟩ := max_le_iff.mp hlAS
  obtain ⟨g,hg1⟩ := read l hlG hl E hN
  obtain ⟨tail,hup⟩ := source l hlU hl E hN
  refine ⟨g,?_⟩
  intro k hk a
  let d : Fin (m₀+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  constructor
  · intro w i hi J_i W
    obtain ⟨J,hJ,hcJ,hp,hb⟩ := hg1 k hk a w i hi
    refine ⟨J,hJ,hcJ.trans hCG',hp,?_⟩
    filter_upwards [hb] with z hz hx hy
    exact hz (ball_subset_ball (hr'.trans hrg) hx) (ball_subset_ball (hs'.trans hsg) hy)
  · have lower := action l hl hlA E hN g d a tail (fun e β =>
      field l hlF hl E hN e.val (e.isLt.le.trans hk) β .field)
    obtain ⟨J,hJ,hcJ,hp,hb⟩ := hg1 k hk a .one 0 (by decide)
    have base : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
        z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
        J [] [] z = E.twoHoleDepthSmoothMask c R δ 0 (E.twoHoleWeightW1Mul η c R Z ζ (oG+ρ) .one
          (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z)) := by
      filter_upwards [hb] with z hz hx hy
      exact hz (ball_subset_ball hrg hx) (ball_subset_ball hsg hy)
    obtain ⟨G,hG,hP,hp',hb',ht,htr⟩ := pay d l hl hlS E hN g a (hup g d a) lower J hJ hcJ hp base
    have hle : cost d ≤ N^2 := (Finset.single_le_sum (f := cost)
      (fun j _ => hcost j) (Finset.mem_univ d)).trans hN'
    exact ⟨G,hG,hP.trans hle,hp',hb',ht,htr.trans hle⟩

end ThermalCrystals.Ground
