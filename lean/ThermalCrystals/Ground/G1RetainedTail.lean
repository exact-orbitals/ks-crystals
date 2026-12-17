import ThermalCrystals.Ground.EmptyShellGreen
import ThermalCrystals.Ground.TwoHolePacketGeometry
import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff
import ThermalCrystals.Ground.G1RungTwoBaseAssembly
import ThermalCrystals.Ground.G1RungTwoWeightedCombined
import ThermalCrystals.Ground.TheoremJFormTransfer
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleFirstLiftStatements

/-! # Retaining the physical tail together with the G1 source family

The depth-two construction uses the tail before choosing a Green representative.
Keep that order through the mask change so the caller can use the representative
inside the tail for every degree, harmonic, weight and mask.
-/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q*l^3-2
local notation "K" => ColumnSpace' S ncol

/-- On the support of the output mask both sharp first-tag extensions
use the physical increment. Commute the mask through each integrable
sphere separately, without comparing the ungated lifts. -/
theorem g1_masked_source_change_sharp (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green) (c R : Phys) (Z ζ : ℝ)
    {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u)
    (k : ℕ) (a : Fin (2*k+1)) (z : PartialWaveSpace k × Phys) :
    let x := fun ω : sphere (0 : Phys) 1 => ‖z.1‖ • (ω : Phys)
    let b := fun t ω => E.firstTagSymbol hN g c R t (x ω) z.2
    let f := fun t ω => E.twoHoleBMultiplier hN g c R t (x ω) z.2
      (E.twoHoleGaugedColumn hN c R ζ (x ω,z.2))
    (∀ ω, BddSymbol (b ((δ/4)/2) ω)) → Integrable (f ((δ/4)/2)) sphMeasure →
    (∀ ω, BddSymbol (b (δ/2) ω)) → Integrable (f (δ/2)) sphMeasure →
    E.twoHolePhysicalSmoothMask c R u (E.twoHoleLiftedSource hN g c R Z ζ ((δ/4)/2) k a z) =
      E.twoHolePhysicalSmoothMask c R u (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z) := by
  intro x b f hb₁ hf₁ hb₂ hf₂
  let X := cellPoint S c
  let Y := cellPoint S R
  let j := twoHoleSmooth X Y (u/(l:ℝ)) ncol
  let J := E.twoHolePhysicalSmoothMask c R u
  have hj : BddSymbol j := ⟨measurable_twoHoleSmooth _ _ _ _,1,abs_twoHoleSmooth_le _ _ _ _⟩
  have h₁ : ((δ/4)/2)/(l:ℝ) ≤ u/(l:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hδ,hu]) (by positivity)
  have h₂ : (δ/2)/(l:ℝ) ≤ u/(l:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hδ,hu]) (by positivity)
  have same (ω : sphere (0 : Phys) 1) : J (f ((δ/4)/2) ω) = J (f (δ/2) ω) := by
    have e : j * b ((δ/4)/2) ω = j * b (δ/2) ω := by
      funext p
      rw [Pi.mul_apply,Pi.mul_apply]
      by_cases hp : p ∈ twoHoleSupport X Y (u/(l:ℝ)) ncol
      · unfold b firstTagSymbol
        rw [indicator_of_mem (twoHoleSupport_anti h₁ ncol hp),
          indicator_of_mem (twoHoleSupport_anti h₂ ncol hp)]
      · have hz : twoHoleSymbol X Y (u/(l:ℝ)) ncol p = 0 := indicator_of_notMem hp _
        have hu' := hδ.trans_le hu
        have hjp : j p = 0 := twoHoleSmooth_eq_zero (show 0 < u/(l:ℝ) by positivity) hz
        rw [hjp,zero_mul,zero_mul]
    let v := E.twoHoleGaugedColumn hN c R ζ (x ω,z.2)
    change ((spectatorMul' S ncol j).comp (spectatorMul' S ncol (b ((δ/4)/2) ω))) v =
      ((spectatorMul' S ncol j).comp (spectatorMul' S ncol (b (δ/2) ω))) v
    rw [← spectatorMul'_mul hj (hb₁ ω),← spectatorMul'_mul hj (hb₂ ω),e]
  have he : J (∫ ω, Yk ⟨k,a⟩ ω • f ((δ/4)/2) ω ∂sphMeasure) =
      J (∫ ω, Yk ⟨k,a⟩ ω • f (δ/2) ω ∂sphMeasure) := by
    calc
      _ = ∫ ω, J (Yk ⟨k,a⟩ ω • f ((δ/4)/2) ω) ∂sphMeasure :=
        (J.integral_comp_comm (integrable_Yk_smul ⟨k,a⟩ hf₁)).symm
      _ = ∫ ω, J (Yk ⟨k,a⟩ ω • f (δ/2) ω) ∂sphMeasure := by
        refine integral_congr_ae (.of_forall fun ω => ?_)
        change J (Yk ⟨k,a⟩ ω • f ((δ/4)/2) ω) = J (Yk ⟨k,a⟩ ω • f (δ/2) ω)
        rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, same ω]
      _ = _ := J.integral_comp_comm (integrable_Yk_smul ⟨k,a⟩ hf₂)
  simp only [twoHoleLiftedSource,ContinuousLinearMap.map_smul_of_tower]
  exact congrArg (fun v : K => -(Real.exp (twoHoleKappa Z k * ‖z.1‖) * (‖z.1‖⁻¹ ^ k)) • v) he

end GroundCell

/-- Retain the shell data at the weighted construction's own scale.
The chart comparison precedes the smear and the two costs precede the cell. -/
private theorem g1_retained_weighted (h2B : twoHole_conormal_tail_2B_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ) (hc : TwoHoleCentreData M c p_R r₀ s₀) (m₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/2) :
    let R := crystalNucleus M p_R
    let Z := centreCharge M c
    let ζ : ℝ := M.charge p_R.1
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r₀ ∧ ∃ s' : ℝ, 0 < s' ∧ s' ≤ s₀ ∧
    ∃ rB : ℝ, r' ≤ rB ∧ ∃ sB : ℝ, s' ≤ sB ∧
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ o : ℝ, 0 < o ∧
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
    ∃ Csh : ℝ, 0 ≤ Csh ∧ ∃ CB : ℝ, 0 ≤ CB ∧
    ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ l : ℕ, L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3),
      let S := Λ.supercell l hl
      let K := ColumnSpace' S (M.q*l^3-2)
      TwoHoleTailCell M c R Z ζ m₀ (m₀+1) 1 (ε/2) δ rB sB o η ρ Csh CB l hl E hN ∧
      ∀ g : GreenLocalRepresentative S E.cell.green,
        ∀ k ≤ m₀, ∀ (a : Fin (2*k+1)) (w : TwoHoleWeightW1),
          let J₂ := E.twoHoleDepthSmoothMask c R δ 2
          let W := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
          ∃ J : List (Fin (2*k+3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
            IsMixedSobolevJet (k+1) 2 J ∧ mixedJetNormSq J (k+1) 2 ≤ C^2 ∧
            (∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
              J [] [] z = p (‖z.1‖,z.2)) ∧
            (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
              z.1 ∈ ball 0 r' → z.2 ∈ ball 0 s' → J [] [] z =
                J₂ (W (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z))) := by
  classical
  intro R Z ζ
  have hRc : R ≠ c := hc.ne_centre
  obtain ⟨d,hd,LG,geo⟩ := eventually_dist_twoHoleProjection_ge Λ hRc.symm
  obtain ⟨δB,hδB,body⟩ := twoHole_conormal_tail_2B_statement_iff.mp h2B M c p_R r₀ s₀ hc
    m₀ (m₀+1) 1 (ε/2) zero_le_one (half_pos hε) ((half_lt_self hε).trans hε')
  refine ⟨min δB d,lt_min hδB hd,?_⟩
  intro δ hδ small
  obtain ⟨hbδ,hgδ⟩ := le_min_iff.mp small
  obtain ⟨rB,hrB,hr₀,sB,hsB,hs₀,ρB,hρB,o,ho,fromSmear⟩ := body δ hδ hbδ
  let I := Fin (m₀+1)
  have hD : 0 < 4*r₀ := mul_pos (by norm_num) hc.r₀_pos
  choose rad radpos source using fun i : I =>
    g1_rungTwo_weighted_combined M c R hRc i.val hD hc.sep_c hδ
  let a₀ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) rad
  have ha₀ : 0 < a₀ := (Finset.lt_inf'_iff _).mpr fun i _ => radpos i
  have shr (i : I) : a₀ ≤ rad i := Finset.inf'_le _ (Finset.mem_univ i)
  let K₀ := ‖toCoordCLM Λ‖
  have hK : 0 ≤ K₀ := norm_nonneg _
  have hdist₀ : 0 < ‖R-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hRc)
  let T := min r₀ (min (‖R-c‖/4) (δ/(8*(K₀+1))))
  have hT : 0 < T := lt_min hc.r₀_pos (lt_min (by positivity) (by positivity))
  have hTD : T+T ≤ 4*r₀ := by linarith only [show T ≤ r₀ from min_le_left _ _,hT]
  have hTR : T ≤ ‖R-c‖/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hTK : T * (8*(K₀+1)) ≤ δ := (le_div_iff₀ (by positivity : 0 < 8*(K₀+1))).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hfit : ‖toCoordCLM Λ‖ * (T+T) < δ/4 := by
    change K₀ * (T+T) < δ/4
    linarith only [hTK,hT]
  obtain ⟨LI,inj⟩ := exists_supercell_injectivity_gt Λ T
  let r := min (min rB a₀) (min 1 (min o (T/4)))
  let s := min (min sB a₀) (T/8)
  have hr : 0 < r := lt_min (lt_min hrB ha₀) (lt_min zero_lt_one (lt_min ho (by positivity)))
  have hs : 0 < s := lt_min (lt_min hsB ha₀) (by positivity)
  obtain ⟨hrb,hra⟩ := le_min_iff.mp (show r ≤ min rB a₀ from min_le_left _ _)
  obtain ⟨hr1,hr₁⟩ := le_min_iff.mp (show r ≤ min 1 (min o (T/4)) from min_le_right _ _)
  obtain ⟨hro,hrT⟩ := le_min_iff.mp hr₁
  have hsb : s ≤ sB := (min_le_left _ _).trans (min_le_left _ _)
  have hsa : s ≤ a₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hsT : s < T/4 := lt_of_le_of_lt (show s ≤ T/8 from min_le_right _ _) (by linarith only [hT])
  have hsep : s + T ≤ ‖R-c‖/2 := by linarith only [hsT,hTR,hT]
  let r' := r/8
  let s' := s/2
  have hr' : 0 < r' := div_pos hr (by norm_num)
  have hs' : 0 < s' := half_pos hs
  have hrr : r' < r/4 := by unfold r'; linarith only [hr]
  have hss : s' < s := half_lt_self hs
  have hr4 : 0 < r/4 := by positivity
  refine ⟨r',hr',by linarith only [hrr,hr,hrb,hr₀],s',hs',hss.le.trans (hsb.trans hs₀),
    rB,by linarith only [hrr,hr,hrb],sB,hss.le.trans hsb,
    min ρB (min (T/4) (a₀/2)),lt_min hρB
      (lt_min (by positivity) (half_pos ha₀)),o,ho,?_⟩
  intro η ρ hη hρ
  obtain ⟨hρb,hρ₂⟩ := le_min_iff.mp hρ
  obtain ⟨hρT,hρa⟩ := le_min_iff.mp hρ₂
  have hrρ : r + ρ < T := by linarith only [hrT,hρT,hT]
  obtain ⟨u,hu,hur⟩ := exists_between hrr
  obtain ⟨v,hv,hvs⟩ := exists_between hss
  obtain ⟨C_shift,hshift,LB,C,hC,tail⟩ := fromSmear η hη hρb
  choose LP N hN₀ run using fun i : I =>
    source i hr hr1 (hra.trans (shr i)) hs (hsa.trans (shr i)) hrT hsT hsep hTD hfit η hη
      (hρa.trans (div_le_div_of_nonneg_right (shr i) (by norm_num))) hrρ hC
      (half_lt_self hε) hε.le (ShellRates.radialCutoff_contDiff (n := 3) hs' hv)
      (ShellRates.radialCutoff_hasCompactSupport hs' hv)
      ((ShellRates.radialCutoff_tsupport hs' hv).trans (closedBall_subset_ball hvs))
  choose A hA assemble using fun i : I =>
    g1_rungTwo_base_assembly i.val hr4 hε'
      (ShellRates.radialCutoff_contDiff (n := 2*i.val+3) hr' hu)
      (ShellRates.radialCutoff_hasCompactSupport hr' hu)
      ((ShellRates.radialCutoff_tsupport hr' hu).trans (closedBall_subset_ball hur))
  let B := fun i : I => Real.sqrt (A i)*N i
  have hB (i : I) : 0 ≤ B i := mul_nonneg (Real.sqrt_nonneg _) (hN₀ i)
  let cap := ∑ i, B i
  refine ⟨C_shift,hshift,C,hC,max (max LG LI) (max LB (Finset.univ.sup LP)),
    cap,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro l hl₀ hl E hN S K
  obtain ⟨hlG,hlI⟩ := max_le_iff.mp (max_le_iff.mp hl₀).1
  obtain ⟨hlB,hlP⟩ := max_le_iff.mp (max_le_iff.mp hl₀).2
  have hdist : 4*(((δ/4)/2)/(l:ℝ)) ≤ dist (cellPoint S c) (cellPoint S R) := by
    refine le_trans ?_ (geo l hl hlG)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hδ,hgδ]) (by positivity)
  have cell := tail l hlB hl E hN
  refine ⟨cell,?_⟩
  intro g k hk a w J₂ W
  have hJ : J₂ = E.twoHolePhysicalSmoothMask c R (2*δ) := by
    change E.twoHolePhysicalSmoothMask c R ((8*δ)/(2:ℝ)^2) = _
    rw [show 8*δ/(2:ℝ)^2 = 2*δ by ring]
  rw [hJ]
  let i : I := ⟨k,Nat.lt_succ_of_le hk⟩
  have hi : i.val ≤ m₀ := hk
  have hj : i.val+1 ≤ m₀+1 := Nat.succ_le_succ hi
  have hlp : LP i ≤ l := (Finset.le_sup (f := LP) (Finset.mem_univ i)).trans hlP
  obtain ⟨P,F,hm,hF,control,logs,bot,plateau⟩ :=
    run i l hl hlp hN E (inj l hl hlI) hdist g cell le_rfl hi hj hrb hsb hro w a
  obtain ⟨jet,cost⟩ := assemble i K P F hm control logs bot
  let χ := ShellRates.radialCutoff (n := 2*k+3) hr' hu
  let J := g1RungTwoSlicedJet k (r/4) χ P
  have hcap : B i ≤ cap := Finset.single_le_sum (f := B) (fun j _ => hB j)
    (Finset.mem_univ i)
  refine ⟨J,jet,?_,?_,?_⟩
  · refine le_trans ?_ (pow_le_pow_left₀ (hB i) hcap 2)
    unfold B
    rw [mul_pow,Real.sq_sqrt (hA i)]
    exact cost.trans (mul_le_mul_of_nonneg_left hF (hA i))
  · let profile (q : ℝ × Phys) := if q.1 < r/4 then
      ShellRates.radialBump hr' hu (q.1^2) • P 0 [] (Real.log q.1) q.2 else 0
    refine ⟨profile,.of_forall fun z => ?_⟩
    by_cases hx : z.1 ∈ ball 0 (r/4)
    · simp only [J,g1RungTwoSlicedJet,chartCutoffJet_nil,indicator_of_mem hx,
        DyadicAssembly.jet_nil,profile,mem_ball_zero_iff.mp hx,if_true,χ,ShellRates.radialCutoff]
    · have hn' : ¬ ‖z.1‖ < r/4 := fun h => hx (mem_ball_zero_iff.mpr h)
      simp only [J,g1RungTwoSlicedJet,chartCutoffJet_nil,indicator_of_notMem hx,
        smul_zero,profile,hn',if_false]
  · filter_upwards [plateau] with z hz hx hy
    have hx' := ball_subset_ball hrr.le hx
    have hy' := ball_subset_ball hss.le hy
    have hχ : χ z.1 = 1 := ShellRates.radialCutoff_eq_one hr' hu (mem_ball_zero_iff.mp hx).le
    simp only [J,g1RungTwoSlicedJet,chartCutoffJet_nil,indicator_of_mem hx',
      DyadicAssembly.jet_nil,hχ,one_smul]
    exact hz hx' hy' (ShellRates.radialCutoff_eq_one hs' hv (mem_ball_zero_iff.mp hy).le)

/-- The original four-mask family and its generating tail have the same
observation radius. The tail form is at width δ/8, while the source uses
the sharp cutoff δ/2. Specialize the family at the Green representative
obtained by opening a copy of the first conjunct. -/
theorem twoHole_lifted_sources_G1_retained_of_2B (h2B : twoHole_conormal_tail_2B_statement) :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (m₀ : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
        ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
        ∃ rB : ℝ, r_chart ≤ rB ∧ ∃ sB : ℝ, s_chart ≤ sB ∧
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r_obs : ℝ, 0 < r_obs ∧
        ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
          ∃ Csh : ℝ, 0 ≤ Csh ∧ ∃ CB : ℝ, 0 ≤ CB ∧
          ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
              (hN : 2 ≤ M.q * l ^ 3),
              let S := Λ.supercell l hl
              let K := ColumnSpace' S (M.q * l ^ 3 - 2)
              TwoHoleTailCell M c R Z ζ m₀ (m₀+1) 1 (ε/2) (δ/4) rB sB r_obs η ρ Csh CB l hl E hN ∧
              ∀ g : GreenLocalRepresentative S E.cell.green,
                ∀ (k : ℕ), k ≤ m₀ → ∀ (a : Fin (2 * k + 1)),
                  -- (G1): weighted first-level source regularity H_X^{k+1} H_y^2(K)
                  (∀ (w : TwoHoleWeightW1) (i : ℕ), i ≤ 3 →
                    let J_i := E.twoHoleDepthSmoothMask c R δ i
                    let W := E.twoHoleWeightW1Mul η c R Z ζ (r_obs + ρ) w
                    ∃ J_G1 : List (Fin (2 * k + 3)) → List (Fin 3) → PartialWaveSpace k × Phys → K,
                      IsMixedSobolevJet (k + 1) 2 J_G1 ∧
                      mixedJetNormSq J_G1 (k + 1) 2 ≤ C ^ 2 ∧
                      (∃ profile : ℝ × Phys → K,
                        ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                          J_G1 [] [] z = profile (‖z.1‖, z.2)) ∧
                      (∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
                        z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                          J_G1 [] [] z =
                            J_i (W (E.twoHoleLiftedSource hN g c R Z ζ (δ / 2) k a z)))) := by
  intro Λ M c p_R r₀ s₀ hc m₀ ε hε hε' R Z ζ
  obtain ⟨δ₀,hδ₀,source⟩ := g1_retained_weighted h2B M c p_R r₀ s₀ hc m₀ hε hε'
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ hsmall
  have hd : 0 < δ/4 := by positivity
  obtain ⟨r,hr,hrr,s,hs,hss,rB,hrB,sB,hsB,ρ₀,hρ₀,o,ho,run⟩ :=
    source (δ/4) hd (by linarith only [hδ,hsmall])
  have hRc : R ≠ c := hc.ne_centre
  have hD : 0 < 4*r₀ := mul_pos (by norm_num) hc.r₀_pos
  obtain ⟨A,hA,LA,small⟩ := g1_rungTwo_physical_guards M c R hRc hD hc.sep_c hd
  obtain ⟨B,hB,LB,large⟩ := g1_rungTwo_physical_guards M c R hRc hD hc.sep_c hδ
  let L := min A B
  have hL : 0 < L := lt_min hA hB
  let r' := min r L
  let s' := min s L
  have hr' : r' ≤ r := min_le_left _ _
  have hs' : s' ≤ s := min_le_left _ _
  have hrL : r' ≤ L := min_le_right _ _
  have hsL : s' ≤ L := min_le_right _ _
  refine ⟨r',lt_min hr hL,hr'.trans hrr,s',lt_min hs hL,hs'.trans hss,
    rB,hr'.trans hrB,sB,hs'.trans hsB,
    min ρ₀ (L/2),lt_min hρ₀ (half_pos hL),o,ho,?_⟩
  intro η ρ hη hρ
  obtain ⟨hρ₁,hρ₂⟩ := le_min_iff.mp hρ
  obtain ⟨Csh,hsh,CB,hCB,L₀,C,hC,cell⟩ := run η hη hρ₁
  refine ⟨Csh,hsh,CB,hCB,max L₀ (max LA LB),C,hC,?_⟩
  intro l hl₀ hl E hN S K
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hl₀
  obtain ⟨hlA,hlB⟩ := max_le_iff.mp hl₂
  obtain ⟨tail,jet⟩ := cell l hl₁ hl E hN
  refine ⟨tail,?_⟩
  intro g k hk a w i hi J W
  obtain ⟨P,hP,cost,⟨p,hp⟩,base⟩ := jet g k hk a w
  let U := J.restrictScalars ℝ
  have hU : ‖U‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_twoHoleSmoothMask_le S (M.q*l^3-2) (cellPoint S c) (cellPoint S R)
      (((8*δ)/(2:ℝ)^i)/(l:ℝ))
  refine ⟨fun v y z => U (P v y z),hP.map_clm U,?_,⟨fun z => U (p z),?_⟩,?_⟩
  · refine (mixedJetNormSq_map_clm_le hP U).trans ?_
    have hsq : ‖U‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hU
    exact (mul_le_of_le_one_left (mixedJetNormSq_nonneg P (k+1) 2) hsq).trans cost
  · filter_upwards [hp] with z hz
    exact congrArg (fun x => U x) hz
  have hLA : L ≤ A := min_le_left _ _
  have hLB : L ≤ B := min_le_right _ _
  have ga := small r' s' (hrL.trans hLA) (hsL.trans hLA) η hη
    (hρ₂.trans (div_le_div_of_nonneg_right hLA (by norm_num))) l hl hlA E hN g ζ k
  have gb := large r' s' (hrL.trans hLB) (hsL.trans hLB) η hη
    (hρ₂.trans (div_le_div_of_nonneg_right hLB (by norm_num))) l hl hlB E hN g ζ k
  let u := (8*δ)/(2:ℝ)^i
  have hu : δ ≤ u := by
    have hi' : (2:ℝ)^i ≤ 8 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans
      (by norm_num)
    unfold u
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^i),mul_comm δ]
    exact mul_le_mul_of_nonneg_right hi' hδ.le
  have nest (v : K) : J (E.twoHoleDepthSmoothMask c R (δ/4) 2 v) = J v := by
    change E.twoHolePhysicalSmoothMask c R u
      (E.twoHolePhysicalSmoothMask c R ((8*(δ/4))/(2:ℝ)^2) v) = E.twoHolePhysicalSmoothMask c R u v
    exact E.twoHolePhysicalSmoothMask_comp_of_two_le c R (by positivity)
      (by linarith only [hu]) v
  have comm (v : K) : J (W v) = W (J v) :=
    (E.g1_rungTwo_weight_transfer η hη c R Z ζ (o+ρ) u w _ (BddSymbol.const 1) v).2
  filter_upwards [base,ga,gb] with z hz ha hb hx hy
  obtain ⟨_,ba,_,_,fa⟩ := ha hx hy
  obtain ⟨_,bb,_,_,fb⟩ := hb hx hy
  have he := E.g1_masked_source_change_sharp hN g c R Z ζ hδ hu k a z ba fa bb fb
  change J (P [] [] z) = J (W (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z))
  have e := hz (ball_subset_ball hr' hx) (ball_subset_ball hs' hy)
  refine (congrArg (fun x => J x) e).trans ((nest _).trans ?_)
  exact (comm _).trans ((congrArg (fun x => W x) he).trans (comm _).symm)

/-- The G1 source family alone: take the Green representative carried by the
retained tail. -/
theorem twoHole_lifted_sources_G1_of_2B (h2B : twoHole_conormal_tail_2B_statement) :
    twoHole_lifted_sources_G1_statement := by
  intro Λ M c p_R r₀ s₀ hc m₀ ε hε hε' R Z ζ
  obtain ⟨δ₀,hδ₀,run⟩ := twoHole_lifted_sources_G1_retained_of_2B h2B M c p_R r₀ s₀ hc m₀ ε hε hε'
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨r,hr,hr₀,s,hs,hs₀,_,_,_,_,ρ₀,hρ₀,o,ho,cell⟩ := run δ hδ small
  refine ⟨r,hr,hr₀,s,hs,hs₀,ρ₀,hρ₀,o,ho,?_⟩
  intro η ρ hη hρ
  obtain ⟨_,_,_,_,L₀,C,hC,jet⟩ := cell η hη hρ
  refine ⟨L₀,C,hC,?_⟩
  intro l hl₀ hl E hN S K
  obtain ⟨tail,jet⟩ := jet l hl₀ hl E hN
  obtain ⟨g,_⟩ := tail
  exact ⟨g,jet g⟩

end ThermalCrystals.Ground
