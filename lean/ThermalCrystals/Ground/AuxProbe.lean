import ThermalCrystals.Ground.AuxWave
import ThermalCrystals.Ground.ShortCoulomb

/-! Test M3 on the residual after wave smoothing. Only the ambient
evaluation of that residual needs to be small. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- The evaluated M2 axis, and M3 on the same physical form. -/
def auxProbeAt (s L H C CT K r ε : ℝ) (η : NeutralSmear) (d j : ℕ) (f : Phys → ℂ) : Prop :=
  let E := T.seq.ensemble j
  let hn := (Nat.sub_add_cancel (T.two j)).symm
  let J := E.twoHolePhysicalSmoothMask c R (8*(s/4))
  ∃ (g : GreenLocalRepresentative S(j) E.cell.green)
    (Q : E.NormingExteriorForm hn g (cellPoint S(j) c) (cellPoint S(j) R)
      ((s/4/2)/(T.seq.size j:ℝ)) C)
    (θ : Q.Carrier) (v : Phys → Q.Carrier) (V k : Phys → T.TestColumn j)
    (W : List (Fin 3) → Phys → T.TestColumn j),
    ‖θ‖ ≤ H ∧
    (∀ᵐ p ∂columnMeasure' S(j) N(j), Q.evaluation θ p ≠ 0 → T.auxPlateau η r s K j p) ∧
    Continuous v ∧
    (∀ y ∈ ball (0:Phys) L, J (V y) = Q.evaluation (v y)) ∧
    (∀ y ∈ ball (0:Phys) L, ‖Q.evaluation (v y)‖ ≤ ε) ∧
    (∀ y ∈ ball (0:Phys) L, f y = (C:ℂ) * inner ℂ (Q.evaluation θ) (Q.evaluation (v y)) -
      inner ℂ θ (v y)) ∧
    IsHilbertSobolevJet 2 W ∧ hilbertJetNormSq W 2 ≤ CT^2 ∧
    (∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 L → W [] y = J (k y)) ∧
    ∀ u : Q.Carrier, J (Q.evaluation u) = Q.evaluation u →
      ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 L →
      (∫ y : Phys, (-(1/2:ℝ) * (∑ i : Fin 3,
        iteratedFDeriv ℝ 2 ψ y (fun _ => EuclideanSpace.single i (1:ℝ))) -
        ((M.charge T.p.1) / ‖y‖) * ψ y) • inner ℂ (Q.evaluation u) (V y)) =
      ∫ y : Phys, ψ y • (inner ℂ (Q.evaluation u) (k y) -
        (E.twoHoleRegularFormPair hn g (cellPoint S(j) c) (cellPoint S(j) R)
          Z (M.charge T.p.1) 0 y (Q.evaluation u) (J (V y)) -
          ((twoHoleKappa Z d ^ 2 / 2 : ℝ) : ℂ) * inner ℂ (Q.evaluation u) (V y)))

private def probeWeight (z : ℝ) (ψ : Phys → ℝ) (y : Phys) : ℝ :=
  -(1/2:ℝ) * Laplacian.laplacian ψ y - (z / ‖y‖) * ψ y


private theorem probe_integral {L z A B : ℝ} {ψ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball 0 L)
    {F G I : Phys → ℂ} (cf : Continuous F) (mg : AEStronglyMeasurable G volume)
    (bg : ∀ y ∈ ball (0:Phys) L, ‖G y‖ ≤ A)
    (bi : ∀ y ∈ ball (0:Phys) L, ‖I y‖ ≤ B)
    (eq : (∫ y, probeWeight z ψ y • I y) = ∫ y, ψ y • (F y + G y)) :
    ‖∫ y, ψ y • F y‖ ≤ (∫ y, ‖probeWeight z ψ y‖) * B + (∫ y, ‖ψ y‖) * A := by
  have ip : Integrable (fun y => ‖probeWeight z ψ y‖) := by
    have h := theoremJ_integrable_coulombTest (ζ := z) (f := fun _ => (1:ℂ)) (M := 1)
      hψ hc hs aestronglyMeasurable_const (by simp)
    simpa only [probeWeight,norm_smul,norm_one,mul_one] using h.norm
  have iq : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hc
  have iF : Integrable (fun y => ψ y • F y) :=
    (hψ.continuous.smul cf).integrable_of_hasCompactSupport hc.smul_right
  have iG : Integrable (fun y => ψ y • G y) := integrable_compact_axis_smul hψ.continuous hc hs mg.restrict bg
  simp only [smul_add,integral_add iF iG] at eq
  rw [← sub_eq_of_eq_add eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (ip.mul_const B) (ae_of_all _ fun y => ?_)
    rw [norm_smul]
    by_cases hy : y ∈ ball (0:Phys) L
    · exact mul_le_mul_of_nonneg_left (bi y hy) (norm_nonneg _)
    have out : y ∉ tsupport ψ := fun h => hy (hs h)
    simp [probeWeight,theoremJ_laplacian_eq_zero_of_notMem_tsupport out,
      image_eq_zero_of_notMem_tsupport out]
  · rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (iq.norm.mul_const A) (ae_of_all _ fun y => ?_)
    rw [norm_smul]
    by_cases hy : y ∈ ball (0:Phys) L
    · exact mul_le_mul_of_nonneg_left (bg y hy) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))]

private theorem probe_decay {a A : ℝ} {g : ℕ → ℂ} (ha : 0 < a)
    (cap : ∀ h > (0:ℝ), h ≤ a → ∃ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ‖g n‖ ≤ h * A + ε * B) : Tendsto g atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have small (x : ℝ) : ∃ h > (0:ℝ), h ≤ a ∧ h*x < δ/2 := by
    let h := min a (δ/2/(|x|+1))
    have hh : 0 < h := lt_min ha (by positivity)
    refine ⟨h,hh,min_le_left _ _,?_⟩
    have h' : h * (|x|+1) ≤ δ/2 := (le_div_iff₀ (by positivity : 0 < |x|+1)).mp
      (min_le_right a _)
    exact (mul_lt_mul_of_pos_left ((le_abs_self x).trans_lt (lt_add_one _)) hh).trans_le h'
  obtain ⟨h,hh,le,h1⟩ := small A
  obtain ⟨B,run⟩ := cap h hh le
  obtain ⟨ε,he,_,h2⟩ := small B
  filter_upwards [run ε he] with n hn
  rw [dist_zero_right]
  linarith only [hn,h1,h2]

set_option maxHeartbeats 1600000 in
/-- Test the wave residual directly in M3. Its ambient error multiplies
the bounded M3 source. All other errors multiply the small M2 axis. -/
theorem aux_probe (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0:ℝ), ∀ s > (0:ℝ), s ≤ s₀ →
    ∃ a > (0:ℝ), ∃ t₀ > (0:ℝ), ∃ r₀ > (0:ℝ),
    ∀ {η : NeutralSmear} {t r : ℝ}, GreenSmear t η.profile → t ≤ t₀ → 0 < r → r ≤ r₀ →
    ∀ {K L : ℝ}, 1 ≤ K → 0 < L → L ≤ a → ∀ {φ : ℕ → ℕ}, StrictMono φ →
    ∀ {d : ℕ} {C H CT : ℝ} {f : ℕ → Phys → ℂ},
    (∀ ε > (0:ℝ), ∀ᶠ n in atTop, T.auxProbeAt s L H C CT K r ε η d (φ n) (f n)) →
    ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball 0 L →
      Tendsto (fun n => ∫ y : Phys, ψ y • f n y) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,tag⟩ := mult M c T.p T.r T.r T.pair 0 0
  obtain ⟨w,hw,A,_,Jp,pair⟩ := twoHoleSelectedPairIncrement_joint_jets Λ T.pair.ne_centre.symm
  refine ⟨4*σ,by positivity,?_⟩
  intro s hs cut
  have hs' : 0 < s/4 := by positivity
  obtain ⟨a,ha,t₀,ht₀,r₀,hr₀,tag⟩ := tag (s/4) hs' (by linarith only [cut])
  refine ⟨min w a,lt_min hw ha,t₀,ht₀,r₀,hr₀,?_⟩
  intro η t r hη ht hr small K L hK hL fit φ mono d C H CT f data ψ hψ hc supp
  obtain ⟨Jm,B,_,multAt⟩ := tag η hη ht r hr small (3*(3*K))
  obtain ⟨Ji,inj⟩ := exists_supercell_injectivity_gt Λ L
  obtain ⟨Jc,centres⟩ := twoHoleCentres_eventually Λ (c := c) («R» := R) T.pair.ne_centre
  obtain ⟨h₀,hh₀,wave⟩ := T.aux_wave (r := r) hη hs hK
  obtain ⟨Cb,hCb,holder⟩ := theoremJ_jet_halfHolder
  obtain ⟨_,_,embed⟩ := jet_embedding.{0} 3 2 (by norm_num)
  let Mv := max (B + A 0) 0
  let Mk := Cb * Real.sqrt (CT^2)
  let c₂ := ((twoHoleKappa Z d ^ 2 / 2 : ℝ) : ℂ)
  let m := ∫ y : Phys, ‖ψ y‖
  let p := ∫ y : Phys, ‖probeWeight (M.charge T.p.1) ψ y‖
  refine probe_decay (A := m * (H * Mk)) hh₀ ?_
  intro h hh he
  obtain ⟨D,hD,step⟩ := wave h hh he
  let E₀ := D * H + ‖(C:ℂ) + c₂‖ * (h*H) + ‖(C:ℂ)‖ * H + Mv * (h*H)
  refine ⟨p * (h*H) + m * E₀,?_⟩
  intro ε hε
  have large := T.seq.size_tendsto.comp mono.tendsto_atTop
  filter_upwards [data ε hε,mono.tendsto_atTop.eventually step,
    large.eventually_ge_atTop Jm,large.eventually_ge_atTop Jp,
    large.eventually_ge_atTop Ji,large.eventually_ge_atTop Jc] with n hn run jm jp ji jc
  let j := φ n
  let E := T.seq.ensemble j
  let hn' := (Nat.sub_add_cancel (T.two j)).symm
  let J := E.twoHolePhysicalSmoothMask c R (8*(s/4))
  obtain ⟨g,Q,θ,v,V,k,W,hθ,src,cv,ev,bv,read,hW,hWn,wk,law⟩ := hn
  obtain ⟨u,hu,us,graph⟩ := run Q θ src
  let x := Q.evaluation u
  let X := Q.evaluation θ
  let b := fun y => Q.evaluation (v y)
  have hu' : ‖x‖ ≤ h*H := hu.trans (mul_le_mul_of_nonneg_left hθ hh.le)
  have hX : ‖X‖ ≤ H := (Q.evaluation.le_opNorm θ).trans
    ((mul_le_of_le_one_left (norm_nonneg _) Q.contractive).trans hθ)
  have hH : 0 ≤ H := (norm_nonneg _).trans hθ
  have hl : (0:ℝ) < T.seq.size j := Nat.cast_pos.mpr (T.seq.size_pos j)
  have hJ : J x = x := T.mask_eight hs' x (us.mono fun _ h' nz => (h' nz).1)
  have innerJ (z : T.TestColumn j) : inner ℂ x (J z) = inner ℂ x z := by
    have adj := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleSmoothMask S(j) N(j) (cellPoint S(j) c) (cellPoint S(j) R)
        (8*(s/4)/(T.seq.size j:ℝ))) x z
    exact adj.symm.trans (congrArg (fun u => inner ℂ u z) hJ)
  have cb : Continuous b := Q.evaluation.continuous.comp cv
  have eval_eq (y : Phys) (hy : y ∈ ball (0:Phys) L) : J (V y) = b y := ev y hy
  have recB (y : Phys) (hy : y ∈ ball (0:Phys) L) :
      ∀ᵐ q ∂columnMeasure' S(j) N(j), x q ≠ 0 →
        |twoHoleOneTagIncrement M _ (T.seq.size_pos j) g (cellPoint S(j) R) y q.2.2.2| ≤ B := by
    filter_upwards [us] with q hq nz
    have lim := ball_subset_ball (fit.trans (min_le_right _ _)) hy
    have h' := (multAt (T.seq.size j) jm (T.seq.size_pos j) E g).1 q (hq nz)
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using! h'.2.2.2 0 (by decide) y lim
  obtain ⟨tst,mt,bt,tstEq⟩ := E.exists_measurable_receiverTests g (cellPoint S(j) c)
    (cellPoint S(j) R) x (inj _ (T.seq.size_pos j) ji).le (B + A 0)
  have reg (y : Phys) (hy : y ∈ ball (0:Phys) L) :
      E.twoHoleRegularFormPair hn' g (cellPoint S(j) c) (cellPoint S(j) R) Z (M.charge T.p.1) 0 y x (b y) =
        inner ℂ u (v y) - (C:ℂ) * inner ℂ x (b y) + inner ℂ (tst y) (b y) := by
    have hp := (pair _ jp (T.seq.size_pos j) E.cell.green_eq g 0 y
      (by simp [hw.le]) ((mem_ball_zero_iff.mp hy).le.trans (fit.trans (min_le_left _ _)))).2.2 0
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hp
    have hpair := E.testedPair_eq (hN := hn') (g := g)
      (centres _ (T.seq.size_pos j) jc).2
      (by positivity : 0 < (s/4/2)/(T.seq.size j:ℝ)) Q u (v y) 1 y (recB y hy) (tst y)
      (tstEq y hy (by
        filter_upwards [recB y hy] with q hq nz
        exact (abs_add_le _ _).trans (add_le_add (hq nz) hp.1)))
    rw [twoHoleSiteCharge_cellPoint_nucleus,twoHoleSiteCharge_cellPoint,
      Complex.ofReal_one,one_smul,one_mul] at hpair
    exact hpair
  let k' := hilbertRep (W [])
  have ck : Continuous k' := (holder _ W hW).1
  have bk (y : Phys) (hy : y ∈ ball (0:Phys) L) : ‖k' y‖ ≤ Mk :=
    ((holder _ W hW).2 L).1 y hy |>.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWn) hCb)
  let F := fun y => (C:ℂ) * inner ℂ X (b y) - inner ℂ θ (v y)
  let G := fun y => inner ℂ x (k' y) + inner ℂ (θ-u) (v y) +
    ((C:ℂ) + c₂) * inner ℂ x (b y) - (C:ℂ) * inner ℂ X (b y) - inner ℂ (tst y) (b y)
  let I := fun y => inner ℂ x (V y)
  have cf : Continuous F := (continuous_const.mul (continuous_const.inner cb)).sub
    (continuous_const.inner cv)
  have mg : AEStronglyMeasurable G volume := by
    have g₁ : Continuous (fun y => inner ℂ x (k' y) + inner ℂ (θ-u) (v y) +
        ((C:ℂ) + c₂) * inner ℂ x (b y) - (C:ℂ) * inner ℂ X (b y)) :=
      (((continuous_const.inner ck).add (continuous_const.inner cv)).add
        (continuous_const.mul (continuous_const.inner cb))).sub
        (continuous_const.mul (continuous_const.inner cb))
    exact g₁.aestronglyMeasurable.sub (mt.aestronglyMeasurable.inner cb.aestronglyMeasurable)
  have tested (y : Phys) (hy : y ∈ ball (0:Phys) L) : I y = inner ℂ x (b y) := by
    unfold I
    rw [← eval_eq y hy,innerJ]
  have bi (y : Phys) (hy : y ∈ ball (0:Phys) L) : ‖I y‖ ≤ (h*H)*ε := by
    rw [tested y hy]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hu' (bv y hy) (norm_nonneg _) (by positivity))
  have bg (y : Phys) (hy : y ∈ ball (0:Phys) L) : ‖G y‖ ≤ h*H*Mk + E₀*ε := by
    have h₁ := (norm_inner_le_norm (𝕜 := ℂ) x (k' y)).trans
      (mul_le_mul hu' (bk y hy) (norm_nonneg _) (by positivity))
    have h₂ := (graph (v y)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hθ hD)
      (bv y hy) (norm_nonneg _) (by positivity))
    have h₃ : ‖((C:ℂ) + c₂) * inner ℂ x (b y)‖ ≤ ‖(C:ℂ) + c₂‖ * (h*H*ε) := by
      rw [norm_mul,← tested y hy]
      exact mul_le_mul_of_nonneg_left (bi y hy) (norm_nonneg _)
    have h₄ : ‖(C:ℂ) * inner ℂ X (b y)‖ ≤ ‖(C:ℂ)‖ * (H*ε) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul hX (bv y hy) (norm_nonneg _) hH)) (norm_nonneg _)
    have hm : 0 ≤ Mv := le_max_right _ _
    have h₅ := (norm_inner_le_norm (𝕜 := ℂ) (tst y) (b y)).trans
      (mul_le_mul ((bt y).trans (mul_le_mul_of_nonneg_left hu' hm)) (bv y hy)
        (norm_nonneg _) (by positivity))
    unfold G
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅).trans_eq ?_)
    unfold E₀
    ring
  have eq : (∫ y, probeWeight (M.charge T.p.1) ψ y • I y) = ∫ y, ψ y • (F y + G y) := by
    have weak := law u hJ ψ hψ hc supp
    simp only [sum_iteratedFDeriv_eq_laplacian] at weak
    refine weak.trans (integral_congr_ae ?_)
    filter_upwards [(embed _ W hW).2.1,wk] with y h1 h2
    by_cases hy : y ∈ ball (0:Phys) L
    · have ek : inner ℂ x (k y) = inner ℂ x (k' y) := by
        rw [← innerJ (k y)]
        exact congrArg (fun t => inner ℂ x t) ((h2 hy).symm.trans h1.symm)
      change ψ y • (inner ℂ x (k y) -
        (E.twoHoleRegularFormPair hn' g (cellPoint S(j) c) (cellPoint S(j) R) Z (M.charge T.p.1) 0 y x
          (J (V y)) - c₂ * I y)) = _
      rw [ek,eval_eq y hy,reg y hy,tested y hy]
      unfold F G
      rw [inner_sub_left]
      apply congrArg (fun z : ℂ => ψ y • z)
      ring
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (supp h)),zero_smul,zero_smul]
  have same : (∫ y, ψ y • f n y) = ∫ y, ψ y • F y := by
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ ball (0:Phys) L
    · exact congrArg (fun z : ℂ => ψ y • z) (read y hy)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (supp h)),zero_smul,zero_smul]
  rw [same]
  refine (probe_integral hψ hc supp cf mg bg bi eq).trans_eq ?_
  unfold p m
  ring

end ThermalCrystals.Ground.CFinalGDRetained
