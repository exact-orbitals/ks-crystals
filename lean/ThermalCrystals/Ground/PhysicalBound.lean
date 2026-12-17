import ThermalCrystals.Ground.TheoremJTestedEquationStatements
import ThermalCrystals.Ground.PhysicalSource
import ThermalCrystals.Ground.OneHoleJetAnnularL2
import ThermalCrystals.Ground.PhysicalConormalTwoColumnBudget
import ThermalCrystals.Ground.GenericSelectedPairJointJets

/-! Bound the sum of the two displacement terms on the *same* test by
projecting the full potential increment. Only the multiplier on the
support of that test must be bounded independently of the volume. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

private theorem projection_mass {d : ℕ} (a : Fin (2*d+1)) {L : ℝ}
    {V : Phys × Phys → ℂ} (m : AEStronglyMeasurable V (volume.restrict (ball 0 L))) :
    AEStronglyMeasurable (degreeLift d a V) (volume.restrict (ball 0 L)) ∧
    (∫⁻ z in ball (0 : Chart d) L, ‖degreeLift d a V z‖ₑ^2) ≤
      partialWaveArea d * ∫⁻ z in ball 0 L, ‖V z‖ₑ^2 := by
  let I := (ball (0 : Phys × Phys) L).indicator V
  have mi : AEStronglyMeasurable I volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr m
  let W := mi.mk I
  have hm : StronglyMeasurable W := mi.stronglyMeasurable_mk
  have eq : I =ᵐ[volume] W := mi.ae_eq_mk
  have e : degreeLift d a V =ᵐ[volume.restrict (ball 0 L)] degreeLift d a W := by
    filter_upwards [ae_restrict_of_ae (degreeLift_congr_ae a eq),
      ae_restrict_mem measurableSet_ball] with z hz mem
    exact (degreeLift_indicator a mem V).symm.trans hz
  refine ⟨(aestronglyMeasurable_degreeLift a hm.aestronglyMeasurable).restrict.congr e.symm,?_⟩
  have ev : (∫⁻ z, ‖W z‖ₑ^2) = ∫⁻ z in ball 0 L, ‖V z‖ₑ^2 := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr_ae
    filter_upwards [eq] with z hz
    rw [← hz]
    by_cases h : z ∈ ball (0 : Phys × Phys) L <;> simp [I,h]
  let w (r : ℝ) := ENNReal.ofReal ((r⁻¹ ^ d)^2)
  have hw : Measurable w := by unfold w; fun_prop
  have hle := lintegral_sphereMap_le (d := d) (hm.eNorm.pow_const 2) hw (C := 1)
    ENNReal.one_ne_top fun r hr => by
      unfold w
      rw [one_mul,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show r^(2*d+2)*(r⁻¹^d)^2 = (r*r⁻¹)^(2*d)*r^2 by
        rw [mul_pow, pow_add, ← pow_mul, Nat.mul_comm d 2,mul_right_comm],
        mul_inv_cancel₀ hr.ne',one_pow,one_mul]
  rw [mul_one,ev] at hle
  refine le_trans (le_of_eq (lintegral_congr_ae
    (e.mono fun z hz => congrArg (fun x : ℂ => ‖x‖ₑ^2) hz))) ?_
  refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono fun z => ?_).trans hle)
  rw [degreeLift,eNorm_smul,Real.eNorm_eq_ofReal (by positivity),mul_pow,
    ← ENNReal.ofReal_pow (by positivity)]
  exact mul_le_mul_right (oneHole_enorm_angCoeff_sq_le ⟨d,a⟩ (fun x => W (x,z.2)) ‖z.1‖
    (hm.comp_measurable (measurable_id.prodMk measurable_const))) _

private theorem projection_test {d : ℕ} (a : Fin (2*d+1)) {L : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F G : Phys × Phys → H} (f : IntegrableOn F (ball 0 L)) (g : IntegrableOn G (ball 0 L))
    (t : Phys → H) (ξ : H) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      inner ℂ (t z.2) (degreeLift d a F z) + inner ℂ ξ (degreeLift d a G z) =
      degreeLift d a (fun p => inner ℂ (t p.2) (F p) + inner ℂ ξ (G p)) z := by
  filter_upwards [AxisBootstrap.ae_integrable_sphereSlice (d := d) f,
    AxisBootstrap.ae_integrable_sphereSlice (d := d) g] with z hf hg
  let k : SphIdx := ⟨d,a⟩
  let r := ‖z.1‖
  let T := innerSL ℂ (t z.2)
  let J := innerSL ℂ ξ
  change T (degreeLift d a F z) + J (degreeLift d a G z) =
    (r⁻¹^d) • angCoeff k (fun x => T (F (x,z.2)) + J (G (x,z.2))) r
  unfold degreeLift angCoeff
  rw [T.map_smul_of_tower,J.map_smul_of_tower,← smul_add,
      ← T.integral_comp_comm (integrable_Yk_smul k hf),
      ← J.integral_comp_comm (integrable_Yk_smul k hg),
      ← integral_add (T.integrable_comp (integrable_Yk_smul k hf))
        (J.integrable_comp (integrable_Yk_smul k hg))]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  rw [T.map_smul_of_tower,J.map_smul_of_tower,smul_add]

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S N

private theorem frozen_read (g : GreenLocalRepresentative S E.cell.green) (X Y : Cell)
    (y : Phys) (ξ t v : ColumnSpace' S n)
    (h : t =ᵐ[columnMeasure' S n] fun p =>
      ((twoHoleOneTagIncrement M l hl g Y y p.2.2.2 + twoHoleSelectedPairIncrement g X Y 0 y : ℝ)
        : ℂ) * ξ p) : E.frozenIncrement g X Y y ξ v = inner ℂ t v := by
  let b : ℂ := twoHoleSelectedPairIncrement g X Y 0 y
  have e : (∫ p, (twoHoleOneTagIncrement M l hl g Y y p.2.2.2 : ℂ) * (conj (ξ p) * v p)
      ∂columnMeasure' S n) = inner ℂ (t - b • ξ) v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub t (b • ξ),Lp.coeFn_smul b ξ,h] with p h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3,Pi.smul_apply,smul_eq_mul]
    simp only [RCLike.inner_apply,map_sub,map_mul,b,Complex.conj_ofReal]
    push_cast
    ring
  unfold frozenIncrement
  rw [e,inner_sub_left,inner_smul_left]
  simp [b]

private theorem physical_test_bound (hn : 2 ≤ M.q*l^3) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Phys) (s : ℝ) (z : Phys × Phys) (ξ t v : K) {B D : ℝ}
    (outer : ∀ q ∈ twoHoleExteriorSet N (cellPoint S c) (cellPoint S R) (s / (l : ℝ)),
      |E.twoHoleFirstTagIncrement hn g c R z.1 z.2 q| ≤ D)
    (supp : ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 →
      p ∈ twoHoleSupport (cellPoint S c) (cellPoint S R) (s/(l:ℝ)) N)
    (ht : t =ᵐ[columnMeasure' S N] fun p =>
      ((twoHoleOneTagIncrement M l hl g (cellPoint S R) z.2 p.2.2.2 +
        twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 z.2 : ℝ) : ℂ) * ξ p)
    (cap : ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 →
      |E.twoHolePotentialIncrement (Nat.sub_add_cancel hn).symm g
        (cellPoint S c) (cellPoint S R) z p.2.2.2| ≤ B) :
    ‖inner ℂ t v + inner ℂ ξ (E.twoHoleBMultiplier hn g c R s z.1 z.2 v)‖ ≤ B * ‖ξ‖ * ‖v‖ := by
  let P := twoHoleSupport (cellPoint S c) (cellPoint S R) (s/(l:ℝ)) N
  let m := P.indicator (fun p => E.twoHoleFirstTagIncrement hn g c R z.1 z.2 p.2.2.2)
  have hm : Measurable m := ((E.measurable_firstTagIncrement hn g c R z.1 z.2).comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd))).indicator (measurableSet_twoHoleSupport ..)
  have bd : ∀ p, |m p| ≤ max D 0 := by
    intro p
    by_cases h : p ∈ P
    · unfold m
      rw [indicator_of_mem h]
      exact (outer _ (mem_twoHoleExteriorSet_of_mem_twoHoleSupport h)).trans (le_max_left ..)
    · simp only [m,indicator_of_notMem h,abs_zero,le_max_right]
  let W := spectatorMul' S N m
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (show IsSelfAdjoint W from isSelfAdjoint_spectatorMul' hm bd)
  change ‖inner ℂ t v + inner ℂ ξ (W v)‖ ≤ _
  rw [← show inner ℂ (W ξ) v = inner ℂ ξ (W v) from sym ξ v,← inner_add_left]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_add t (W ξ),ht,spectatorMul'_coe hm bd ξ,cap,supp]
    with p add h1 h2 h3 h4
  change W ξ p = _ at h2
  rw [add,Pi.add_apply,h1,h2]
  by_cases h : ξ p = 0
  · simp [h]
  have hp : p ∈ P := h4 h
  rw [show m p = E.twoHoleFirstTagIncrement hn g c R z.1 z.2 p.2.2.2 from indicator_of_mem hp _,← add_mul,← Complex.ofReal_add,
    E.twoHoleOneTagIncrement_eq_increment (Nat.sub_add_cancel hn).symm g
      (cellPoint S c) (cellPoint S R) z.2 p.2.2.2,sub_add_cancel,
    E.twoHoleFirstTagIncrement_eq, (show ∀ a b : ℝ, a + (b - a) = b from by intros; ring), norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h3 h) (norm_nonneg _)

/-- The global exterior bound D can depend on this cell. The mass estimate
only uses B on the test's support. -/
theorem displacement_bound (hn : 2 ≤ M.q*l^3) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Phys) {s L B D U : ℝ} (hs : 0 < s) (hi : L ≤ greenInjectivityRadius S)
    (ξ : K) (hξ : ‖ξ‖ ≤ U) (fixed : E.twoHolePhysicalSmoothMask c R (2*s) ξ = ξ)
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hn g c R s z.1 z.2)
      (ball 0 L))
    (outer : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet N (cellPoint S c) (cellPoint S R) (s / (l : ℝ)),
      |E.twoHolePotentialIncrement (Nat.sub_add_cancel hn).symm g (cellPoint S c)
        (cellPoint S R) z q| ≤ D)
    (hB : 0 ≤ B)
    (cap : ∀ z ∈ ball (0 : Phys × Phys) L, ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 →
      |E.twoHolePotentialIncrement (Nat.sub_add_cancel hn).symm g
        (cellPoint S c) (cellPoint S R) z p.2.2.2| ≤ B)
    {P : ℝ≥0∞} (hp : P ≠ ⊤)
    (mass : (∫⁻ z in ball (0 : Phys × Phys) L, ‖E.twoHoleChartColumn hn c R z‖ₑ^2) ≤ P)
    (d : ℕ) (a : Fin (2*d+1)) :
    let f := fun z : Chart d => E.frozenIncrement g (cellPoint S c) (cellPoint S R) z.2 ξ
      (E.twoHoleHarmonicCoeff hn c R d a ‖z.1‖ z.2) + E.twoHoleTestedBSource hn g c R s d a ξ z
    AEStronglyMeasurable f (volume.restrict (ball 0 L)) ∧
    (∫⁻ z in ball 0 L, ‖f z‖ₑ^2) ≤
      partialWaveArea d * (ENNReal.ofReal (B*U)^2 * P) := by
  intro f
  let X := cellPoint S c
  let Y := cellPoint S R
  let F := E.twoHoleChartColumn hn c R
  let G := fun z : Phys × Phys => E.twoHoleBMultiplier hn g c R s z.1 z.2 (F z)
  have hN := (Nat.sub_add_cancel hn).symm
  have lp : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have supp := mem_twoHoleSupport_of_smoothMask_fixed
    (show 0 < 2*s/(l:ℝ) by positivity)
    (show s/(l:ℝ) ≤ 2*s/(l:ℝ) from div_le_div_of_nonneg_right (by linarith) lp.le)
    (show twoHoleSmoothMask S N X Y (2*s/(l:ℝ)) ξ = ξ from fixed)
  have at0 (y : Phys) (hy : y ∈ ball (0:Phys) L) :
      ((0:Phys),y) ∈ ball (0:Phys × Phys) L := by
    have h := mem_ball_zero_iff.mp hy
    rw [mem_ball_zero_iff,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact h
  have bg (z : Phys × Phys) (hz : z ∈ ball (0 : Phys × Phys) L)
      (q) (hq : q ∈ twoHoleExteriorSet N X Y (s/(l:ℝ))) :
      |E.twoHoleFirstTagIncrement hn g c R z.1 z.2 q| ≤ max (D+D) 0 := by
    have hy := mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz))
    rw [E.twoHoleFirstTagIncrement_eq]
    exact (abs_sub _ _).trans ((add_le_add (outer z (ball_subset_closedBall hz) q hq)
      (outer _ (ball_subset_closedBall (at0 z.2 hy)) q hq)).trans (le_max_left ..))
  have mF : MemLp F 2 (volume.restrict (ball 0 L)) :=
    (memLp_two_iff_lintegral
      (E.twoHoleChartColumn_stronglyMeasurable hn c R).aestronglyMeasurable.restrict).mpr
        (mass.trans_lt hp.lt_top)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Phys × Phys) L)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have fi := mF.integrable one_le_two
  have gi : IntegrableOn G (ball 0 L) := E.integrableOn_twoHoleBMultiplier_column hn g c R s
    cont (fun z hz => E.norm_twoHoleBMultiplier_le hn g c R s z.1 z.2 (le_max_right ..) (bg z hz)) fi
  obtain ⟨t,tm,_,test⟩ := E.exists_measurable_receiverTests g X Y ξ hi B
  have tk (y : Phys) (hy : y ∈ ball (0:Phys) L) :
      t y =ᵐ[columnMeasure' S N] fun p => ((twoHoleOneTagIncrement M l hl g Y y p.2.2.2 +
        twoHoleSelectedPairIncrement g X Y 0 y : ℝ) : ℂ) * ξ p := by
    apply test y hy
    filter_upwards [cap _ (at0 y hy)] with p hp nz
    rw [E.twoHoleOneTagIncrement_eq_increment hN g X Y y,sub_add_cancel]
    exact hp nz
  let V := fun p : Phys × Phys => inner ℂ (t p.2) (F p) + inner ℂ ξ (G p)
  have vm : AEStronglyMeasurable V (volume.restrict (ball 0 L)) :=
    (((tm.comp_measurable measurable_snd).aestronglyMeasurable).inner fi.aestronglyMeasurable).add
      (aestronglyMeasurable_const.inner gi.aestronglyMeasurable)
  have eq : f =ᵐ[volume.restrict (ball 0 L)] degreeLift d a V := by
    filter_upwards [projection_test a fi gi t ξ,ae_restrict_mem measurableSet_ball] with z hz mem
    have hy := mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem))
    exact (congrArg (fun w => w + inner ℂ ξ (degreeLift d a G z))
      (E.frozen_read g X Y z.2 ξ (t z.2) (degreeLift d a F z) (tk z.2 hy))).trans hz
  obtain ⟨hm,proj⟩ := projection_mass a vm
  refine ⟨hm.congr eq.symm,?_⟩
  rw [lintegral_congr_ae (eq.mono fun z hz => congrArg (fun w : ℂ => ‖w‖ₑ^2) hz)]
  refine proj.trans (mul_le_mul_right ?_ _)
  refine le_trans ?_ (mul_le_mul_right mass _)
  have finite : ENNReal.ofReal (B*U)^2 ≠ ∞ := by
    rw [sq]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  rw [← lintegral_const_mul' _ _ finite]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hy := mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz))
  have h : ‖V z‖ ≤ B*U*‖F z‖ :=
    (E.physical_test_bound hn g c R s z ξ (t z.2) (F z) (bg z hz) supp (tk z.2 hy)
      (cap z hz)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ hB) (norm_nonneg _))
  rw [← mul_pow,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (mul_nonneg hB ((norm_nonneg _).trans hξ))]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal h) 2

end GroundCell

open GateKinetic RadialCountGate SharedWard
open scoped ContDiff
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

-- PhysicalConormalWindowChart:11–48, only the two window changes of variables.
section
local notation "μ" => (volume : Measure Phys)

private theorem physical_displacement_window {S : Lattice} {a : ℝ} (ha : 0≤a) (fit : ChartFits S a) (X : Phys) :
    MeasurePreserving (fun x => greenProjection S (x+X)) ((μ).restrict (closedBall 0 a))
      ((cellMeasure S).restrict (radialCoreBall S X a)) := by
  let D := hardyChartRegion S (Transport.centredChart S X)
  let U := radialCoreBall S X a
  have eq : cellPoint S ⁻¹' U ∩ D=closedBall X a := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      have := (mem_radialCoreBall_iff_chartPoint fit le_rfl X (cellPoint S x)).mp h
      rw [chartPoint_cellPoint_of_mem S X hx] at this
      exact mem_closedBall_iff_norm.mpr this
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,closedBall_subset_chartRegion fit X ((closedBall_subset_closedBall (by linarith : a≤2*a)) hx)⟩
  have mU : MeasurableSet U := measurableSet_radialCoreBall ..
  have proj : MeasurePreserving (cellPoint S) ((μ).restrict D) (cellMeasure S) := project_chart_preserving S _
  have p := proj.restrict_preimage mU
  rw [Measure.restrict_restrict (mU.preimage proj.measurable),eq] at p
  have shift := (measurePreserving_add_right μ X).restrict_preimage (measurableSet_closedBall (x:=X) (ε:=a))
  have pre : (fun x : Phys => x+X) ⁻¹' closedBall X a=closedBall 0 a := by
    ext x
    simp [mem_closedBall,dist_eq_norm]
  rw [pre] at shift
  exact p.comp shift

/-- Each Cartesian physical displacement chart carries ordinary Lebesgue
volume; the ordered two-window change of variables has Jacobian one. -/
private theorem physical_twoTag_window {S : Lattice} {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (fa : ChartFits S a) (fb : ChartFits S b) (X Y : Phys)
    {F : Cell × Cell → ℝ≥0∞} (mF : AEMeasurable F ((cellMeasure S).prod (cellMeasure S))) :
    ∫⁻ z : Phys × Phys in closedBall 0 a ×ˢ closedBall 0 b,
      F (greenProjection S (z.1+X),greenProjection S (z.2+Y)) ∂volume =
    ∫⁻ xy in (radialCoreBall S X a) ×ˢ (radialCoreBall S Y b), F xy ∂(cellMeasure S).prod (cellMeasure S) := by
  have h := (physical_displacement_window ha fa X).prod (physical_displacement_window hb fb Y)
  rw [Measure.prod_restrict,Measure.prod_restrict] at h
  exact h.lintegral_comp' mF.restrict
end

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q*T.seq.size j^3-2)

/-- The two-column chart field has uniformly bounded mass on every fixed ball. -/
theorem displacement_mass {L : ℝ} (hL : 0 < L) :
    ∃ P : ℝ≥0∞, P ≠ ⊤ ∧ ∀ᶠ j in atTop,
      (∫⁻ z in ball (0 : Phys × Phys) L,
        ‖(T.seq.ensemble j).twoHoleChartColumn (T.two j) c R z‖ₑ^2) ≤ P := by
  obtain ⟨C,_,mass⟩ := uniform_ground_twoColumn_primary_jets M hL hL
    (dist_nonneg (x := R) (y := c))
  obtain ⟨J,fit⟩ := chartFits_supercell Λ L
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [T.seq.size_tendsto.eventually mass,T.seq.size_tendsto.eventually_ge_atTop J]
    with j hj large
  let E := T.seq.ensemble j
  have good := fit (T.seq.size j) (T.seq.size_pos j) large
  have win := physical_twoTag_window hL.le hL.le good good c R
    ((E.twoColumn_memLp (T.two j)).aestronglyMeasurable.eNorm.pow_const 2)
  have h := le_trans win.le (hj (T.seq.size_pos j) E (T.two j) c R le_rfl).1
  refine le_trans ?_ h
  have inside : ball (0 : Phys × Phys) L ⊆ closedBall 0 L ×ˢ closedBall 0 L := by
    intro z hz
    have e := (mem_ball_zero_iff.mp hz).le
    exact ⟨mem_closedBall_zero_iff.mpr ((norm_fst_le z).trans e),
      mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans e)⟩
  refine (lintegral_mono_set inside).trans ?_
  refine le_of_eq (lintegral_congr fun z => ?_)
  rw [greenProjection_add,greenProjection_add,add_comm _ (greenProjection _ c),
    add_comm _ (greenProjection _ R)]
  rfl

end CFinalGDRetained
end ThermalCrystals.Ground
