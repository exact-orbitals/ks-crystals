import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.GibbsShortRangeCutoffGradient
import ThermalCrystals.ShortPoleHardy

/-! Localization in physical space before folding the nuclear cutoffs onto the torus. -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ContDiff ENNReal
namespace ThermalCrystals.PhysicalBoundary

private theorem exists_radial_plateau {r : ℝ} (hr : 0 < r) :
    ∃ (B : NeutralSmear) (J : ℝ), 0 < J ∧ ∀ x : Phys, ‖x‖ ≤ r → J * B.profile x = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r^2+1, r^2+2, by positivity, by linarith⟩
  let f := fun x : Phys => b (‖x‖^2)
  have hf : ContDiff ℝ ∞ f := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hn (x : Phys) : 0 ≤ f x := b.nonneg
  have hone (x : Phys) (hx : ‖x‖ ≤ r) : f x = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖x‖^2 ≤ r^2+1
    nlinarith [sq_nonneg (r-‖x‖), mul_self_le_mul_self (norm_nonneg _) hx]
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Phys) (r^2+3)) (by
      intro x hx
      have hx' : ‖x‖^2 ∈ Function.support b := hx
      rw [b.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hx'
      change ‖x‖^2 < r^2+2 at hx'
      rw [mem_closedBall, dist_zero_right]
      nlinarith [sq_nonneg (‖x‖-1)])
  let J := ∫ x, f x
  have hj : 0 < J := by
    apply (integral_pos_iff_support_of_nonneg hn (hf.continuous.integrable_of_hasCompactSupport hc)).2
    apply (measure_ball_pos volume (0:Phys) hr).trans_le (measure_mono ?_)
    intro x hx
    exact Function.mem_support.mpr (by rw [hone x (by simpa using (mem_ball.mp hx).le)]; norm_num)
  let B : NeutralSmear := {
    profile := fun x => f x / J, smooth := hf.div_const _, nonneg := fun x => div_nonneg (hn x) hj.le,
    compact := hc.comp_left (g := fun t => t / J) (zero_div _)
    radial := fun x y h => by simp [f,h]
    mass := by rw [integral_div, show (∫ x, f x) = J from rfl, div_self hj.ne'] }
  exact ⟨B,J,hj,fun x hx => by change J*(f x/J)=1; rw [hone x hx]; field_simp⟩


/-- A single primitive-cell bound covers all replicated charges, including
sites on the seam of any choice of fundamental region. -/
theorem nuclear_cutoff_budget {Λ : Lattice} (M : NeutralMotif Λ) (B : NeutralSmear) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) θ,
      shortNuclearPotential M hl (periodizedSmear (Λ.supercell l hl) B.profile) θ ≤ C := by
  classical
  let _ := M.fintypeSite
  let F : C(Cell, ℝ) := ⟨_, continuous_of_isSmoothCell (smearedCharge_smooth Λ B (motifCharges M))⟩
  refine ⟨‖F‖, norm_nonneg _, fun l hl θ => ?_⟩
  have he := congrFun (clamped_charge_fold M B l hl) θ
  have hn := F.norm_coe_le_norm (l • θ)
  exact (show shortNuclearPotential M hl (periodizedSmear (Λ.supercell l hl) B.profile) θ =
      F (l • θ) by
    simpa only [shortNuclearPotential, smearedCharge, clampedCharges, List.map_map,
      Function.comp_def, Finset.sum_map_toList, Fintype.sum_prod_type, F, ContinuousMap.coe_mk] using he).le.trans
      ((le_abs_self _).trans hn)

private theorem compact_weight {B : NeutralSmear} {f : Phys → ℝ} (hf : Continuous f) :
    Integrable (fun x => B.profile x * f x) :=
  (B.smooth.continuous.mul hf).integrable_of_hasCompactSupport B.compact.mul_right

private theorem gradient_weight_arithmetic {a b c z J B G : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c)
    (ha : a ≤ J*B) (hb : b ≤ G^2*(J*B)) :
    2*(a*z)+2*(c*b) ≤ (2*J)*(B*z)+(2*G^2*J)*(B*c) := by
  linarith only [mul_le_mul_of_nonneg_right ha hz, mul_le_mul_of_nonneg_left hb hc]

open ShortPoleHardy in
theorem real_short_localization (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    (hN : NewtonEnclosedMassLaw) :
    ∃ B : NeutralSmear, ∀ ε > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ u : Phys → ℝ, ContDiff ℝ ∞ u →
      Integrable (fun x => shortKernel η.profile x * u x ^ 2) ∧
      (∫ x, shortKernel η.profile x * u x ^ 2) ≤
        ε * (∫ x, B.profile x * ‖gradient u x‖ ^ 2) + D * ∫ x, B.profile x * u x ^ 2 := by
  let ha := hη.radius_pos
  let w := shortKernel η.profile
  have hw : Profile a w := by
    refine ⟨(shortKernel_integrable hN hη).1, ?_⟩
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Phys)) (0 : Phys))] with x hx
    obtain ⟨h₁,h₂⟩ := shortKernel_bounds hN hη hx
    exact ⟨h₁, by simpa only [one_div, greenBareCoulomb] using h₂, shortKernel_zero_outside hN hη⟩
  obtain ⟨B,J,hJ,hB⟩ := exists_radial_plateau (r := 3*a) (by positivity)
  obtain ⟨G,hG0,hG⟩ := exists_gradient_bound ha
  have hcut (x : Phys) : cut ha x ^ 2 ≤ J*B.profile x ∧
      ‖gradient (cut ha) x‖ ^ 2 ≤ G^2 * (J * B.profile x) := by
    by_cases hx : ‖x‖ ≤ 3*a
    · rw [hB x hx, mul_one]
      exact ⟨by simpa using pow_le_pow_left₀ (cut_nonneg ha x) (cut_le_one ha x) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hG x) 2⟩
    · rw [cut_eq_zero ha (le_of_lt (lt_of_not_ge hx)), gradient_cut_eq_zero ha (lt_of_not_ge hx)]
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact ⟨mul_nonneg hJ.le (B.nonneg x), mul_nonneg (sq_nonneg _) (mul_nonneg hJ.le (B.nonneg x))⟩
  refine ⟨B, fun ε hε => ?_⟩
  let t := ε/(2*J)
  have ht : 0 < t := div_pos hε (by positivity)
  obtain ⟨C,hC⟩ := local_poles_absorb_test ha 1 1 ht
  let S : Sites a 1 1 := {
    N := 1
    R := fun _ => 0
    Z := fun _ => 1
    Z_nonneg := fun _ => zero_le_one
    Z_le := fun _ => le_rfl
    overlap := fun _ => (Finset.card_filter_le ..).trans (by simp) }
  let c := max C 0
  have hc : 0 ≤ c := le_max_right _ _
  refine ⟨t*(2*G^2*J)+c*J, by positivity, fun u hu => ?_⟩
  let v := fun x => cut ha x * u x
  have hv : ContDiff ℝ ∞ v := (cut_contDiff ha).mul hu
  have hvc : HasCompactSupport v := (cut_hcs ha).mul_right
  obtain ⟨hi,he⟩ := hC S w hw v hv hvc
  simp only [shortEnergy, shortPotential, S, Fin.sum_univ_one, sub_zero, one_mul] at hi he
  have heq : (fun x => w x * v x ^ 2) = fun x => w x * u x ^ 2 := by
    funext x
    by_cases h : ‖x‖ ≤ 2*a
    · simp [v,cut_eq_one ha h]
    · simp [w,shortKernel_zero_outside hN hη (le_of_lt (lt_of_not_ge h))]
  rw [heq] at hi he
  refine ⟨hi, ?_⟩
  let A := fun x => B.profile x * ‖gradient u x‖ ^ 2
  let U := fun x => B.profile x * u x ^ 2
  have hA : Integrable A := compact_weight ((continuous_gradient hu).norm.pow 2)
  have hU : Integrable U := compact_weight (hu.continuous.pow 2)
  have hV : Integrable (fun x => v x ^ 2) volume := (show Continuous (fun x => v x ^ 2) from hv.continuous.pow 2).integrable_of_hasCompactSupport (hvc.comp_left (g := fun z : ℝ => z^2) (by norm_num))
  have hgrad : Integrable (fun x => ‖gradient v x‖ ^ 2) volume := (show Continuous (fun x => ‖gradient v x‖ ^ 2) from (continuous_gradient hv).norm.pow 2).integrable_of_hasCompactSupport
    ((hcs_gradient hvc).norm.comp_left (g := fun z : ℝ => z^2) (by norm_num))
  have deriv_point (x : Phys) : ‖gradient v x‖^2 ≤ (2*J)*A x + (2*G^2*J)*U x :=
    (norm_gradient_mul_sq_le (cut_contDiff ha) hu x).trans
      (gradient_weight_arithmetic (sq_nonneg ‖gradient u x‖) (sq_nonneg (u x)) (hcut x).1 (hcut x).2)
  have hMajor : Integrable (fun x => (2*J)*A x + (2*G^2*J)*U x) volume :=
    (hA.const_mul (2*J)).add (hU.const_mul (2*G^2*J))
  have Eland : (∫ x, ‖gradient v x‖ ^ 2) ≤ (2*J)*(∫ x, A x)+(2*G^2*J)*(∫ x, U x) := by
    calc
      _ ≤ ∫ x, (2*J)*A x + (2*G^2*J)*U x := integral_mono hgrad hMajor deriv_point
      _ = _ := by rw [integral_add (hA.const_mul (2*J)) (hU.const_mul (2*G^2*J)), integral_const_mul, integral_const_mul]
  have Mland : (∫ x, v x ^ 2) ≤ J * ∫ x, U x := by
    rw [← integral_const_mul]
    apply integral_mono hV (hU.const_mul J)
    intro x
    simpa only [v, U, mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_right (hcut x).1 (sq_nonneg (u x))
  have h1 := mul_le_mul_of_nonneg_left Eland ht.le
  have h2 := mul_le_mul_of_nonneg_left Mland hc
  have h3 := mul_le_mul_of_nonneg_right (le_max_left C 0) (integral_nonneg (μ := (volume : Measure Phys)) fun x => sq_nonneg (v x))
  have htJ : t*(2*J) = ε := div_mul_cancel₀ ε (by positivity)
  change (∫ x, w x * u x ^ 2) ≤ ε * (∫ x, A x) + _ * ∫ x, U x
  rw [← htJ]
  dsimp only [c] at h2 ⊢
  linarith only [he,h1,h2,h3]


private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private abbrev reducePosition (S : Lattice) (x : Phys) := toCell (toCoord S x)

private theorem defect_compact (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    (hN : NewtonEnclosedMassLaw) : HasCompactSupport (shortKernel η.profile) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) (2*a))
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hx (shortKernel_zero_outside hN hη h.le)

private theorem positiveShort_integrable (S : Lattice) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) (hN : NewtonEnclosedMassLaw) :
    Integrable (positiveShort S η) (cellMeasure S) := by
  let w := shortKernel η.profile
  have hi := shortKernel_integrable hN hη
  have null := measure_singleton (μ := (volume : Measure Phys)) (0 : Phys)
  have hn : 0 ≤ᵐ[volume] w := by
    filter_upwards [compl_mem_ae_iff.mpr null] with x hx
    exact (shortKernel_bounds hN hη hx).1
  obtain ⟨r,hr,hpos⟩ := shortKernel_positive_near_origin hη
  have hmass : 0 < ∫ x, w x := by
    apply (integral_pos_iff_support_of_nonneg_ae hn hi).2
    have hball := measure_ball_pos volume (0:Phys) hr
    rw [← measure_sdiff_null null] at hball
    exact hball.trans_le (measure_mono (fun x hx =>
      (hpos x (norm_pos_iff.mpr hx.2) (by simpa using mem_ball.mp hx.1)).ne'))
  have pairing := greenPeriodize_pairing S (g := fun _ => (1 : ℝ)) (defect_compact η hη hN)
    (by simpa [Lattice.lift, smul_eq_mul] using hi)
  simp only [smul_eq_mul, mul_one, Lattice.lift] at pairing
  have he : positiveShort S η =ᵐ[cellMeasure S] greenPeriodize S w :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr S.det_ne_zero))).mpr (positiveShort_eq_ae S η hη hN)
  apply Integrable.of_integral_ne_zero
  exact (integral_congr_ae he).trans pairing |>.symm ▸ hmass.ne'

private theorem translate_kernel_test (S : Lattice) (W F : Cell → ℝ) (q : Cell) :
    (∫ θ, W (θ-q)*F θ ∂cellMeasure S) = ∫ θ, W θ * F (θ+q) ∂cellMeasure S := by
  let g := fun θ => W (θ-q)*F θ
  have h : (∫ θ, g (θ+q) ∂cellMeasure S) = ∫ θ, g θ ∂cellMeasure S := by
    simp only [cellMeasure, integral_smul_measure, integral_add_right_eq_self]
  simpa only [g, add_sub_cancel_right] using h.symm

private theorem fold_probe (S : Lattice) (B : NeutralSmear) (F : C(Cell, ℝ)) (q : Cell) :
    (∫ x, B.profile x * F (reducePosition S x+q)) =
      ∫ θ, periodizedSmear S B.profile (θ-q) * F θ ∂cellMeasure S := by
  rw [translate_kernel_test]
  have hc : Continuous (fun θ : Cell => F (θ+q)) := F.continuous.comp (continuous_id.add continuous_const)
  exact periodized_probe_pair S B (F := fun θ => F (θ+q)) (hc.integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem fold_short (S : Lattice) (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    (hN : NewtonEnclosedMassLaw) (F : C(Cell, ℝ)) (q : Cell)
    (hi : Integrable fun x => shortKernel η.profile x * F (reducePosition S x+q)) :
    (∫ θ, positiveShort S η (θ-q) * F θ ∂cellMeasure S) =
      ∫ x, shortKernel η.profile x * F (reducePosition S x+q) := by
  rw [translate_kernel_test]
  have he : positiveShort S η =ᵐ[cellMeasure S] greenPeriodize S (shortKernel η.profile) :=
    (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr S.det_ne_zero))).mpr (positiveShort_eq_ae S η hη hN)
  exact (integral_congr_ae (he.mono fun θ h => congrArg (· * F (θ+q)) h)).trans
    (greenPeriodize_pairing S (g := fun θ => F (θ+q)) (defect_compact η hη hN) hi)

private theorem complex_norm_square (z : ℂ) : ‖z‖ ^ 2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The Euclidean derivative cost is measured only by the smooth compact
profile which folds with the exact replicated nuclear charges. -/
theorem complex_short_localization (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    (hN : NewtonEnclosedMassLaw) :
    ∃ B : NeutralSmear, ∀ ε > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ f : Phys → ℂ, ContDiff ℝ ∞ f →
      Integrable (fun x => shortKernel η.profile x * ‖f x‖ ^ 2) ∧
      (∫ x, shortKernel η.profile x * ‖f x‖ ^ 2) ≤
        ε * (∫ x, B.profile x * (‖gradient (Complex.re ∘ f) x‖ ^ 2 + ‖gradient (Complex.im ∘ f) x‖ ^ 2)) +
        D * ∫ x, B.profile x * ‖f x‖ ^ 2 := by
  obtain ⟨B,hB⟩ := real_short_localization η hη hN
  refine ⟨B, fun ε hε => ?_⟩
  obtain ⟨D,hD,h⟩ := hB ε hε
  refine ⟨D,hD, fun f hf => ?_⟩
  have hr : ContDiff ℝ ∞ (Complex.re ∘ f) := Complex.reCLM.contDiff.comp hf
  have hm : ContDiff ℝ ∞ (Complex.im ∘ f) := Complex.imCLM.contDiff.comp hf
  obtain ⟨hri, hrg⟩ := h (Complex.re ∘ f) hr
  obtain ⟨hmi, hmg⟩ := h (Complex.im ∘ f) hm
  simp only [Function.comp_apply] at hri hmi hrg hmg
  simp_rw [complex_norm_square, mul_add]
  refine ⟨hri.add hmi, ?_⟩
  rw [integral_add hri hmi,
    integral_add (compact_weight (B := B) (f := fun x => ‖gradient (Complex.re ∘ f) x‖^2) ((ShortPoleHardy.continuous_gradient hr).norm.pow 2))
      (compact_weight (B := B) (f := fun x => ‖gradient (Complex.im ∘ f) x‖^2) ((ShortPoleHardy.continuous_gradient hm).norm.pow 2)),
    integral_add (compact_weight (B := B) (f := fun x => (f x).re^2) (hr.continuous.pow 2)) (compact_weight (B := B) (f := fun x => (f x).im^2) (hm.continuous.pow 2))]
  linarith only [hrg,hmg]


private theorem finite_nuclear_tests {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (W : Cell → ℝ) (hW : Integrable W (cellMeasure (Λ.supercell l hl))) (F : C(Cell, ℝ)) :
    let S := Λ.supercell l hl
    letI := M.fintypeSite
    Integrable (fun θ => shortNuclearPotential M hl W θ * F θ) (cellMeasure S) ∧
    (∫ θ, shortNuclearPotential M hl W θ * F θ ∂cellMeasure S) =
      ∑ j : (Fin 3 → Fin l), ∑ b : M.Site, M.charge b *
        ∫ θ, W (θ - reducePosition S (M.nuclearPosition l j b)) * F θ ∂cellMeasure S := by
  classical
  let _ := M.fintypeSite
  intro S
  let μ := cellMeasure S
  let _ : μ.IsAddRightInvariant := by dsimp [μ,cellMeasure]; infer_instance
  let t (j : (Fin 3 → Fin l)) (b : M.Site) (θ : Cell) :=
    W (θ-reducePosition S (M.nuclearPosition l j b)) * F θ
  have hi (j b) : Integrable (t j b) μ :=
    ((measurePreserving_sub_right μ _).integrable_comp_of_integrable hW).mul_bdd
      F.continuous.aestronglyMeasurable (ae_of_all _ F.norm_coe_le_norm)
  have he : (fun θ => shortNuclearPotential M hl W θ * F θ) =
      (fun θ => ∑ j, ∑ b, M.charge b * t j b θ) := by
    funext θ
    simp only [shortNuclearPotential, Finset.sum_mul, t, reducePosition, S, mul_assoc]
  rw [he]
  have ib (j : (Fin 3 → Fin l)) := integrable_finsetSum Finset.univ (fun b _ => (hi j b).const_mul (M.charge b))
  refine ⟨integrable_finsetSum _ fun j _ => ib j, ?_⟩
  rw [integral_finsetSum _ fun j _ => ib j]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ fun b _ => (hi j b).const_mul (M.charge b)]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

/-- Every translated physical lift may meet a seam. The cost of all
replicated nuclear sites is one quarter of the integrated gradient density. -/
theorem supercell_short_hardy {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) (hN : NewtonEnclosedMassLaw) :
    ∃ D ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) (u : C(Cell, ℂ)) (E : C(Cell, ℝ)),
      let S := Λ.supercell l hl
      let W := shortNuclearPotential M hl (positiveShort S η)
      (∀ q : Cell, let f := fun x => u (reducePosition S x+q)
        ContDiff ℝ ∞ f ∧ ∀ x, ‖gradient (Complex.re ∘ f) x‖^2 + ‖gradient (Complex.im ∘ f) x‖^2 =
          E (reducePosition S x+q)) →
      Integrable (fun θ => W θ * ‖u θ‖^2) (cellMeasure S) ∧
      (∫ θ, W θ * ‖u θ‖^2 ∂cellMeasure S) ≤
        (∫ θ, E θ ∂cellMeasure S)/4 + D * ∫ θ, ‖u θ‖^2 ∂cellMeasure S := by
  classical
  let _ := M.fintypeSite
  obtain ⟨B,hB⟩ := complex_short_localization η hη hN
  obtain ⟨C,hC,hbudget⟩ := nuclear_cutoff_budget M B
  let ε := 1/(4*(C+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨d,hd,hlocal⟩ := hB ε hε
  refine ⟨d*C, mul_nonneg hd hC, ?_⟩
  intro l hl u E S W hgrad
  let F : C(Cell,ℝ) := ⟨fun θ => ‖u θ‖^2, u.continuous.norm.pow 2⟩
  let P := periodizedSmear S B.profile
  let H := shortNuclearPotential M hl P
  let μ := cellMeasure S
  have hiP : Integrable P μ := (continuous_of_isSmoothCell (periodizedSmear_smooth S B.smooth B.compact)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have wdata := finite_nuclear_tests M hl _ (positiveShort_integrable S η hη hN) F
  have edata := finite_nuclear_tests M hl P hiP E
  have fdata := finite_nuclear_tests M hl P hiP F
  refine ⟨wdata.1, ?_⟩
  have site (q : Cell) : (∫ θ, positiveShort S η (θ-q)*F θ ∂μ) ≤
      ε*(∫ θ, P (θ-q)*E θ ∂μ) + d*(∫ θ, P (θ-q)*F θ ∂μ) := by
    let f := fun x => u (reducePosition S x+q)
    obtain ⟨hi,he⟩ := hlocal f (hgrad q).1
    rw [fold_short S η hη hN F q hi, ← fold_probe S B E q, ← fold_probe S B F q]
    simpa only [f, F, ContinuousMap.coe_mk, (hgrad q).2] using he
  have he : (∫ θ, W θ * F θ ∂μ) ≤ ε*(∫ θ, H θ*E θ ∂μ)+d*(∫ θ, H θ*F θ ∂μ) := by
    rw [wdata.2,edata.2,fdata.2]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro b _
    linarith only [mul_le_mul_of_nonneg_left (site (reducePosition S (M.nuclearPosition l j b))) (M.charge_pos b).le]
  have bounded (T : C(Cell,ℝ)) (hT : ∀ θ, 0 ≤ T θ)
      (hI : Integrable (fun θ => H θ*T θ) μ) : (∫ θ, H θ*T θ ∂μ) ≤ C*∫ θ, T θ ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hI ((T.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    exact fun θ => mul_le_mul_of_nonneg_right (hbudget l hl θ) (hT θ)
  have hE (θ : Cell) : 0 ≤ E θ := by
    have hz : reducePosition S 0 = 0 := by change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl
    have h := (hgrad θ).2 (0 : Phys)
    rw [hz,zero_add] at h
    exact h ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have bound := he.trans (add_le_add (mul_le_mul_of_nonneg_left (bounded E hE edata.1) hε.le)
    (mul_le_mul_of_nonneg_left (bounded F (fun _ => sq_nonneg _) fdata.1) hd))
  have frac : ε*C ≤ 1/4 := by
    dsimp [ε]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have cost := mul_le_mul_of_nonneg_right frac (integral_nonneg (μ := μ) hE)
  change (∫ θ, W θ * F θ ∂μ) ≤ (∫ θ, E θ ∂μ)/4 + d*C * ∫ θ, F θ ∂μ
  linarith only [bound,cost]


private theorem one_displacement (S : Lattice) {n : ℕ} (i : Fin (n+1)) (y : SectorConfig n)
    (θ : Cell) (s : Fin 2) (x : Phys) :
    sectorDisplace S (Pi.single i x) (frozenTag i y (θ,s)) =
      frozenTag i y (reducePosition S x + θ,s) := by
  classical
  have hz : reducePosition S 0 = 0 := by change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl
  funext k
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨k,rfl⟩
  · simp [frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply, sectorDisplace, reducePosition]
  · simp [frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply, sectorDisplace,
      show toCell (toCoord S (0:Phys)) = 0 from hz]

private theorem frozen_gradient_lift (S : Lattice) {n : ℕ} (i : Fin (n+1)) (y : SectorConfig n)
    (s : Fin 2) (p : C(SectorConfig (n+1),ℂ)) (g : Fin (n+1) → Fin 3 → C(SectorConfig (n+1),ℂ))
    (hg : HasSectorPhysicalGradient S p g) (hs : ∀ q, ContDiff ℝ ∞ (fun h => p (sectorDisplace S h q)))
    (q : Cell) :
    let f := fun x => p (frozenTag i y (reducePosition S x+q,s))
    ContDiff ℝ ∞ f ∧ ∀ x, ‖gradient (Complex.re ∘ f) x‖^2 + ‖gradient (Complex.im ∘ f) x‖^2 =
      ∑ j, ‖g i j (frozenTag i y (reducePosition S x+q,s))‖^2 := by
  intro f
  have hf : ContDiff ℝ ∞ f := by
    have h := (hs (frozenTag i y (q,s))).comp (ContinuousLinearMap.single ℝ (fun _ : Fin (n+1) => Phys) i).contDiff
    change ContDiff ℝ ∞ (fun x => p (sectorDisplace S (Pi.single i x) (frozenTag i y (q,s)))) at h
    simpa only [one_displacement] using h
  refine ⟨hf, fun x => ?_⟩
  let X := frozenTag i y (reducePosition S x+q,s)
  have ha (j : Fin 3) : HasDerivAt (fun t : ℝ => f (x+t • EuclideanSpace.single j 1)) (g i j X) 0 := by
    have zero : sectorDisplace S (sectorAxis i j 0) X = X := by
      rw [show sectorAxis i j 0 = Pi.single i (0:Phys) by simp [sectorAxis]]
      change sectorDisplace S (Pi.single i 0) (frozenTag i y _) = _
      rw [one_displacement, show reducePosition S 0 = 0 by change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl, zero_add]
    have ident (t : ℝ) : f (x+t • EuclideanSpace.single j 1) = p (sectorDisplace S (sectorAxis i j t) X) := by
      dsimp only [X, sectorAxis]
      rw [one_displacement]
      have add (z : Phys) : reducePosition S (x+z) = reducePosition S x+reducePosition S z := by
        have h : toCoord S (x+z) = toCoord S x+toCoord S z := Matrix.mulVec_add _ _ _
        unfold reducePosition
        rw [h]
        rfl
      simp only [f, add]
      rw [add_left_comm, add_assoc]
    simp_rw [ident]
    simpa only [zero] using hg i j X 0
  have axis (L : ℂ →L[ℝ] ℝ) (j : Fin 3) : gradient (L ∘ f) x j = L (g i j X) := by
    let v := EuclideanSpace.single j (1:ℝ)
    have line : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have deriv := ((L.contDiff.comp hf).differentiable (by simp) x).hasFDerivAt
    have atzero : HasFDerivAt (L ∘ f) (fderiv ℝ (L ∘ f) x) (x+(0:ℝ) • v) := by simpa using deriv
    have h := (atzero.comp_hasDerivAt 0 line).unique (L.hasFDerivAt.comp_hasDerivAt 0 (ha j))
    rw [← inner_gradient_left (f := L ∘ f) (x := x) (y := v), EuclideanSpace.inner_single_right] at h
    simpa [v] using h
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (gradient (Complex.reCLM ∘ f) x j)^2 + (gradient (Complex.imCLM ∘ f) x j)^2 = ‖g i j X‖^2
  rw [axis,axis,complex_norm_square]
  rfl

private theorem frozen_continuous {n : ℕ} (i : Fin (n+1)) (y : SectorConfig n) :
    Continuous (frozenTag i y) := by
  change Continuous fun t : Cell × Fin 2 => i.insertNth (α := fun _ => Cell × Fin 2) t y
  exact Continuous.finInsertNth (A := fun _ => Cell × Fin 2) i continuous_id continuous_const

private theorem integrate_spins (S : Lattice) (A R : Cell × Fin 2 → ℝ)
    (hA : Measurable A) (hR : Continuous R)
    (h : ∀ s, Integrable (fun θ => A (θ,s)) (cellMeasure S) ∧
      (∫ θ, A (θ,s) ∂cellMeasure S) ≤ ∫ θ, R (θ,s) ∂cellMeasure S) :
    Integrable A (spaceSpinMeasure S) ∧ (∫ t, A t ∂spaceSpinMeasure S) ≤ ∫ t, R t ∂spaceSpinMeasure S := by
  have hi : Integrable A (spaceSpinMeasure S) :=
    (integrable_prod_iff' hA.aestronglyMeasurable).mpr ⟨ae_of_all _ fun s => (h s).1, Integrable.of_finite⟩
  have hr : Integrable R (spaceSpinMeasure S) := hR.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm A hi, integral_prod_symm R hr]
  exact integral_mono Integrable.of_finite Integrable.of_finite fun s => (h s).2

/-- The actual finite Fourier cutoff and its three physical gradients at
one frozen tag, with one mass cost for all cell sizes and spectators. -/
theorem short_nuclear_tag_cutoffs {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {a : ℝ} (hη : GreenSmear a η.profile) (hN : NewtonEnclosedMassLaw) :
    ∃ D ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) (N k : ℕ) (u : SpaceSpinL2 (Λ.supercell l hl) N) (i : Fin N),
      let S := Λ.supercell l hl
      let v := sectorTruncate S k u
      let W := shortNuclearPotential M hl (positiveShort S η)
      let U := fun x : SectorConfig N => W (x i).1 * ‖v x‖^2
      Integrable U (fermionConfigMeasure S N) ∧ (∫ x, U x ∂fermionConfigMeasure S N) ≤
        (∑ j, ‖sectorGradient S v i j‖^2)/4 + D*‖v‖^2 := by
  classical
  obtain ⟨D,hD,H⟩ := supercell_short_hardy M η hη hN
  refine ⟨D,hD,?_⟩
  intro l hl N k u i S v W U
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨hm,hn⟩ := shortNuclearPotential_data M hl η hη
    apply tag_gradient_bound_of_frozen S i v W hn hm D
    obtain ⟨p,g,hg,hs,hae⟩ := cutoff_frozen_gradient S k u i
    filter_upwards [hae] with y hy
    let Q := frozenTag i y
    have hQ := frozen_continuous i y
    let F := fun t => ‖p (Q t)‖^2
    let E := fun t => ∑ j, ‖g i j (Q t)‖^2
    have hF : Continuous F := (p.continuous.comp hQ).norm.pow 2
    have hE : Continuous E := continuous_finsetSum _ fun j _ => ((g i j).continuous.comp hQ).norm.pow 2
    let A := fun t : Cell × Fin 2 => W t.1 * F t
    let R := fun t : Cell × Fin 2 => E t/4+D*F t
    have hspin := integrate_spins S A R ((hm.comp measurable_fst).mul hF.measurable)
      ((hE.div_const 4).add (hF.const_mul D)) (fun s => by
        let T := fun θ : Cell => (θ,s)
        have hT : Continuous T := continuous_id.prodMk continuous_const
        let u' : C(Cell,ℂ) := ⟨fun θ => p (Q (T θ)), p.continuous.comp (hQ.comp hT)⟩
        let E' : C(Cell,ℝ) := ⟨fun θ => E (T θ), hE.comp hT⟩
        obtain ⟨hi,he⟩ := H l hl u' E' (frozen_gradient_lift S i y s p g hg hs)
        refine ⟨hi, he.trans_eq ?_⟩
        have fi : Integrable (fun θ => F (T θ)) (cellMeasure S) := (hF.comp hT).integrable_of_hasCompactSupport (.of_compactSpace _)
        have ei : Integrable (fun θ => E (T θ)) (cellMeasure S) := (hE.comp hT).integrable_of_hasCompactSupport (.of_compactSpace _)
        symm
        exact (integral_add (ei.div_const 4) (fi.const_mul D)).trans
          (congrArg₂ (·+·) (integral_div _ _) (integral_const_mul D _)))
    have same (t) : (Q t i) = t := by simp [Q,frozenTag,MeasurableEquiv.piFinSuccAbove_symm_apply]
    have aeA : (fun t => W (Q t i).1 * ‖v (Q t)‖^2) =ᵐ[spaceSpinMeasure S] A :=
      hy.mono fun t ht => by simp only [A,F,same,show v (Q t) = p (Q t) from ht.1]
    have aeR : (fun t => (∑ j, ‖sectorGradient S v i j (Q t)‖^2)/4 + D*‖v (Q t)‖^2) =ᵐ[spaceSpinMeasure S] R :=
      hy.mono fun t ht => by simp only [R,E,F,show v (Q t) = p (Q t) from ht.1, show ∀ j, sectorGradient S v i j (Q t) = g i j (Q t) from ht.2]
    exact ⟨hspin.1.congr aeA.symm, (integral_congr_ae aeA).le.trans (hspin.2.trans_eq (integral_congr_ae aeR).symm)⟩

/-- The canonical level lower bound with the same scalar clamped shift on
both sides, the full Dirichlet field energy and half the kinetic energy. -/
theorem short_stability_of_green {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {G₁ : Cell → ℝ} (h₁ : IsPeriodicGreen Λ G₁)
    {δ a d : ℝ} (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8*δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (haδ : 2*a ≤ δ) (had : 4*a < d) (hN : NewtonEnclosedMassLaw)
    (hP : NewtonPotentialPoisson) (hLocal : GreenOffPoleLocalLaw) :
    ∃ A : ℝ, ∀ l (hl : 1 ≤ l) β (B : GibbsCell M β l hl) c j,
      c + (1/2:ℝ)*B.levelKineticEnergy j + B.levelDirichletEnergy η j - A*(l:ℝ)^3 ≤
        B.levels.energy j + c := by
  obtain ⟨D,_,htag⟩ := short_nuclear_tag_cutoffs M η hη hN
  obtain ⟨A,hA⟩ := short_stability_of_green_and_tag_hardy M η h₁ hη hδ hsep haδ had hN hP hLocal D
  exact ⟨A,fun l hl β B c j => hA l hl β B c j (fun k i => htag l hl _ k (B.ψ j) i)⟩

end ThermalCrystals.PhysicalBoundary
