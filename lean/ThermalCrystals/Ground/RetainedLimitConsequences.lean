module

public import ThermalCrystals.Ground.RetainedLimitEquation
public import ThermalCrystals.Ground.WeakEquationRestriction
public import ThermalCrystals.Ground.WeakPoissonOddPart

/-! # The limit equations are impossible

The lower modes vanish at `X = 0`, and the rates of `RetainedChart` bound the right sides of their
equations. So the axis criterion shows that the lower modes are `o(T³)` and that their odd parts are
`o(T⁴)`. With these bounds the odd part of the equation of the norming component has only the
coupling as a source of order less than four, and this equation has no solution
(`oddMode_not_weakPoisson`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Asymptotics
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport AxisBootstrap FactorizedCorner

section Small

variable {d : ℕ}

/-- `f = o(T^p)` up to null sets. -/
private def Small (p : ℝ) (f : Chart d → ℂ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) r),
    ‖f z‖ ≤ δ * radius z ^ p

private theorem Small.of_isLittleO {p : ℝ} {f : Chart d → ℂ}
    (h : f =o[𝓝 0] fun z => radius z ^ p) : Small p f := by
  intro δ hδ
  obtain ⟨r, hr, cap⟩ := Metric.eventually_nhds_iff_ball.mp (h.def hδ)
  refine ⟨r, hr, ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_⟩
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) p)] using cap z hz

private theorem ae_ball_mono {r s : ℝ} (h : s ≤ r) {p : Chart d → Prop}
    (hp : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) r), p z) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) s), p z :=
  ae_restrict_of_ae_restrict_of_subset (ball_subset_ball h) hp

private theorem Small.add {p : ℝ} {f g : Chart d → ℂ} (hf : Small p f) (hg : Small p g) :
    Small p fun z => f z + g z := by
  intro δ hδ
  obtain ⟨r, hr, a⟩ := hf (δ / 2) (half_pos hδ)
  obtain ⟨s, hs, b⟩ := hg (δ / 2) (half_pos hδ)
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [ae_ball_mono (min_le_left r s) a, ae_ball_mono (min_le_right r s) b] with z h k
  exact ((norm_add_le _ _).trans (add_le_add h k)).trans_eq (by ring)

private theorem Small.mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) {f : Chart d → ℂ}
    (hf : Small q f) : Small p f := by
  intro δ hδ
  obtain ⟨r, hr, a⟩ := hf δ hδ
  have t : ∀ᶠ z in 𝓝 (0 : Chart d), radius z < 1 :=
    (radius_continuous.tendsto' 0 0 radius_zero).eventually_lt_const one_pos
  obtain ⟨s, hs, b⟩ := Metric.eventually_nhds_iff_ball.mp t
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [ae_ball_mono (min_le_left r s) a, ae_restrict_mem measurableSet_ball] with z h k
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' (radius_nonneg z)
    (b z (ball_subset_ball (min_le_right r s) k)).le hp hpq) hδ.le)

private theorem Small.of_bound {p q B T : ℝ} (hT : 0 < T) (hpq : p < q) (hp : 0 ≤ p)
    {f : Chart d → ℂ}
    (hf : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), ‖f z‖ ≤ B * radius z ^ q) : Small p f := by
  intro δ hδ
  have t : Tendsto (fun z : Chart d => B * radius z ^ (q - p)) (𝓝 0) (𝓝 0) := by
    have c : Continuous fun z : Chart d => B * radius z ^ (q - p) :=
      ((Real.continuous_rpow_const (sub_nonneg.mpr hpq.le)).comp radius_continuous).const_mul B
    exact c.tendsto' _ _ (by rw [radius_zero, Real.zero_rpow (sub_pos.mpr hpq).ne', mul_zero])
  obtain ⟨s, hs, b⟩ := Metric.eventually_nhds_iff_ball.mp (t.eventually_lt_const hδ)
  refine ⟨min T s, lt_min hT hs, ?_⟩
  filter_upwards [ae_ball_mono (min_le_left T s) hf, ae_restrict_mem measurableSet_ball] with z h k
  refine h.trans ?_
  calc B * radius z ^ q = B * radius z ^ (q - p) * radius z ^ p := by
        rw [mul_assoc, ← Real.rpow_add_of_nonneg (radius_nonneg z) (sub_nonneg.mpr hpq.le) hp,
          sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (b z (ball_subset_ball (min_le_right T s) k)).le
        (Real.rpow_nonneg (radius_nonneg z) p)

private theorem couplingSource_isBigO {κ : ℝ} (hκ : 0 ≤ κ) (K : Phys → ℂ) :
    couplingSource d κ K =O[𝓝 0] fun z => radius z ^ (2 : ℝ) * ‖K z.2‖ := by
  refine IsBigO.of_bound |degreeTwoCoeff (2 * d + 3)| (Eventually.of_forall fun z => ?_)
  have hr := radius_nonneg z
  have le : ‖z.1‖ ^ 2 * Real.exp (-(κ * ‖z.1‖)) ≤ radius z ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    refine (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le z).trans (norm_le_radius z)) 2)
    exact neg_nonpos.mpr (by positivity)
  rw [couplingSource, norm_neg, norm_smul, Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z.1‖ ^ 2 * Real.exp (-(κ * ‖z.1‖))),
    Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le (norm_nonneg _)) (abs_nonneg _)

private theorem oddPart_couplingSource (κ : ℝ) (K : Phys → ℂ) :
    oddPart (couplingSource d κ K) = couplingSource d κ fun y => (K y - K (-y)) / 2 := by
  funext z
  simp only [oddPart, couplingSource, Complex.real_smul]
  ring

private theorem couplingSource_small {κ : ℝ} (hκ : 0 ≤ κ) {K : Phys → ℂ}
    (hK : ContinuousAt K 0) :
    couplingSource d κ K =o[𝓝 0] (fun z => radius z ^ (1 : ℝ)) ∧
      oddPart (couplingSource d κ K) =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  have t : Tendsto (fun z : Chart d => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  constructor
  · have r : (fun z : Chart d => radius z * ‖K z.2‖) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa [radius_zero] using ((radius_continuous (d := d)).tendsto 0).mul
        (hK.tendsto.comp t).norm
    refine (couplingSource_isBigO hκ K).trans_isLittleO ?_
    refine ((isBigO_refl (fun z : Chart d => radius z) _).mul_isLittleO r).congr
      (fun z => ?_) fun z => ?_
    · rw [Real.rpow_two]; ring
    · rw [Real.rpow_one, mul_one]
  · have hn : Tendsto (fun y : Phys => -y) (𝓝 0) (𝓝 0) := continuous_neg.tendsto' _ _ neg_zero
    have odd : Tendsto (fun y : Phys => (K y - K (-y)) / 2) (𝓝 0) (𝓝 0) := by
      simpa using (hK.tendsto.sub (hK.tendsto.comp hn)).div_const (2 : ℂ)
    have r : (fun z : Chart d => ‖(K z.2 - K (-z.2)) / 2‖) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using (odd.comp t).norm
    rw [oddPart_couplingSource]
    refine (couplingSource_isBigO hκ _).trans_isLittleO ?_
    exact ((isBigO_refl (fun z : Chart d => radius z ^ (2 : ℝ)) _).mul_isLittleO r).congr_right
      fun z => mul_one _

end Small

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

private theorem lowerPart_true (d : ℕ) (f : Chart d → ℂ) :
    U.lowerPart d true f = oddPart (U.lowerPart d false f) := by
  funext z
  simp only [lowerPart, oddPart, ite_true, Bool.false_eq_true, ite_false, norm_neg,
    Complex.real_smul]
  ring

private theorem lowerPart_continuous (d : ℕ) {f : Chart d → ℂ} (hf : Continuous f) :
    Continuous (U.lowerPart d false f) := by
  show Continuous fun z => U.lowerPart d false f z
  simp only [lowerPart, Bool.false_eq_true, ite_false]
  fun_prop

/-- A lower mode is `o(T)`, and its odd part is `o(T²)`. -/
private theorem lowerPart_rates (d : ℕ) (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex)
    {f : Chart d → ℂ} (hf : f = P.value d a τ ∨ f = P.energy d a τ) :
    U.lowerPart d false f =o[𝓝 0] (fun z => radius z ^ (1 : ℝ)) ∧
      U.lowerPart d true f =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  constructor <;> refine IsLittleO.of_bound fun ε hε => ?_
  · filter_upwards [P.lowerPart_small d hd a τ hf false ε hε] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
    norm_num at hz ⊢
    exact hz
  · filter_upwards [P.lowerPart_small d hd a τ hf true ε hε] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
    norm_num at hz ⊢
    exact hz

/-- The point of the chart of degree `e` with the same radius in the first tag. -/
private def samePoint {d : ℕ} (e : ℕ) (z : Chart d) : Chart e :=
  (EuclideanSpace.single 0 ‖z.1‖, z.2)

private theorem samePoint_continuous {d : ℕ} (e : ℕ) :
    Continuous (samePoint e : Chart d → Chart e) := by
  have h : Continuous fun r : ℝ => (EuclideanSpace.single 0 r : Dim (2 * e + 1)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ => ℝ) 0)
  exact (h.comp (continuous_norm.comp continuous_fst)).prodMk continuous_snd

private theorem radius_samePoint {d : ℕ} (e : ℕ) (z : Chart d) :
    radius (samePoint e z) = radius z := by
  simp only [radius, samePoint, PiLp.norm_single, norm_norm]

/-- The rates of a mode do not depend on the dimension of the chart on which it is read. -/
private theorem radialMode_rates {d : ℕ} (e : ℕ) (b : Fin (2 * e + 1)) (σ : TestIndex) {p : ℝ}
    (h : U.lowerPart e false (P.value e b σ) =o[𝓝 0] fun z => radius z ^ p)
    (h' : U.lowerPart e true (P.value e b σ) =o[𝓝 0] fun z => radius z ^ (p + 1)) :
    (fun z : Chart d => P.radialMode e b σ ‖z.1‖ z.2) =o[𝓝 0] (fun z => radius z ^ p) ∧
      oddPart (fun z : Chart d => P.radialMode e b σ ‖z.1‖ z.2) =o[𝓝 0]
        fun z => radius z ^ (p + 1) := by
  have t : Tendsto (samePoint e : Chart d → Chart e) (𝓝 0) (𝓝 0) :=
    (samePoint_continuous e).tendsto' _ _ (Prod.ext
      (norm_eq_zero.mp (by simp only [samePoint, Prod.fst_zero, norm_zero, PiLp.norm_single])) rfl)
  rw [lowerPart_true] at h'
  exact ⟨(h.comp_tendsto t).congr_right fun z => congrArg (· ^ p) (radius_samePoint e z),
    (h'.comp_tendsto t).congr_right fun z => congrArg (· ^ (p + 1)) (radius_samePoint e z)⟩

/-- A limit equation on a smaller ball, with its lower modes `m` and its error `R`. -/
private theorem LimitEquation.unpack {d : ℕ} {a : Fin (2 * d + 1)} {τ : TestIndex} {K : Phys → ℂ}
    (hd : d ≤ U.q) (h : P.LimitEquation d a τ K) :
    ∃ T > (0 : ℝ), ∃ m R : Chart d → ℂ,
      (∀ p : ℝ, 0 ≤ p →
        (∀ e ≤ U.q, ∀ b σ, U.lowerPart e false (P.value e b σ) =o[𝓝 0] (fun z => radius z ^ p) ∧
          U.lowerPart e true (P.value e b σ) =o[𝓝 0] fun z => radius z ^ (p + 1)) →
        m =o[𝓝 0] (fun z => radius z ^ p) ∧ oddPart m =o[𝓝 0] fun z => radius z ^ (p + 1)) ∧
      Small 1 R ∧ Small 4 (oddPart R) ∧ ContinuousAt K 0 ∧
      IntegrableOn (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        (U.lowerPart d false (P.value d a τ))
        (fun z => -U.lowerPart d false (P.energy d a τ) z + m z + R z)
        (couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1)) K)) (ball 0 T) ∧
      WeakPoissonOn (ball 0 T) (U.lowerPart d false (P.value d a τ))
        (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
          (U.lowerPart d false (P.value d a τ))
          (fun z => -U.lowerPart d false (P.energy d a τ) z + m z + R z)
          (couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1)) K)) := by
  obtain ⟨T, hT, I, _, e, b, σ, C, R, B, he, hC, hK, iR, bR, oR, eqn⟩ := h
  let m := fun z : Chart d => ∑ i, C i z.2 * P.radialMode (e i) (b i) (σ i) ‖z.1‖ z.2
  have snd {z : Chart d} (hz : z ∈ ball (0 : Chart d) T) : z.2 ∈ ball (0 : Phys) T :=
    mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz))
  have near : ball (0 : Phys) T ∈ 𝓝 (0 : Phys) := ball_mem_nhds _ hT
  have cv := lowerPart_continuous (U := U) d (P.value_continuous d (by omega) a τ)
  have ce := lowerPart_continuous (U := U) d (P.energy_continuous d (by omega) a τ)
  have cm : ContinuousOn m (ball 0 T) := continuousOn_finsetSum _ fun i _ =>
    ((hC i).continuousOn.comp continuous_snd.continuousOn fun z hz => snd hz).mul
      ((lowerPart_continuous (U := U) (e i) (P.value_continuous (e i) (by have := he i; omega)
        (b i) (σ i))).comp (samePoint_continuous (e i))).continuousOn
  have cK : ContinuousOn (couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1)) K)
      (ball 0 T) := by
    have f : Continuous fun z : Chart d => degreeTwoCoeff (2 * d + 3) * ‖z.1‖ ^ 2 *
        Real.exp (-(twoHoleKappa (centreCharge M c) (U.q + 1) * ‖z.1‖)) := by fun_prop
    exact (f.continuousOn.smul (hK.comp continuous_snd.continuousOn fun z hz => snd hz)).neg
  have sub : closedBall (0 : Chart d) (T / 2) ⊆ ball 0 T := closedBall_subset_ball (half_lt_self hT)
  have on {f : Chart d → ℂ} (hf : ContinuousOn f (ball 0 T)) : IntegrableOn f (ball 0 (T / 2)) :=
    ((hf.mono sub).integrableOn_compact (isCompact_closedBall 0 (T / 2))).mono_set
      ball_subset_closedBall
  have ip := ((corner_poleSmul_locallyIntegrableOn isOpen_univ (centreCharge M c)
    (centreCharge M U.nucleus) cv.continuousOn).integrableOn_compact_subset (subset_univ _)
      (isCompact_closedBall 0 (T / 2))).mono_set ball_subset_closedBall
  refine ⟨T / 2, half_pos hT, m, R, fun p hp rates => ?_, ?_, ?_, hK.continuousAt near, ?_,
    Ground.WeakPoissonOn.mono eqn (ball_subset_ball (half_le_self hT.le)) measurableSet_ball⟩
  · have r (i) := P.radialMode_rates (d := d) (e i) (b i) (σ i) (rates (e i) (he i) (b i) (σ i)).1
      (rates (e i) (he i) (b i) (σ i)).2
    have dC (i) : DifferentiableAt ℝ (C i) 0 :=
      ((hC i).contDiffAt near).differentiableAt one_ne_zero
    constructor
    · refine IsLittleO.fun_sum fun i _ => ?_
      have t : Tendsto (fun z : Chart d => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
      exact ((((dC i).continuousAt.tendsto.comp t).isBigO_one ℝ).mul_isLittleO (r i).1).congr_right
        fun z => one_mul _
    · rw [oddPart_sum]
      exact IsLittleO.fun_sum fun i _ => oddPart_mul_isLittleO (dC i) hp (r i).1 (r i).2
  · exact Small.of_bound hT (by norm_num) (by norm_num) bR
  · intro δ hδ
    obtain ⟨r, hr, cap⟩ := oR δ hδ
    refine ⟨r, hr, cap.mono fun z hz => ?_⟩
    rw [oddPart, norm_div]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans hz
  · exact (ip.add (((on ce.continuousOn).neg.add (on cm)).add
      (iR.mono_set (ball_subset_ball (half_le_self hT.le))))).add (on cK)

/-- **The lower modes are small:** they are `o(T³)`, and their odd parts are `o(T⁴)`. -/
private theorem lower_modes_small
    (h : ∀ d ≤ U.q, ∀ (a : Fin (2 * d + 1)) (τ : TestIndex), ∃ K, P.LimitEquation d a τ K)
    (d : ℕ) (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex) :
    U.lowerPart d false (P.value d a τ) =o[𝓝 0] (fun z => radius z ^ (3 : ℝ)) ∧
      U.lowerPart d true (P.value d a τ) =o[𝓝 0] fun z => radius z ^ (3 + 1 : ℝ) := by
  obtain ⟨K, eqn⟩ := h d hd a τ
  obtain ⟨T, hT, m, R, hm, hR, hR', cK, hi, weak⟩ := LimitEquation.unpack P hd eqn
  have hκ : 0 ≤ twoHoleKappa (centreCharge M c) (U.q + 1) :=
    div_nonneg (centreCharge_nonneg M c) (by positivity)
  have hS := couplingSource_small (d := d) hκ cK
  obtain ⟨hm₁, hm₂⟩ := hm 1 zero_le_one fun e he b σ => by
    simpa only [one_add_one_eq_two] using P.lowerPart_rates e he b σ (Or.inl rfl)
  let S := couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1)) K
  let g := fun z => m z + R z + S z
  have cv := lowerPart_continuous (U := U) d (P.value_continuous d (by omega) a τ)
  have even : combinedSource (centreCharge M c) (centreCharge M U.nucleus)
      (U.lowerPart d false (P.value d a τ))
      (fun z => -U.lowerPart d false (P.energy d a τ) z + m z + R z) S =
      combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        (U.lowerPart d false (P.value d a τ)) (g - U.lowerPart d false (P.energy d a τ)) 0 := by
    funext z
    simp only [combinedSource, g, Pi.sub_apply, Pi.zero_apply]
    abel
  have odd : oddPart (combinedSource (centreCharge M c) (centreCharge M U.nucleus)
      (U.lowerPart d false (P.value d a τ)) (g - U.lowerPart d false (P.energy d a τ)) 0) =
      combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        (U.lowerPart d true (P.value d a τ))
          (oddPart g - U.lowerPart d true (P.energy d a τ)) 0 := by
    funext z
    simp only [lowerPart_true, oddPart, combinedSource, pole, norm_neg, Pi.sub_apply,
      Pi.zero_apply, Complex.real_smul]
    ring
  rw [even] at hi weak
  constructor
  · refine P.lower_decay d hd a τ false hT g weak hi ?_
    have s := ((Small.of_isLittleO hm₁).add hR).add (Small.of_isLittleO hS.1)
    norm_num
    simpa only [Small, Real.rpow_one] using s
  · have weak' := weakPoisson_oddPart cv hi weak
    have hi' := integrableOn_oddPart hi
    rw [odd, ← lowerPart_true] at weak'
    rw [odd] at hi'
    have s : Small 2 (oddPart g) := by
      have e : oddPart g = fun z => oddPart m z + oddPart R z + oddPart S z := by
        rw [oddPart_add (fun z => m z + R z), oddPart_add]
      rw [e]
      exact ((Small.of_isLittleO (by simpa only [one_add_one_eq_two] using hm₂)).add
        (hR'.mono (by norm_num) (by norm_num))).add (Small.of_isLittleO hS.2)
    have r := P.lower_decay d hd a τ true hT (oddPart g) weak' hi' (by
      norm_num
      simpa only [Small, Real.rpow_two] using s)
    norm_num at r ⊢
    exact r

/-- **The limit equations have no solution.** -/
theorem not_limitEquations : ¬ P.LimitEquations := by
  rintro ⟨all, eqn⟩
  have rates := P.lower_modes_small all
  obtain ⟨T, hT, m, R, hm, -, hR, -, hi, weak⟩ := LimitEquation.unpack P le_rfl eqn
  obtain ⟨-, hm₂⟩ := hm 3 (by norm_num) rates
  have four : (3 + 1 : ℝ) = 4 := by norm_num
  obtain ⟨T₀, hT₀, absurd⟩ := P.oddMode_not_weakPoisson
  let v := U.lowerPart U.q false (P.value U.q P.component ([],false))
  let e := U.lowerPart U.q false (P.energy U.q P.component ([],false))
  let g := fun z => -oddPart e z + oddPart m z + oddPart R z
  have cv : Continuous v :=
    lowerPart_continuous (U := U) U.q (P.value_continuous U.q (by omega) P.component ([],false))
  have odd : oddPart (combinedSource (centreCharge M c) (centreCharge M U.nucleus) v
      (fun z => -e z + m z + R z)
      (couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) P.coupling)) =
      combinedSource (centreCharge M c) (centreCharge M U.nucleus)
        (U.lowerPart U.q true (P.value U.q P.component ([],false))) g
          (couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) P.oddCoupling) := by
    have s : couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) P.oddCoupling =
        oddPart (couplingSource U.q (twoHoleKappa (centreCharge M c) (U.q + 1)) P.coupling) :=
      (oddPart_couplingSource _ _).symm
    rw [s, lowerPart_true]
    funext z
    simp only [oddPart, combinedSource, pole, norm_neg, g, v, Complex.real_smul]
    ring
  have weak' := weakPoisson_oddPart cv hi weak
  have hi' := integrableOn_oddPart hi
  rw [odd] at weak' hi'
  rw [← lowerPart_true] at weak'
  refine absurd (min T T₀) (lt_min hT hT₀) (min_le_right _ _) g
    (hi'.mono_set (ball_subset_ball (min_le_left _ _))) ?_
      (Ground.WeakPoissonOn.mono weak' (ball_subset_ball (min_le_left _ _)) measurableSet_ball)
  have he : (fun z => -oddPart e z) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    have r := (rates U.q le_rfl P.component ([],true)).2
    rw [← P.energy_image U.q le_rfl P.component, lowerPart_true, four] at r
    exact r.neg_left
  rw [four] at hm₂
  exact ((Small.of_isLittleO he).add (Small.of_isLittleO hm₂)).add hR

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
