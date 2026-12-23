module

public import ThermalCrystals.Ground.BallLift
public import ThermalCrystals.Ground.LiftedTrace
public import ThermalCrystals.Ground.LiftedTraceBounds
public import ThermalCrystals.Ground.SobolevTraceTaylor

/-!
# High angular degrees near the first electron

A function of angular degree at least `D` in the first electron, with `D + 2` derivatives in the
position `x` of the first electron and two in that of the second, is at most `C ‖x‖ ^ D` in `H²`
of the second electron. The derivatives of order at most `D` in `x` have continuous traces. Those
of order below `D` vanish at `x = 0`: by Hardy's inequality their square integral over `‖x‖ < t`
is at most `C t ^ 4`, whereas the volume of this ball is `C t ^ 3`. The mean value inequality,
applied `D` times, gives the bound.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology ENNReal InnerProductSpace
namespace ThermalCrystals.Ground

/-! ## Functions with vanishing derivatives -/

section Calculus

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n D : ℕ}

/-- The differential with the partial derivatives `g j`. -/
def differential (g : Fin n → Y) : EuclideanSpace ℝ (Fin n) →L[ℝ] Y :=
  ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (g j)

theorem differential_apply (g : Fin n → Y) (h : EuclideanSpace ℝ (Fin n)) :
    differential g h = ∑ j, h j • g j := by
  simp [differential]

theorem norm_differential_le {g : Fin n → Y} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j, ‖g j‖ ≤ B) :
    ‖differential g‖ ≤ n * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [differential_apply]
  have each (j : Fin n) : ‖h j • g j‖ ≤ ‖h‖ * B := by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le h j) (hg j) (norm_nonneg _) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => each j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- If the derivatives of order below `D` vanish at the origin and those of order `D` are bounded,
the function is at most a multiple of `‖x‖ ^ D`. -/
theorem norm_le_pow_of_vanishing {G : List (Fin n) → EuclideanSpace ℝ (Fin n) → Y} {B : ℝ}
    (hB : 0 ≤ B)
    (step : ∀ u, u.length < D → ∀ x, HasFDerivAt (G u) (differential fun j => G (j :: u) x) x)
    (zero : ∀ u, u.length < D → G u 0 = 0) (top : ∀ u, u.length = D → ∀ x, ‖G u x‖ ≤ B) :
    ∀ k u, u.length + k = D → ∀ x, ‖G u x‖ ≤ (n:ℝ) ^ k * B * ‖x‖ ^ k
  | 0, u, hu, x => by simpa using top u (by simpa using hu) x
  | k + 1, u, hu, x => by
    have low : u.length < D := by omega
    have hx : 0 ≤ (n:ℝ) ^ k * B * ‖x‖ ^ k := by positivity
    have ball := convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖
    have key := ball.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := G u)
      (C := n * ((n:ℝ) ^ k * B * ‖x‖ ^ k)) (fun z _ => (step u low z).hasFDerivWithinAt)
      (fun z hz => norm_differential_le hx fun j => ?_) (mem_closedBall_self (norm_nonneg x))
      (mem_closedBall_zero_iff.mpr le_rfl)
    · rw [zero u low, sub_zero, sub_zero] at key
      refine key.trans_eq ?_
      ring
    · refine (norm_le_pow_of_vanishing hB step zero top k (j :: u) (by
        simp only [List.length_cons]
        omega) z).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (mem_closedBall_zero_iff.mp hz) k) (by positivity)

/-- A continuous function whose square integral over the ball of radius `t` is at most a multiple of
`t ^ 4` vanishes at the origin of `ℝ³`. -/
theorem eq_zero_of_small_integrals {g : Phys → Y} (hg : ContinuousAt g 0) {M ε : ℝ} (hε : 0 < ε)
    (small : ∀ t, 0 < t → t < ε →
      ∫⁻ x in ball (0 : Phys) t, ‖g x‖ₑ ^ 2 ≤ ENNReal.ofReal (M * t ^ 4)) : g 0 = 0 := by
  by_contra ne
  have pos : 0 < ‖g 0‖ / 2 := by positivity
  set c := ‖g 0‖ / 2 with hc
  set V := (volume : Measure Phys).real (ball 0 1) with hV
  have hVpos : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff_ball.mp
    (hg.norm.eventually (lt_mem_nhds (show c < ‖g 0‖ by rw [hc]; linarith)))
  have main (t : ℝ) (ht : 0 < t) (htε : t < ε) (htδ : t < δ) : c ^ 2 * V ≤ M * t := by
    have low : ENNReal.ofReal (c ^ 2) * volume (ball (0 : Phys) t) ≤
        ENNReal.ofReal (M * t ^ 4) := by
      refine le_trans ?_ (small t ht htε)
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ pos.le (near x (ball_subset_ball htδ.le hx)).le 2)
    have vol : volume (ball (0 : Phys) t) = ENNReal.ofReal (t ^ 3 * V) := by
      rw [Measure.addHaar_ball _ _ ht.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_mul (by positivity), hV, ofReal_measureReal measure_ball_lt_top.ne]
    rw [vol, ← ENNReal.ofReal_mul (by positivity)] at low
    have pos4 : 0 < c ^ 2 * (t ^ 3 * V) := by positivity
    have real := (ENNReal.ofReal_le_ofReal_iff' .. |>.mp low).resolve_right (not_le.mpr pos4)
    have cube : 0 < t ^ 3 := by positivity
    refine le_of_mul_le_mul_left ?_ cube
    linarith
  have lim : Tendsto (fun t : ℝ => M * t) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_const_mul M).tendsto (0:ℝ)
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have bad : c ^ 2 * V ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε hδ)] with t ht
    exact main t ht.1 (ht.2.trans_le (min_le_left _ _)) (ht.2.trans_le (min_le_right _ _))
  exact absurd bad (not_le.mpr (by positivity))

end Calculus

/-! ## Derivatives of the traces -/

/-- The trace of a mixed jet is differentiable in the first variable while `p` derivatives are left,
`2 p = n + 3`, and its derivatives are the traces of the derivatives. -/
theorem hasFDerivAt_mixedTrace {n m p a b : ℕ} (hp : 2 * p = n + 3) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K]
    [CompleteSpace K] {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}
    (hJ : IsMixedSobolevJet a b J) {u : List (Fin n)} {v : List (Fin m)}
    (hu : p + u.length ≤ a) (hv : v.length ≤ b) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (mixedTrace (fun w => J (w ++ u)) v)
      (differential fun j => mixedTrace (fun w => J (w ++ j :: u)) v x) x := by
  obtain ⟨ω, mono, pos, -, taylor⟩ := jet_taylor_littleO_at n p hp
    (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) _ (mixed_curry _ (hJ.shiftX u p hu) v hv).1
  refine .of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  have small : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => ω 1 * ‖y - x‖ ^ (1 / 2 : ℝ)) (𝓝 x) (𝓝 0) := by
    have cont : Continuous fun y : EuclideanSpace ℝ (Fin n) => ω 1 * ‖y - x‖ ^ (1 / 2 : ℝ) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
        fun _ => .inr (by norm_num))
    have := cont.tendsto x
    simpa using this
  filter_upwards [small.eventually (gt_mem_nhds hc), ball_mem_nhds x one_pos] with y h₁ h₂
  rw [mem_ball, dist_eq_norm] at h₂
  rw [differential_apply]
  have split : ‖y - x‖ ^ (3 / 2 : ℝ) = ‖y - x‖ ^ (1 / 2 : ℝ) * ‖y - x‖ := by
    obtain h | h := (norm_nonneg (y - x)).eq_or_lt
    · rw [← h, mul_zero, Real.zero_rpow (by norm_num)]
    · nth_rewrite 3 [← Real.rpow_one ‖y - x‖]
      rw [← Real.rpow_add h]
      norm_num
  refine (taylor x y).trans ?_
  rw [split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h₁.le) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (mono h₂.le) (Real.rpow_nonneg (norm_nonneg _) _)

namespace LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The restriction of a function of the second electron to the ball of radius `ρ`. -/
def nearSecond (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ρ : ℝ) :
    Lp H 2 (volume : Measure Phys) →L[ℝ] Lp H 2 (volume.restrict (ball (0 : Phys) ρ)) :=
  LpToLpRestrictCLM Phys H ℝ volume 2 (ball 0 ρ)

theorem nearSecond_ae (ρ : ℝ) (f : Lp H 2 (volume : Measure Phys)) :
    nearSecond H ρ f =ᵐ[volume.restrict (ball (0 : Phys) ρ)] f :=
  LpToLpRestrictCLM_coeFn (𝕜 := ℝ) _ f

theorem norm_nearSecond_le (ρ : ℝ) (f : Lp H 2 (volume : Measure Phys)) :
    ‖nearSecond H ρ f‖ ≤ ‖f‖ :=
  norm_Lp_toLp_restrict_le _ f

/-- The square integral over `‖x‖ < t` of the trace of a derivative, on a ball of the second
electron. -/
theorem lintegral_nearSecond_trace {a b : ℕ} {J : List (Fin 3) → List (Fin 3) → Phys × Phys → H}
    (hJ : IsMixedSobolevJet a b J) {u v : List (Fin 3)} (hu : 3 + 2 * u.length < 2 * a)
    (hv : v.length ≤ b) (t ρ : ℝ) :
    ∫⁻ x in ball (0 : Phys) t, ‖nearSecond H ρ (mixedTrace (fun w => J (w ++ u)) v x)‖ₑ ^ 2 =
      ∫⁻ z in ball (0 : Phys) t ×ˢ ball (0 : Phys) ρ, ‖J u v z‖ₑ ^ 2 := by
  have meas : AEMeasurable (fun z => ‖J u v z‖ₑ ^ 2)
      ((volume.restrict (ball (0 : Phys) t)).prod (volume.restrict (ball (0 : Phys) ρ))) := by
    rw [Measure.prod_restrict]
    exact ((hJ.memLp u v (by omega) hv).aestronglyMeasurable.restrict.eNorm.pow_const 2)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ meas]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hJ.traceJet_ae hu hv)] with x hx
  rw [Lp.eNorm_def, RadialLift.eLpNorm_two_pow (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [nearSecond_ae ρ (mixedTrace (fun w => J (w ++ u)) v x), ae_restrict_of_ae hx]
    with y h₁ h₂
  rw [h₁]
  exact congrArg (‖·‖ₑ ^ 2) h₂

/-- The jet norm on a set from a bound for each word. -/
theorem localJetNormSq_le {U : Set Phys} {K : List (Fin 3) → Phys → H} {A : ℝ}
    (h : ∀ w : List (Fin 3), w.length ≤ 2 → ∫ y in U, ‖K w y‖ ^ 2 ≤ A) :
    localJetNormSq U K 2 ≤ 13 * A := by
  have main : ∀ k (w : List (Fin 3)), k + w.length ≤ 2 → localJetIntegral U K k w ≤ 3 ^ k * A := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simpa only [localJetIntegral, pow_zero, one_mul] using h w (by omega)
    | succ k ih =>
      intro w hw
      refine (Finset.sum_le_sum fun j _ => ih (j :: w) (by
        simp only [List.length_cons]
        omega)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
      push_cast
      ring
  have h₀ := main 0 [] (by simp)
  have h₁ := main 1 [] (by simp)
  have h₂ := main 2 [] (by simp)
  simp only [localJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

/-- A function of angular degree at least `D` in the first electron is at most `C ‖x‖ ^ D` in `H²`
of the second electron. -/
theorem exists_tail_slices (D : ℕ) {ρ r₁ : ℝ} (hρ : 0 < ρ) (hr : ρ < r₁) (hr₁ : r₁ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {f : Euclid 6 → H} {B : ℝ},
      JetBound (tagBall r₁ r₁) (tagOrder (D + 2) 2) B f →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r₁ r₁ →
        regionTail (tagBall r₁ r₁) D f z = f z) →
      ∃ K : Phys → List (Fin 3) → Phys → H, (∀ x, IsHilbertSobolevJet 2 (K x)) ∧
        (∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 ρ → ∀ᵐ y ∂(volume : Measure Phys),
          y ∈ ball 0 ρ → K x [] y = f (jointTagCoords.symm (x, y))) ∧
        ∀ x, localJetNormSq (ball (0 : Phys) ρ) (K x) 2 ≤ (C * B * ‖x‖ ^ D) ^ 2 := by
  obtain ⟨χ, -, -, -, one, C₀, hC₀, cut⟩ := exists_ball_jet.{0} hρ hr
  obtain ⟨C₁, hC₁, order⟩ := exists_tail_order.{0} D (D + 2) 2 hρ hρ hr hr hr₁
  obtain ⟨C₂, hC₂, trace⟩ := exists_mixedTrace_le (n := 3) 3 2 (by norm_num)
  refine ⟨4 * (3 ^ D * (C₂ * C₀ (D + 2) 2)), by have := hC₀ (D + 2) 2; positivity, ?_⟩
  intro H _ _ _ _ f B h tail
  obtain ⟨J, J0, jetJ⟩ := cut f
  obtain ⟨jet, norm, near⟩ := jetJ _ _ B h
  obtain ⟨j, jetj, rfl, bound⟩ := h
  have hB : 0 ≤ B := (bound 0 (zero_mem_tagOrder _ _)).1
  have sub : punctured ρ ρ ⊆ tagBall r₁ r₁ := inter_subset_left.trans (tagBall_mono hr.le hr.le)
  have weighted := order jetj bound tail
  rw [Nat.min_eq_right (by omega)] at weighted
  have size : 0 ≤ C₀ (D + 2) 2 * B := mul_nonneg (hC₀ _ _) hB
  -- the derivatives of order below `D` vanish on the axis
  have zero (u v : List (Fin 3)) (hu : u.length < D) (hv : v.length ≤ 2) :
      nearSecond H ρ (mixedTrace (fun w => J (w ++ u)) v 0) = 0 := by
    have hc := tagWord_mem (p := D + 2) (s := 2) (u := u) (v := v) (by omega) hv
    have hcu : orderX (tagWord u v) ≤ u.length :=
      (tagWord_mem (u := u) (v := v) le_rfl hv).1
    have cont := (jet.continuous_trace (u := u) (v := v) (by omega) hv).continuousAt (x := 0)
    refine eq_zero_of_small_integrals (M := (C₁ * B) ^ 2)
      ((nearSecond H ρ).continuous.continuousAt.comp cont) hρ fun t ht htρ => ?_
    refine (lintegral_nearSecond_trace jet (by omega) hv t ρ).trans_le ?_
    have away := weighted.bound_of hc ((jetj.mem _ hc).mono sub) ((jetj.weak _ hc).mono sub)
    have inner : SquareBound (tagBall t ρ) (t ^ 2 * (C₁ * B)) (j (tagWord u v)) := by
      refine SquareBound.of_punctured ?_
      have small := away.mono (punctured_mono htρ.le le_rfl) le_rfl
      refine small.of_norm_le (by positivity)
        ((bound _ hc).aestronglyMeasurable.mono_measure (Measure.restrict_mono
          ((punctured_mono htρ.le le_rfl).trans sub) le_rfl)) ?_
      filter_upwards [ae_restrict_mem (isOpen_punctured t ρ).measurableSet] with z hz
      have pos := norm_tagX_pos hz
      have power : 1 ≤ t ^ 2 * ‖tagX z‖ ^ ((orderX (tagWord u v) : ℤ) - (D + 1 : ℕ)) := by
        have le : ‖tagX z‖ ^ (-2 : ℤ) ≤ ‖tagX z‖ ^ ((orderX (tagWord u v) : ℤ) - (D + 1 : ℕ)) :=
          zpow_le_zpow_right_of_le_one₀ pos (hz.1.1.le.trans (htρ.le.trans (hr.le.trans hr₁)))
            (by push_cast; omega)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left le (by positivity))
        rw [zpow_neg, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ pos.le hz.1.1.le 2
      rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg pos.le _), ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) power
    have openT := isOpen_tagBall t ρ
    have region : tagBall t ρ = jointTagCoords ⁻¹' (ball (0 : Phys) t ×ˢ ball (0 : Phys) ρ) := by
      ext z
      simp only [mem_preimage, mem_prod, mem_ball_zero_iff]
      rfl
    have read : ∫⁻ z in ball (0 : Phys) t ×ˢ ball (0 : Phys) ρ, ‖J u v z‖ₑ ^ 2 =
        ∫⁻ q in tagBall t ρ, ‖j (tagWord u v) q‖ₑ ^ 2 := by
      rw [← jointTagCoords_preserving.setLIntegral_comp_preimage_emb
        jointTagCoords.toHomeomorph.measurableEmbedding, ← region]
      refine setLIntegral_congr_fun_ae openT.measurableSet ?_
      filter_upwards [near u v _ (by omega) hv (jetj.mem _ hc) (jetj.weak _ hc)] with q hq mem
      rw [hq (tagBall_mono htρ.le le_rfl mem)]
    rw [read, ← RadialLift.eLpNorm_two_pow inner.aestronglyMeasurable]
    refine (pow_le_pow_left₀ zero_le inner.2 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow inner.1]
    congr 1
    ring
  -- `D` applications of the mean value inequality
  have small (v : List (Fin 3)) (hv : v.length ≤ 2) (x : Phys) :
      ‖nearSecond H ρ (mixedTrace J v x)‖ ≤ 3 ^ D * (C₂ * (C₀ (D + 2) 2 * B)) * ‖x‖ ^ D := by
    have := norm_le_pow_of_vanishing (D := D)
      (G := fun u x => nearSecond H ρ (mixedTrace (fun w => J (w ++ u)) v x))
      (mul_nonneg hC₂ size) (fun u hu x => ?_) (fun u hu => zero u v hu hv) (fun u hu x => ?_)
      D [] (by simp) x
    · simpa only [List.append_nil, Nat.cast_ofNat] using this
    · have := (nearSecond H ρ).hasFDerivAt.comp x (hasFDerivAt_mixedTrace (p := 3) rfl jet (u := u) (by omega) hv x)
      refine this.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
      rw [ContinuousLinearMap.comp_apply, differential_apply, differential_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    · exact (norm_nearSecond_le _ _).trans ((trace size jet norm u v (by omega) hv).2 x)
  refine ⟨fun x v => mixedTrace J v x, mixedTrace_isHilbertSobolevJet (by omega) jet, ?_,
    fun x => ?_⟩
  · filter_upwards [jet.traceJet_ae (u := []) (v := []) (by simp; omega) (by simp),
      ae_slices_of_ae (near [] [] _ (by simp) (by simp) (jetj.mem 0 (zero_mem_tagOrder _ _))
        (jetj.weak 0 (zero_mem_tagOrder _ _)))] with x h₁ h₂ hx
    filter_upwards [h₁, h₂] with y h₁ h₂ hy
    have mem : jointTagCoords.symm (x, y) ∈ tagBall ρ ρ :=
      ⟨by rw [tagX_jointTagCoords_symm]; exact mem_ball_zero_iff.mp hx,
        by rw [tagY_jointTagCoords_symm]; exact mem_ball_zero_iff.mp hy⟩
    have := h₂ mem
    rw [jointTagCoords.apply_symm_apply] at this
    exact ((congrArg (fun J' => (mixedTrace J' [] x : Phys → H) y) (funext fun w => by
      rw [List.append_nil])).symm.trans h₁).trans this
  · refine (localJetNormSq_le (A := (3 ^ D * (C₂ * (C₀ (D + 2) 2 * B)) * ‖x‖ ^ D) ^ 2)
      fun v hv => ?_).trans ?_
    · refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) (small v hv x) 2)
      rw [← Lp.toLp_coeFn (nearSecond H ρ (mixedTrace J v x)) (Lp.memLp _),
        RadialLift.norm_toLp_sq]
      exact integral_congr_ae ((nearSecond_ae ρ _).mono fun y hy =>
        congrArg (‖·‖ ^ 2) hy.symm)
    · have : 0 ≤ (3 ^ D * (C₂ * (C₀ (D + 2) 2 * B)) * ‖x‖ ^ D) ^ 2 := by positivity
      calc _ ≤ 16 * (3 ^ D * (C₂ * (C₀ (D + 2) 2 * B)) * ‖x‖ ^ D) ^ 2 := by linarith
        _ = _ := by ring

end LiftRegularity

end ThermalCrystals.Ground
