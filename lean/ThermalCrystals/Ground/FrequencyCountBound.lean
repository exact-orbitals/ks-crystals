import ThermalCrystals.Ground.NuclearFormBound
import ThermalCrystals.Ground.DensityCeiling
import ThermalCrystals.Ground.CountLogUniform
import ThermalCrystals.Ground.TagKineticUniform
import ThermalCrystals.Ground.TwoTagChartCount
import ThermalCrystals.Ground.PairHardy

/-!
# The Gaussian count average of the chart patch

Step (9) of the frequency ceiling. Throughout
`S = Λ.supercell l hl`, `k_r = gaussKernel r`, `M_E(r) = (E.gaussMass c r).toReal`, the count
density is `E.chartCount c a y = countForm (radialCoreBall S c (2a)) (E.column (greenProjection S y))`
(`NuclearFormBound.lean`), and the Gaussian count average on a physical ball of radius `ρ ≤ 2a`
about the centre is

  `Q_E(r) = ∫ x in ball 0 ρ, k_r(x) · E.chartCount c a (c + x)`.

* `countBound_split` (the split of the local count at `K`): from `GroundCountExpMoment M`,
  for every `ρ ≤ 2a` there are `C ≥ 0` and `κ > 0` such that for every supercell size, every
  ground ensemble, every centre `c`, every `r > 0` and every `K ≥ 0`,
  `Q_E(r) ≤ C (1 + K)² M_E(r) + C exp(-κ K^{5/4})`, and the integrand is integrable on the ball.
  No size threshold and no separation of the centre are needed; the constants do not depend on
  the size, the ensemble, the centre, the radius or `K`.
* `countBound_log`: with `count_log_bound_uniform` at `s = 5/4`,
  `Q_E(r) / M_E(r) ≤ C (1 + log (B / M_E(r)))^{8/5}` for every `B ≥ max 1 M_E(r)`, with one `C`.
  `countBound_log_mul` is the same multiplied by `M_E(r)`.
* Upper bounds of the Gaussian mass that give one `B`: `countBound_mass_le_primitive`
  (`M_E(r) ≤ primitiveGaussConst Λ s · q` for `r ≤ s`, no premise) and `countBound_mass_le_cube`
  (`M_E(r) ≤ B (2π)^{3/2} r³` for all sizes `l ≥ L₀`, from `density_ceiling` under
  `GroundUniformH2 M`; `countBound_integral_gaussKernel` is `∫ k_r = (2π)^{3/2} r³`).
* `countBound_gauss_log`: if `m t^κ ≤ M_E(t)` at a radius `t ≤ r₀`, then
  `Q_E(t) ≤ C (1 + |log t|)^{8/5} M_E(t)`, via the
  elementary `countBound_log_le`.
* `countBound_ball` (the count claim, in the form of (F4)): if
  `m t^κ ≤ M_E(t)` at a radius `t ≤ r₀` with `A t ≤ ρ`, then
  `∫ x in ball 0 (A t), E.chartCount c a (c + x) ≤ C (1 + |log t|)^{8/5} M_E(t)`, with `C`
  depending on `Λ, M, a, ρ, A, r₀, m, κ` only.
* Along a `GroundSequence`: `GroundSequence.countBound_split`, `GroundSequence.countBound_log`,
  `GroundSequence.countBound_mass_le_cube`, `GroundSequence.countBound_gauss_log` and
  `GroundSequence.countBound_ball` (the shape of `count_ball_statement`, with the polynomial mass
  lower bound of (F1) as hypothesis).

Route of the split. At `K ≥ 0` the count weight splits pointwise,
`(1 + N_U)² ≤ (1 + K)² + 1_{N_U > K} (1 + N_U)²`. The low part integrates against `k_r` to at most
`(1 + K)² M_E(r)`. For the high part `k_r ≤ 1`; the physical ball `B_ρ(c)` is covered by a fixed
number of supercell tiles (`countBound_setLIntegral_ball_le`; the supercell tiles are larger
than the primitive ones), so its integral is at most a fixed multiple of the supercell integral
of the high part over the tag patch `V = radialCoreBall S c ρ ⊆ U`. The column law
(`GroundCell.lintegral_columnFun_spectators`) turns this into `N E[1_V(tag) w(N_U(spectators))]`,
and tag symmetry (`GroundCell.countBound_tag_symm`) into `E[N_V w(N_U)] ≤ E[N_U w(N_U)]`: the
tag is counted. Finally `countBound_tail` bounds `E[1_{N_U > K} (1 + N_U)³]` by
`C exp(-κ K^{5/4})`: the patch `U` is covered by a fixed finite number of moment balls
(`exists_radialCoreBall_chart_cover`), `N_U` is at most that number times the largest moment-ball
count, and the exponential moment of `GroundCountExpMoment` absorbs the polynomial factor.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-! ## A physical ball is covered by a bounded number of supercell tiles -/

private theorem countBound_supercell_inv (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    (Λ.supercell l hl).A⁻¹ = ((l : ℝ)⁻¹) • Λ.A⁻¹ := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Matrix.inv_eq_left_inv
  change ((l : ℝ)⁻¹ • Λ.A⁻¹) * ((l : ℝ) • Λ.A) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hl0, one_smul,
    Matrix.nonsing_inv_mul _ Λ.det_ne_zero.isUnit]

private theorem countBound_cellRadius_supercell_le (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    cellRadius (Λ.supercell l hl) ≤ cellRadius Λ := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hinv : |(l : ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ hl1
  have hlip : invCoordLip (Λ.supercell l hl) ≤ invCoordLip Λ := by
    unfold invCoordLip
    rw [countBound_supercell_inv]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hinv
  unfold cellRadius
  have := Int.ceil_mono hlip
  omega

/-- **Tile bound for a physical ball.** One constant `T` bounds the integral over any physical
ball of radius `ρ` of a nonnegative measurable supercell function, composed with the projection,
by `T` times its supercell integral, for every supercell size and every centre. -/
theorem countBound_setLIntegral_ball_le (Λ : Lattice) (ρ : ℝ) :
    ∃ T ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (c : Phys) {F : Cell → ℝ≥0∞}, Measurable F →
      ∫⁻ y in ball c ρ, F (greenProjection (Λ.supercell l hl) y) ≤
        ENNReal.ofReal T * ∫⁻ z, F z ∂cellMeasure (Λ.supercell l hl) := by
  classical
  obtain ⟨D, -, hD⟩ := (isCompact_closedBall (0 : Phys) ρ).elim_nhds_subcover
    (fun d => ball d 1) (fun d _ => ball_mem_nhds d one_pos)
  have hR : (0 : ℝ) < cellRadius Λ := by exact_mod_cast cellRadius_pos Λ
  refine ⟨D.card * (2 * (cellRadius Λ : ℝ) + 1) ^ 3, by positivity, ?_⟩
  intro l hl c F hF
  set S := Λ.supercell l hl
  have hRS : (0 : ℝ) < cellRadius S := by exact_mod_cast cellRadius_pos S
  have hRle : (cellRadius S : ℝ) ≤ cellRadius Λ := by
    exact_mod_cast countBound_cellRadius_supercell_le Λ l hl
  have hunit (x : Phys) : ∫⁻ y in ball x 1, F (greenProjection S y) ≤
      ENNReal.ofReal ((2 * (cellRadius Λ : ℝ) + 1) ^ 3) * ∫⁻ z, F z ∂cellMeasure S := by
    refine (setLIntegral_lift_ball_le S le_rfl hF).trans ?_
    have hcell : ∫⁻ z, F z ∂cellMeasure S = ENNReal.ofReal |S.A.det| * ∫⁻ θ, F θ ∂μcell := by
      rw [cellMeasure, lintegral_smul_measure, smul_eq_mul]
      rfl
    rw [hcell, latCoverConst, ENNReal.ofReal_mul (by positivity), mul_assoc]
    gcongr
  have hcover : ball c ρ ⊆ ⋃ d : D, ball (c + (d : Phys)) 1 := by
    intro y hy
    have hy' : y - c ∈ closedBall (0 : Phys) ρ := by
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (mem_ball.mp hy).le
    obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.mp (hD hy')
    refine mem_iUnion.mpr ⟨⟨d, hd⟩, ?_⟩
    rw [mem_ball, dist_eq_norm] at hyd ⊢
    rwa [show y - (c + d) = y - c - d by abel]
  calc ∫⁻ y in ball c ρ, F (greenProjection S y)
      ≤ ∫⁻ y in ⋃ d : D, ball (c + (d : Phys)) 1, F (greenProjection S y) :=
        lintegral_mono_set hcover
    _ ≤ ∑' d : D, ∫⁻ y in ball (c + (d : Phys)) 1, F (greenProjection S y) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' _d : D, ENNReal.ofReal ((2 * (cellRadius Λ : ℝ) + 1) ^ 3) *
          ∫⁻ z, F z ∂cellMeasure S :=
        tsum_le_tsum fun d => hunit _
    _ = ENNReal.ofReal (D.card * (2 * (cellRadius Λ : ℝ) + 1) ^ 3) *
          ∫⁻ z, F z ∂cellMeasure S := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc]

/-- Translation of a set integral over a ball about the origin. -/
private theorem countBound_setLIntegral_translate (F : Phys → ℝ≥0∞) (c : Phys) (ρ : ℝ) :
    ∫⁻ x in ball (0 : Phys) ρ, F (c + x) = ∫⁻ y in ball c ρ, F y := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  conv_rhs => rw [← lintegral_add_left_eq_self _ c]
  refine lintegral_congr fun x => ?_
  have hmem : c + x ∈ ball c ρ ↔ x ∈ ball (0 : Phys) ρ := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]
  by_cases hx : x ∈ ball (0 : Phys) ρ
  · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hmem.mp h))]

/-! ## The high part of the count weight -/

/-- The part of the count weight `(1 + n)²` above the level `K`. -/
private def countBound_high (K n : ℝ) : ℝ := if K < n then (1 + n) ^ 2 else 0

private theorem countBound_high_nonneg (K n : ℝ) : 0 ≤ countBound_high K n := by
  unfold countBound_high
  split_ifs <;> positivity

private theorem measurable_countBound_high (K : ℝ) : Measurable (countBound_high K) :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- The split of the count weight at `K`. -/
private theorem countBound_weight_le {K n : ℝ} (hK : 0 ≤ K) (hn : 0 ≤ n) :
    (1 + n) ^ 2 ≤ (1 + K) ^ 2 + countBound_high K n := by
  unfold countBound_high
  split_ifs with h
  · nlinarith
  · have : n ≤ K := not_lt.mp h
    nlinarith

private theorem countBound_high_mono {K n n' : ℝ} (hn : 0 ≤ n) (hnn' : n ≤ n') :
    countBound_high K n ≤ countBound_high K n' := by
  unfold countBound_high
  split_ifs with h h'
  · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · exact absurd (h.trans_le hnn') h'
  · positivity
  · exact le_rfl

private theorem countBound_mul_high_le (K n : ℝ) :
    n * countBound_high K n ≤ if K < n then (1 + n) ^ 3 else 0 := by
  unfold countBound_high
  split_ifs
  · nlinarith [sq_nonneg (1 + n)]
  · simp

/-! ## The exponential count tail on a fixed patch -/

/-- **Count tail on a patch.** From the ground count moment, for every patch radius `R` there
are `C ≥ 0` and `κ > 0` such that for every supercell size, every ground ensemble, every
physical centre `c` and every level `K ≥ 0`, the count `N_U` of all electrons in the patch
`U = radialCoreBall S c R` satisfies `E[1_{N_U > K} (1 + N_U)³] ≤ C exp(-κ K^{5/4})`. -/
theorem countBound_tail {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
      (K : ℝ), 0 ≤ K →
      ∫⁻ x, ENNReal.ofReal (if K < taggedCount (radialCoreBall (Λ.supercell l hl) c R) x then
          (1 + taggedCount (radialCoreBall (Λ.supercell l hl) c R) x) ^ 3 else 0)
        ∂E.configurationLaw ≤ ENNReal.ofReal (C * Real.exp (-κ * K ^ (5 / 4 : ℝ))) := by
  classical
  obtain ⟨r, hr, cm, hcm, Dm, hDm, hm⟩ := hmom
  obtain ⟨D, hDne, cover⟩ := exists_radialCoreBall_chart_cover R hr
  set m : ℝ := (D.card : ℝ) with hm_def
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hDne.card_pos
  have hm0 : 0 < m := by linarith
  have hmp : 0 < m ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos hm0 _
  set κ : ℝ := cm / (4 * m ^ (5 / 4 : ℝ)) with hκ_def
  have hκ : 0 < κ := by positivity
  have h2κ : 2 * κ * m ^ (5 / 4 : ℝ) = cm / 2 := by
    rw [hκ_def]
    field_simp
    ring
  set A3 : ℝ := ((Nat.factorial 3 : ℕ) : ℝ) * Real.exp (2 * κ) / κ ^ 3 with hA3_def
  have hA3 : 0 ≤ A3 := by positivity
  have hden : 0 < 1 - Real.exp (-cm / 2) := by
    have : Real.exp (-cm / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  set Mom : ℝ := Dm / (1 - Real.exp (-cm / 2)) with hMom_def
  have hMom : 0 ≤ Mom := div_nonneg hDm.le hden.le
  refine ⟨A3 * (m * Mom), by positivity, κ, hκ, ?_⟩
  intro l hl E c K hK
  set S := Λ.supercell l hl
  let U := radialCoreBall S c R
  let W : Phys → Set Cell := fun d => radialCoreBall S (c + d) r
  let e : Phys → (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ := fun d x =>
    Real.exp ((cm / 2) * (taggedCount (W d) x) ^ (5 / 4 : ℝ))
  have he0 (d : Phys) (x : Fin (M.q * l ^ 3) → Cell × Fin 2) : 0 ≤ e d x :=
    (Real.exp_pos _).le
  have hpt (x : Fin (M.q * l ^ 3) → Cell × Fin 2) :
      (if K < taggedCount U x then (1 + taggedCount U x) ^ 3 else 0) ≤
        A3 * Real.exp (-κ * K ^ (5 / 4 : ℝ)) * ∑ d ∈ D, e d x := by
    have hsum0 : 0 ≤ ∑ d ∈ D, e d x := Finset.sum_nonneg fun d _ => he0 d x
    split_ifs with hKn
    · set n := taggedCount U x with hn_def
      have hn0 : 0 ≤ n := taggedCount_nonneg' U x
      obtain ⟨d₀, hd₀, hmax⟩ := D.exists_max_image (fun d => taggedCount (W d) x) hDne
      set n₀ := taggedCount (W d₀) x with hn₀_def
      have hn₀ : 0 ≤ n₀ := taggedCount_nonneg' _ x
      have hcount : n ≤ m * n₀ := by
        calc n ≤ ∑ d ∈ D, taggedCount (W d) x := taggedCount_le_sum_cover (cover S c) x
          _ ≤ ∑ _d ∈ D, n₀ := Finset.sum_le_sum hmax
          _ = m * n₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hpow : n ^ (5 / 4 : ℝ) ≤ m ^ (5 / 4 : ℝ) * n₀ ^ (5 / 4 : ℝ) := by
        rw [← Real.mul_rpow hm0.le hn₀]
        exact Real.rpow_le_rpow hn0 hcount (by norm_num)
      have hK' : K ^ (5 / 4 : ℝ) ≤ n ^ (5 / 4 : ℝ) := Real.rpow_le_rpow hK hKn.le (by norm_num)
      have hexp : κ * n ^ (5 / 4 : ℝ) ≤ -κ * K ^ (5 / 4 : ℝ) + (cm / 2) * n₀ ^ (5 / 4 : ℝ) := by
        have h1 : κ * K ^ (5 / 4 : ℝ) ≤ κ * n ^ (5 / 4 : ℝ) := mul_le_mul_of_nonneg_left hK' hκ.le
        have h2 : κ * n ^ (5 / 4 : ℝ) ≤ κ * (m ^ (5 / 4 : ℝ) * n₀ ^ (5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hκ.le
        have h3 : 2 * (κ * (m ^ (5 / 4 : ℝ) * n₀ ^ (5 / 4 : ℝ))) =
            cm / 2 * n₀ ^ (5 / 4 : ℝ) := by
          rw [← h2κ]
          ring
        linarith
      calc (1 + n) ^ 3 ≤ A3 * Real.exp (κ * n ^ (5 / 4 : ℝ)) := pow_le_exp_rpow 3 hκ hn0
        _ ≤ A3 * (Real.exp (-κ * K ^ (5 / 4 : ℝ)) * e d₀ x) := by
            gcongr
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr hexp
        _ ≤ A3 * (Real.exp (-κ * K ^ (5 / 4 : ℝ)) * ∑ d ∈ D, e d x) := by
            gcongr
            exact Finset.single_le_sum (fun d _ => he0 d x) hd₀
        _ = _ := by ring
    · positivity
  have hmeasW (d : Phys) : MeasurableSet (W d) := measurableSet_radialCoreBall S _ r
  have he_meas (d : Phys) : Measurable (e d) :=
    Real.measurable_exp.comp (((measurable_taggedCount (hmeasW d)).pow_const _).const_mul _)
  have hmom_d (d : Phys) :
      ∫⁻ x, ENNReal.ofReal (e d x) ∂E.configurationLaw ≤ ENNReal.ofReal Mom := by
    have hbd := (hm E (c + d)).2
    have hint : Integrable (e d) E.configurationLaw := by
      refine Integrable.mono'
        (integrable_const (Real.exp ((cm / 2) * ((M.q * l ^ 3 : ℕ) : ℝ) ^ (5 / 4 : ℝ))))
        (he_meas d).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (he0 d x)]
      apply Real.exp_le_exp.mpr
      have h0 := taggedCount_nonneg' (W d) x
      have h1 := GroundCell.taggedCount_le' (W d) x
      gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => he0 d x)]
    exact ENNReal.ofReal_le_ofReal hbd
  have hsum_meas : Measurable fun x => ∑ d ∈ D, ENNReal.ofReal (e d x) :=
    Finset.measurable_sum _ fun d _ => ENNReal.measurable_ofReal.comp (he_meas d)
  calc ∫⁻ x, ENNReal.ofReal (if K < taggedCount U x then (1 + taggedCount U x) ^ 3 else 0)
        ∂E.configurationLaw
      ≤ ∫⁻ x, ENNReal.ofReal (A3 * Real.exp (-κ * K ^ (5 / 4 : ℝ))) *
          ∑ d ∈ D, ENNReal.ofReal (e d x) ∂E.configurationLaw := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => he0 d x),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (A3 * Real.exp (-κ * K ^ (5 / 4 : ℝ))) *
          ∑ d ∈ D, ∫⁻ x, ENNReal.ofReal (e d x) ∂E.configurationLaw := by
        rw [lintegral_const_mul _ hsum_meas,
          lintegral_finsetSum D (f := fun d x => ENNReal.ofReal (e d x))
            fun d _ => ENNReal.measurable_ofReal.comp (he_meas d)]
    _ ≤ ENNReal.ofReal (A3 * Real.exp (-κ * K ^ (5 / 4 : ℝ))) *
          ∑ _d ∈ D, ENNReal.ofReal Mom := by
        gcongr with d hd
        exact hmom_d d
    _ = ENNReal.ofReal (A3 * (m * Mom) * Real.exp (-κ * K ^ (5 / 4 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hm_def]
        ring

/-! ## Tag symmetry and the spectator count -/

/-- Dropping the tag does not increase the count. -/
private theorem countBound_spectator_le {n N : ℕ} (h : n + 1 = N) (U : Set Cell)
    (c : Fin N → Cell × Fin 2) :
    taggedCount U (fun k : Fin n => c (Fin.cast h k.succ)) ≤ taggedCount U c := by
  classical
  rw [taggedCount_eq_sum, taggedCount_eq_sum]
  let e : Fin n ↪ Fin N := ⟨fun k => Fin.cast h k.succ, fun a b hab => by
    simpa [Fin.ext_iff] using hab⟩
  calc ∑ k : Fin n, U.indicator (fun _ => (1 : ℝ)) (c (Fin.cast h k.succ)).1
      = ∑ j ∈ Finset.univ.map e, U.indicator (fun _ => (1 : ℝ)) (c j).1 := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ j, U.indicator (fun _ => (1 : ℝ)) (c j).1 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

namespace GroundCell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **Tag symmetry with a relabelling invariant weight.** `N ∫ 1_V(x_t) Φ = ∫ N_V Φ` under the
ground law, for every slot `t` and every relabelling invariant `Φ ≥ 0`. -/
theorem countBound_tag_symm (E : GroundCell M l hl) {V : Set Cell} (hV : MeasurableSet V)
    {Φ : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞} (hΦ : Measurable Φ)
    (hperm : ∀ (σ : Equiv.Perm (Fin (M.q * l ^ 3))) c, Φ (c ∘ σ) = Φ c)
    (t : Fin (M.q * l ^ 3)) :
    ((M.q * l ^ 3 : ℕ) : ℝ≥0∞) * ∫⁻ c, V.indicator 1 (c t).1 * Φ c ∂E.configurationLaw =
      ∫⁻ c, configCountE V c * Φ c ∂E.configurationLaw := by
  classical
  have hG (i : Fin (M.q * l ^ 3)) :
      Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 => V.indicator 1 (c i).1 * Φ c :=
    ((measurable_const.indicator hV).comp (measurable_fst.comp (measurable_pi_apply i))).mul hΦ
  have heach (i : Fin (M.q * l ^ 3)) :
      ∫⁻ c, V.indicator 1 (c i).1 * Φ c ∂E.configurationLaw =
        ∫⁻ c, V.indicator 1 (c t).1 * Φ c ∂E.configurationLaw := by
    rw [← E.lintegral_configurationLaw_perm (Equiv.swap t i) (hG t)]
    refine lintegral_congr fun c => ?_
    simp only [Function.comp_apply, Equiv.swap_apply_left, hperm]
  calc ((M.q * l ^ 3 : ℕ) : ℝ≥0∞) * ∫⁻ c, V.indicator 1 (c t).1 * Φ c ∂E.configurationLaw
      = ∑ i : Fin (M.q * l ^ 3), ∫⁻ c, V.indicator 1 (c i).1 * Φ c ∂E.configurationLaw := by
        rw [Finset.sum_congr rfl fun i _ => heach i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ∫⁻ c, ∑ i, V.indicator 1 (c i).1 * Φ c ∂E.configurationLaw :=
        (lintegral_finsetSum _ fun i _ => hG i).symm
    _ = ∫⁻ c, configCountE V c * Φ c ∂E.configurationLaw := by
        refine lintegral_congr fun c => ?_
        rw [configCountE, Finset.sum_mul]

end GroundCell

/-! ## The count density as a lower integral -/

/-- The count form is the lower integral of the count weight against `|v|²`. -/
theorem countBound_ofReal_countForm {S : Lattice} {n : ℕ} {U : Set Cell} (hU : MeasurableSet U)
    (v : ColumnSpace S n) :
    ENNReal.ofReal (countForm U v) =
      ∫⁻ p, ENNReal.ofReal ((1 + taggedCount U p.2.2) ^ 2) * ‖v p‖ₑ ^ 2 ∂columnMeasure S n := by
  rw [countForm, ofReal_integral_eq_lintegral_ofReal (integrable_countForm hU v)
    (ae_of_all _ fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The weighted mass of the entry function at the tag position `z`. -/
private def countBound_cf (E : GroundCell M l hl) (w : ColumnIndex (spectators M l) → ℝ≥0∞)
    (z : Cell) : ℝ≥0∞ :=
  ∫⁻ p, w p * ‖E.columnFun z p‖ₑ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l)

private theorem measurable_countBound_cf (E : GroundCell M l hl)
    {w : ColumnIndex (spectators M l) → ℝ≥0∞} (hw : Measurable w) :
    Measurable (countBound_cf E w) := by
  have h : Measurable fun q : Cell × ColumnIndex (spectators M l) =>
      w q.2 * ‖E.columnFun q.1 q.2‖ₑ ^ 2 :=
    (hw.comp measurable_snd).mul (E.columnFun_stronglyMeasurable.measurable.eNorm.pow_const 2)
  exact h.lintegral_prod_right'

private theorem countBound_ae_cell (E : GroundCell M l hl) {U : Set Cell} (hU : MeasurableSet U) :
    ∀ᵐ z ∂cellMeasure (Λ.supercell l hl),
      ENNReal.ofReal (countForm U (E.column z)) =
          countBound_cf E (fun p => ENNReal.ofReal ((1 + taggedCount U p.2.2) ^ 2)) z ∧
        ‖E.column z‖ₑ ^ 2 = countBound_cf E (fun _ => 1) z := by
  filter_upwards [E.ae_column_eq_columnFun, E.ae_eNorm_sq_column] with z hz hz'
  refine ⟨?_, ?_⟩
  · rw [countBound_ofReal_countForm hU]
    refine lintegral_congr_ae ?_
    filter_upwards [hz] with p hp
    rw [hp]
  · rw [hz']
    unfold countBound_cf
    simp only [one_mul]

/-- The count density of the chart patch is almost everywhere measurable on physical space. -/
theorem GroundCell.aemeasurable_chartCount (E : GroundCell M l hl) (c : Phys) (a : ℝ) :
    AEMeasurable (E.chartCount c a) := by
  have hU := measurableSet_radialCoreBall (Λ.supercell l hl) c (2 * a)
  have h := ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl) (countBound_ae_cell E hU)
  have hw : Measurable fun p : ColumnIndex (spectators M l) =>
      ENNReal.ofReal ((1 + taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * a)) p.2.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_taggedCount hU).comp (measurable_snd.comp measurable_snd)).const_add 1
        |>.pow_const 2)
  refine ⟨fun y => (countBound_cf E _ (greenProjection (Λ.supercell l hl) y)).toReal,
    ((measurable_countBound_cf E hw).comp (measurable_liftId _)).ennreal_toReal, ?_⟩
  filter_upwards [h] with y hy
  rw [GroundCell.chartCount, ← hy.1, ENNReal.toReal_ofReal (countForm_nonneg _ _)]

/-- The high part of the count weight on the tag patch `V ⊆ U`, integrated over the supercell,
is at most `E[1_{N_U > K} (1 + N_U)³]`: column law, then tag symmetry. -/
private theorem countBound_high_law (E : GroundCell M l hl) {U V : Set Cell}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hVU : V ⊆ U) (K : ℝ) :
    ∫⁻ z, V.indicator
        (countBound_cf E fun p => ENNReal.ofReal (countBound_high K (taggedCount U p.2.2))) z
        ∂cellMeasure (Λ.supercell l hl) ≤
      ∫⁻ x, ENNReal.ofReal (if K < taggedCount U x then (1 + taggedCount U x) ^ 3 else 0)
        ∂E.configurationLaw := by
  let g : Cell → (Fin (spectators M l) → Cell × Fin 2) → ℝ≥0∞ := fun z q =>
    V.indicator 1 z * ENNReal.ofReal (countBound_high K (taggedCount U q))
  have hg : Measurable (Function.uncurry g) :=
    ((measurable_const.indicator hV).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp
        ((measurable_countBound_high K).comp ((measurable_taggedCount hU).comp measurable_snd)))
  have h1 : ∫⁻ z, V.indicator
        (countBound_cf E fun p => ENNReal.ofReal (countBound_high K (taggedCount U p.2.2))) z
        ∂cellMeasure (Λ.supercell l hl) =
      ∫⁻ z, ∫⁻ p, g z p.2.2 * ‖E.columnFun z p‖ₑ ^ 2
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) := by
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ V
    · simp only [g, indicator_of_mem hz, Pi.one_apply, one_mul, countBound_cf]
    · simp only [g, indicator_of_notMem hz, zero_mul, lintegral_zero]
  let Φ : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞ := fun c =>
    ENNReal.ofReal (countBound_high K (taggedCount U c))
  have hΦ : Measurable Φ :=
    ENNReal.measurable_ofReal.comp ((measurable_countBound_high K).comp (measurable_taggedCount hU))
  have hperm : ∀ (σ : Equiv.Perm (Fin (M.q * l ^ 3))) c, Φ (c ∘ σ) = Φ c := fun σ c => by
    simp only [Φ, taggedCount_perm]
  rw [h1, E.lintegral_columnFun_spectators hg]
  calc ((M.q * l ^ 3 : ℕ) : ℝ≥0∞) * ∫⁻ c, g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ)) ∂E.configurationLaw
      ≤ ((M.q * l ^ 3 : ℕ) : ℝ≥0∞) * ∫⁻ c, V.indicator 1 (c (tagSlot (particles_succ M hl))).1 *
          Φ c ∂E.configurationLaw := by
        gcongr with c
        simp only [g, Φ]
        gcongr
        exact countBound_high_mono (taggedCount_nonneg' _ _)
          (countBound_spectator_le (particles_succ M hl).symm U c)
    _ = ∫⁻ c, configCountE V c * Φ c ∂E.configurationLaw :=
        E.countBound_tag_symm hV hΦ hperm _
    _ ≤ _ := by
        refine lintegral_mono fun c => ?_
        rw [configCountE_eq_ofReal, ← ENNReal.ofReal_mul (taggedCount_nonneg' _ _)]
        apply ENNReal.ofReal_le_ofReal
        calc taggedCount V c * countBound_high K (taggedCount U c)
            ≤ taggedCount U c * countBound_high K (taggedCount U c) :=
              mul_le_mul_of_nonneg_right (taggedCount_mono' hVU c) (countBound_high_nonneg _ _)
          _ ≤ _ := countBound_mul_high_le _ _

/-- **Core bound in `ℝ≥0∞`.** For a ball radius `ρ ≤ 2a`, a tile constant `T` of the ball
`B_ρ(c)` and a level `K ≥ 0`:
`∫⁻_{B_ρ(0)} k_r C(c + ·) ≤ (1 + K)² M(r) + T E[1_{N_U > K} (1 + N_U)³]`. -/
private theorem countBound_core (E : GroundCell M l hl) (c : Phys) {a ρ : ℝ} (hρa : ρ ≤ 2 * a)
    {T : ℝ} (hT : ∀ {F : Cell → ℝ≥0∞}, Measurable F →
      ∫⁻ y in ball c ρ, F (greenProjection (Λ.supercell l hl) y) ≤
        ENNReal.ofReal T * ∫⁻ z, F z ∂cellMeasure (Λ.supercell l hl))
    (r : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ x in ball (0 : Phys) ρ, ENNReal.ofReal (gaussKernel r x * E.chartCount c a (c + x)) ≤
      ENNReal.ofReal ((1 + K) ^ 2) * E.gaussMass c r +
        ENNReal.ofReal T * ∫⁻ x, ENNReal.ofReal
          (if K < taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * a)) x then
            (1 + taggedCount (radialCoreBall (Λ.supercell l hl) c (2 * a)) x) ^ 3 else 0)
          ∂E.configurationLaw := by
  set S := Λ.supercell l hl
  set U := radialCoreBall S c (2 * a)
  set V := radialCoreBall S c ρ
  have hU : MeasurableSet U := measurableSet_radialCoreBall S c (2 * a)
  have hV : MeasurableSet V := measurableSet_radialCoreBall S c ρ
  have hVU : V ⊆ U := Set.image_mono (closedBall_subset_closedBall hρa)
  let w : ColumnIndex (spectators M l) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((1 + taggedCount U p.2.2) ^ 2)
  let hw : ColumnIndex (spectators M l) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (countBound_high K (taggedCount U p.2.2))
  have hw_meas : Measurable hw :=
    ENNReal.measurable_ofReal.comp ((measurable_countBound_high K).comp
      ((measurable_taggedCount hU).comp (measurable_snd.comp measurable_snd)))
  set Hi := countBound_cf E hw with hHi_def
  have hHi : Measurable Hi := measurable_countBound_cf E hw_meas
  have hsplit (z : Cell) : countBound_cf E w z ≤
      ENNReal.ofReal ((1 + K) ^ 2) * countBound_cf E (fun _ => 1) z + Hi z := by
    have hmz : Measurable fun p : ColumnIndex (spectators M l) => ‖E.columnFun z p‖ₑ ^ 2 :=
      (E.columnFun_stronglyMeasurable.measurable.comp measurable_prodMk_left).eNorm.pow_const 2
    rw [hHi_def]
    unfold countBound_cf
    simp only [one_mul]
    rw [← lintegral_const_mul _ hmz, ← lintegral_add_left (hmz.const_mul _)]
    refine lintegral_mono fun p => ?_
    rw [← add_mul]
    gcongr
    simp only [w, hw]
    rw [← ENNReal.ofReal_add (by positivity) (countBound_high_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (countBound_weight_le hK (taggedCount_nonneg' _ _))
  have hae : ∀ᵐ x : Phys, ENNReal.ofReal (E.chartCount c a (c + x)) ≤
      ENNReal.ofReal ((1 + K) ^ 2) * S.lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x) +
        Hi (greenProjection S (c + x)) := by
    have h := ae_greenProjection_of_ae_cellMeasure S (countBound_ae_cell E hU)
    filter_upwards [(measurePreserving_add_left volume c).quasiMeasurePreserving.ae h] with x hx
    rw [GroundCell.chartCount, hx.1]
    change _ ≤ ENNReal.ofReal ((1 + K) ^ 2) * ‖E.column (greenProjection S (c + x))‖ₑ ^ 2 + _
    rw [hx.2]
    exact hsplit _
  have hmeasHi : Measurable fun x : Phys => Hi (greenProjection S (c + x)) :=
    hHi.comp ((measurable_liftId S).comp (measurable_const_add c))
  calc ∫⁻ x in ball (0 : Phys) ρ, ENNReal.ofReal (gaussKernel r x * E.chartCount c a (c + x))
      ≤ ∫⁻ x in ball (0 : Phys) ρ, (ENNReal.ofReal ((1 + K) ^ 2) *
          (ENNReal.ofReal (gaussKernel r x) * S.lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x)) +
          Hi (greenProjection S (c + x))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hae] with x hx
        have hk1 : ENNReal.ofReal (gaussKernel r x) ≤ 1 :=
          ENNReal.ofReal_le_one.mpr (gaussKernel_le_one r x)
        rw [ENNReal.ofReal_mul (gaussKernel_pos r x).le]
        calc ENNReal.ofReal (gaussKernel r x) * ENNReal.ofReal (E.chartCount c a (c + x))
            ≤ ENNReal.ofReal (gaussKernel r x) * (ENNReal.ofReal ((1 + K) ^ 2) *
                S.lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x) + Hi (greenProjection S (c + x))) :=
              mul_le_mul_right hx _
          _ = ENNReal.ofReal ((1 + K) ^ 2) * (ENNReal.ofReal (gaussKernel r x) *
                S.lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x)) +
              ENNReal.ofReal (gaussKernel r x) * Hi (greenProjection S (c + x)) := by ring
          _ ≤ _ := by
              gcongr
              exact mul_le_of_le_one_left bot_le hk1
    _ = (∫⁻ x in ball (0 : Phys) ρ, ENNReal.ofReal ((1 + K) ^ 2) *
          (ENNReal.ofReal (gaussKernel r x) * S.lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x))) +
        ∫⁻ x in ball (0 : Phys) ρ, Hi (greenProjection S (c + x)) :=
        lintegral_add_right (fun x => ENNReal.ofReal ((1 + K) ^ 2) *
          (ENNReal.ofReal (gaussKernel r x) * S.lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x))) hmeasHi
    _ ≤ _ := by
        gcongr ?_ + ?_
        · calc _ ≤ ∫⁻ x, ENNReal.ofReal ((1 + K) ^ 2) * (ENNReal.ofReal (gaussKernel r x) *
                  S.lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x)) := setLIntegral_le_lintegral _ _
            _ = _ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                rfl
        · rw [countBound_setLIntegral_translate (fun y => Hi (greenProjection S y)) c ρ]
          calc ∫⁻ y in ball c ρ, Hi (greenProjection S y)
              = ∫⁻ y in ball c ρ, V.indicator Hi (greenProjection S y) := by
                refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
                rw [indicator_of_mem]
                exact ⟨y, ball_subset_closedBall hy, rfl⟩
            _ ≤ ENNReal.ofReal T * ∫⁻ z, V.indicator Hi z ∂cellMeasure S :=
                hT (hHi.indicator hV)
            _ ≤ _ := by
                gcongr
                exact countBound_high_law E hU hV hVU K

end Cell

/-! ## The split of the count average at `K` -/

/-- **The count split.** From the ground count
moment, for every ball radius `ρ ≤ 2a` there are `C ≥ 0` and `κ > 0` such that for every
supercell size `l`, every ground ensemble `E`, every centre `c`, every radius `r > 0` and every
level `K ≥ 0` the Gaussian count average `Q_E(r) = ∫_{B_ρ(0)} k_r(x) C(c + x) dx` is the integral
of an integrable function and
`Q_E(r) ≤ C (1 + K)² M_E(r) + C exp(-κ K^{5/4})`.
The low part is the count weight below `K`; the high part, including the tag, is the
exponential count tail. -/
theorem countBound_split {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) {a ρ : ℝ}
    (hρa : ρ ≤ 2 * a) :
    ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
      (r : ℝ), 0 < r → ∀ K : ℝ, 0 ≤ K →
      IntegrableOn (fun x => gaussKernel r x * E.chartCount c a (c + x)) (ball (0 : Phys) ρ) ∧
      ∫ x in ball (0 : Phys) ρ, gaussKernel r x * E.chartCount c a (c + x) ≤
        C * (1 + K) ^ 2 * (E.gaussMass c r).toReal + C * Real.exp (-κ * K ^ (5 / 4 : ℝ)) := by
  obtain ⟨T, hT0, hT⟩ := countBound_setLIntegral_ball_le Λ ρ
  obtain ⟨Ct, hCt, κ, hκ, htail⟩ := countBound_tail hmom (2 * a)
  refine ⟨max 1 (T * Ct), by positivity, κ, hκ, ?_⟩
  intro l hl E c r hr K hK
  have hMfin := E.gaussMass_lt_top c hr
  have hMr0 : 0 ≤ (E.gaussMass c r).toReal := ENNReal.toReal_nonneg
  have hexp0 : 0 ≤ Real.exp (-κ * K ^ (5 / 4 : ℝ)) := (Real.exp_pos _).le
  have hbound : ∫⁻ x in ball (0 : Phys) ρ,
      ENNReal.ofReal (gaussKernel r x * E.chartCount c a (c + x)) ≤
      ENNReal.ofReal ((1 + K) ^ 2 * (E.gaussMass c r).toReal +
        T * (Ct * Real.exp (-κ * K ^ (5 / 4 : ℝ)))) := by
    refine (countBound_core E c hρa (hT l hl c) r hK).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hT0, ENNReal.ofReal_toReal hMfin.ne]
    gcongr
    exact htail l hl E c K hK
  have hf0 : 0 ≤ᵐ[volume.restrict (ball (0 : Phys) ρ)]
      fun x => gaussKernel r x * E.chartCount c a (c + x) :=
    ae_of_all _ fun x => mul_nonneg (gaussKernel_pos r x).le (countForm_nonneg _ _)
  have hmeas : AEStronglyMeasurable (fun x => gaussKernel r x * E.chartCount c a (c + x))
      (volume.restrict (ball (0 : Phys) ρ)) := by
    have hk : Measurable (gaussKernel r) := by
      unfold gaussKernel
      fun_prop
    have hc : AEMeasurable (fun x => E.chartCount c a (c + x)) :=
      (E.aemeasurable_chartCount c a).comp_quasiMeasurePreserving
        (measurePreserving_add_left volume c).quasiMeasurePreserving
    exact (hk.aemeasurable.mul hc).aestronglyMeasurable.restrict
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hf0).mpr
    (hbound.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf0 hmeas]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hbound).trans ?_
  have h1 : (1 + K) ^ 2 * (E.gaussMass c r).toReal ≤
      max 1 (T * Ct) * (1 + K) ^ 2 * (E.gaussMass c r).toReal := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have h2 : T * (Ct * Real.exp (-κ * K ^ (5 / 4 : ℝ))) ≤
      max 1 (T * Ct) * Real.exp (-κ * K ^ (5 / 4 : ℝ)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hexp0
  linarith

/-! ## The logarithmic count bound (9) -/

/-- From the ground count moment, for every ball radius `ρ ≤ 2a` there is
one constant `C ≥ 0` such that for every supercell size, ground ensemble, centre, radius `r > 0`
and every `B ≥ max 1 M_E(r)`, the normalized count average `q_E(r) = Q_E(r) / M_E(r)` satisfies
`q_E(r) ≤ C (1 + log (B / M_E(r)))^{8/5}`. The exponent is `2/s` at `s = 5/4`
(`count_log_bound_uniform`). -/
theorem countBound_log {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) {a ρ : ℝ}
    (hρa : ρ ≤ 2 * a) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys) (r : ℝ), 0 < r →
      ∀ B : ℝ, (E.gaussMass c r).toReal ≤ B → 1 ≤ B →
        (∫ x in ball (0 : Phys) ρ, gaussKernel r x * E.chartCount c a (c + x)) /
            (E.gaussMass c r).toReal ≤
          C * (1 + Real.log (B / (E.gaussMass c r).toReal)) ^ (8 / 5 : ℝ) := by
  obtain ⟨C₀, hC₀, κ, hκ, hsplit⟩ := countBound_split hmom hρa
  obtain ⟨C', hC', hlog⟩ :=
    count_log_bound_uniform C₀ κ (5 / 4) hC₀ hκ (by norm_num) (by norm_num)
  refine ⟨C', hC', fun l hl E c r hr B hMB hB => ?_⟩
  have hM : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  have hq : ∀ K : ℝ, 0 ≤ K →
      (∫ x in ball (0 : Phys) ρ, gaussKernel r x * E.chartCount c a (c + x)) /
          (E.gaussMass c r).toReal ≤
        C₀ * (1 + K) ^ 2 +
          (C₀ / (E.gaussMass c r).toReal) * Real.exp (-κ * K ^ (5 / 4 : ℝ)) := by
    intro K hK
    rw [div_le_iff₀ hM]
    refine (hsplit l hl E c r hr K hK).2.trans (le_of_eq ?_)
    rw [add_mul, mul_right_comm (C₀ / _), div_mul_cancel₀ _ hM.ne']
  have h := hlog _ _ B hM hMB hB hq
  rwa [show (2 : ℝ) / (5 / 4) = 8 / 5 by norm_num] at h

/-- **(9), multiplied form.** `Q_E(r) ≤ C (1 + log (B / M_E(r)))^{8/5} M_E(r)` for every
`B ≥ max 1 M_E(r)`, with one constant `C`. -/
theorem countBound_log_mul {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) {a ρ : ℝ}
    (hρa : ρ ≤ 2 * a) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys) (r : ℝ), 0 < r →
      ∀ B : ℝ, (E.gaussMass c r).toReal ≤ B → 1 ≤ B →
        ∫ x in ball (0 : Phys) ρ, gaussKernel r x * E.chartCount c a (c + x) ≤
          C * (1 + Real.log (B / (E.gaussMass c r).toReal)) ^ (8 / 5 : ℝ) *
            (E.gaussMass c r).toReal := by
  obtain ⟨C, hC, h⟩ := countBound_log hmom hρa
  refine ⟨C, hC, fun l hl E c r hr B hMB hB => ?_⟩
  have hM : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  exact (div_le_iff₀ hM).mp (h l hl E c r hr B hMB hB)

/-! ## Upper bounds of the Gaussian mass -/

/-- **Gaussian mass below a lattice constant.** For `0 < r ≤ s`,
`M_E(r) ≤ primitiveGaussConst Λ s · q`, for every supercell size and ground ensemble (no
premise): the column density has mass `q` on every primitive tile. -/
theorem countBound_mass_le_primitive {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    (E.gaussMass c r).toReal ≤ primitiveGaussConst Λ s * M.q := by
  have hs : 0 < s := hr.trans_le hrs
  have hF : Measurable fun x => ‖E.column x‖ₑ ^ 2 := E.column_stronglyMeasurable.eNorm.pow_const 2
  have h := lintegral_gauss_lift_tile_le Λ l hl hF E.primitiveInvariant_density c hs
  rw [E.density_tile_mass] at h
  have h' : E.gaussMass c r ≤ ENNReal.ofReal (primitiveGaussConst Λ s * M.q) := by
    rw [ENNReal.ofReal_mul (primitiveGaussConst_nonneg Λ s)]
    exact (E.gaussMass_mono c hr hrs).trans h
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (primitiveGaussConst_nonneg Λ s) (Nat.cast_nonneg _)) h'

/-- The Gaussian integral `∫ k_r = (2π)^{3/2} r³`. -/
theorem countBound_integral_gaussKernel {r : ℝ} (hr : 0 < r) :
    ∫ x : Phys, gaussKernel r x = (2 * Real.pi) ^ (3 / 2 : ℝ) * r ^ 3 := by
  have hb : 0 < 1 / (2 * r ^ 2) := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Phys) hb
  have hd : Module.finrank ℝ Phys = 3 := by simp
  have hfun : (fun x : Phys => gaussKernel r x) =
      fun x => Real.exp (-(1 / (2 * r ^ 2)) * ‖x‖ ^ 2) := by
    funext x
    unfold gaussKernel
    congr 1
    ring
  have h1 : Real.pi / (1 / (2 * r ^ 2)) = (2 * Real.pi) * r ^ 2 := by
    field_simp
  rw [hfun, h, hd, h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr.le]
  norm_num

/-- **Gaussian mass below `B (2π)^{3/2} r³`** (density ceiling). Under the uniform `H²` bound
there are `B ≥ 0` and `L₀` with `M_E(r) ≤ B (2π)^{3/2} r³` for every size `l ≥ L₀`, every ground
ensemble, every centre and every `r > 0`. `B` is the density ceiling of `density_ceiling`. -/
theorem countBound_mass_le_cube {M : NeutralMotif Λ} (hH : GroundUniformH2 M) :
    ∃ B ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (c : Phys) (r : ℝ), 0 < r →
        (E.gaussMass c r).toReal ≤ B * (2 * Real.pi) ^ (3 / 2 : ℝ) * r ^ 3 := by
  obtain ⟨B, hB, L₀, hceil⟩ := density_ceiling_bounds hH
  refine ⟨B, hB, L₀, fun l hl hL E c r hr => ?_⟩
  obtain ⟨u, hu⟩ := E.exists_isDensity
  rw [gaussMass_eq_density E u hu c r hr, densityGaussMass]
  have hgk := countBound_integral_gaussKernel hr
  have hint_k : Integrable (gaussKernel r) :=
    Integrable.of_integral_ne_zero (by rw [hgk]; positivity)
  calc ∫ x : Phys, gaussKernel r x * u (greenProjection Λ (c + x))
      ≤ ∫ x : Phys, gaussKernel r x * B :=
        integral_mono (integrable_gaussKernel_mul_density hu.1 c hr) (hint_k.mul_const B)
          fun x => mul_le_mul_of_nonneg_left (hceil l hl hL E u hu _).2 (gaussKernel_pos r x).le
    _ = B * (2 * Real.pi) ^ (3 / 2 : ℝ) * r ^ 3 := by
        rw [integral_mul_const, hgk]
        ring

/-! ## The count on a small ball (the form of (F4)) -/

/-- **The logarithm under a polynomial mass lower bound.**
`(1 + log (B / M))^{8/5} ≤ (1 + |log (B / m)| + κ)^{8/5} (1 + |log t|)^{8/5}` whenever
`m t^κ ≤ M ≤ B` with `m, t, B > 0` and `κ ≥ 0`. -/
theorem countBound_log_le {B Mt m κ t : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) (ht : 0 < t)
    (hB : 0 < B) (hlow : m * t ^ κ ≤ Mt) (hMB : Mt ≤ B) :
    (1 + Real.log (B / Mt)) ^ (8 / 5 : ℝ) ≤
      (1 + |Real.log (B / m)| + κ) ^ (8 / 5 : ℝ) * (1 + |Real.log t|) ^ (8 / 5 : ℝ) := by
  have htk : 0 < t ^ κ := Real.rpow_pos_of_pos ht κ
  have hmt : 0 < m * t ^ κ := mul_pos hm htk
  have hM : 0 < Mt := hmt.trans_le hlow
  have hlog0 : 0 ≤ Real.log (B / Mt) := Real.log_nonneg ((one_le_div hM).mpr hMB)
  have hlog1 : Real.log (B / Mt) ≤ Real.log (B / (m * t ^ κ)) :=
    Real.log_le_log (div_pos hB hM) (div_le_div_of_nonneg_left hB.le hmt hlow)
  have hlog2 : Real.log (B / (m * t ^ κ)) = Real.log (B / m) - κ * Real.log t := by
    rw [← div_div, Real.log_div (div_pos hB hm).ne' htk.ne', Real.log_rpow ht]
  have habs1 := le_abs_self (Real.log (B / m))
  have habs2 : -(κ * Real.log t) ≤ κ * |Real.log t| := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hκ
  have hL : 0 ≤ |Real.log (B / m)| := abs_nonneg _
  have hlt : 0 ≤ |Real.log t| := abs_nonneg _
  have hkey : 1 + Real.log (B / Mt) ≤ (1 + |Real.log (B / m)| + κ) * (1 + |Real.log t|) := by
    nlinarith [mul_nonneg hL hlt, mul_nonneg hκ hlt]
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by linarith) hkey (by norm_num)

/-- **The Gaussian count average under a polynomial mass lower bound** (with
`M(t) ≥ m t^κ`). From the ground count moment, for every ball radius `ρ ≤ 2a`, radius bound
`r₀` and mass lower bound `m t^κ` (`m > 0`, `κ ≥ 0`) there is `C ≥ 0` such that for every
supercell size, ground ensemble and centre, and every `t ∈ (0, r₀]` with `m t^κ ≤ M_E(t)`,
`Q_E(t) = ∫_{B_ρ(0)} k_t(x) C(c + x) dx ≤ C (1 + |log t|)^{8/5} M_E(t)`. The ceiling used in (9)
is `B = max 1 (primitiveGaussConst Λ r₀ · q)` (`countBound_mass_le_primitive`). -/
theorem countBound_gauss_log {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) {a ρ : ℝ}
    (hρa : ρ ≤ 2 * a) (r₀ : ℝ) {m κ : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys) (t : ℝ),
      0 < t → t ≤ r₀ → m * t ^ κ ≤ (E.gaussMass c t).toReal →
      ∫ x in ball (0 : Phys) ρ, gaussKernel t x * E.chartCount c a (c + x) ≤
        C * (1 + |Real.log t|) ^ (8 / 5 : ℝ) * (E.gaussMass c t).toReal := by
  obtain ⟨C₁, hC₁, hlog⟩ := countBound_log_mul hmom hρa
  set B : ℝ := max 1 (primitiveGaussConst Λ r₀ * M.q) with hB_def
  have hB1 : 1 ≤ B := le_max_left _ _
  refine ⟨C₁ * (1 + |Real.log (B / m)| + κ) ^ (8 / 5 : ℝ), by positivity, ?_⟩
  intro l hl E c t ht htr hlow
  have hMB : (E.gaussMass c t).toReal ≤ B :=
    (countBound_mass_le_primitive E c ht htr).trans (le_max_right _ _)
  have hM0 : 0 ≤ (E.gaussMass c t).toReal := ENNReal.toReal_nonneg
  have hlogle := countBound_log_le hm hκ ht (by linarith) hlow hMB
  calc ∫ x in ball (0 : Phys) ρ, gaussKernel t x * E.chartCount c a (c + x)
      ≤ C₁ * (1 + Real.log (B / (E.gaussMass c t).toReal)) ^ (8 / 5 : ℝ) *
          (E.gaussMass c t).toReal := hlog l hl E c t ht B hMB hB1
    _ ≤ C₁ * ((1 + |Real.log (B / m)| + κ) ^ (8 / 5 : ℝ) * (1 + |Real.log t|) ^ (8 / 5 : ℝ)) *
          (E.gaussMass c t).toReal :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogle hC₁) hM0
    _ = _ := by ring

/-- **The count claim in the form of (F4)** (the count claim follows directly
from `k_r ≥ exp(-A²/2)` on `B_{Ar}` and (9)). From the ground count moment, for every ball
radius `ρ ≤ 2a`, radius bound `r₀`, aperture `A` and mass lower bound `m t^κ` (`m > 0`,
`κ ≥ 0`) there is `C ≥ 0` such that for every supercell size, ground ensemble and centre, and
every `t ∈ (0, r₀]` with `A t ≤ ρ` and `m t^κ ≤ M_E(t)`, the count density is integrable on
`B_{At}(0)` (shifted to `c`) and `∫_{B_{At}(0)} C(c + x) dx ≤ C (1 + |log t|)^{8/5} M_E(t)`. -/
theorem countBound_ball {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) {a ρ : ℝ}
    (hρa : ρ ≤ 2 * a) (r₀ : ℝ) {A m κ : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) :
    ∃ C ≥ (0 : ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys) (t : ℝ),
      0 < t → t ≤ r₀ → A * t ≤ ρ → m * t ^ κ ≤ (E.gaussMass c t).toReal →
      IntegrableOn (fun x => E.chartCount c a (c + x)) (ball (0 : Phys) (A * t)) ∧
      ∫ x in ball (0 : Phys) (A * t), E.chartCount c a (c + x) ≤
        C * (1 + |Real.log t|) ^ (8 / 5 : ℝ) * (E.gaussMass c t).toReal := by
  obtain ⟨C₀, -, κ₀, -, hsplit⟩ := countBound_split hmom hρa
  obtain ⟨C₁, hC₁, hgauss⟩ := countBound_gauss_log hmom hρa r₀ hm hκ
  refine ⟨Real.exp (A ^ 2 / 2) * C₁, by positivity, ?_⟩
  intro l hl E c t ht htr hAt hlow
  have hint : IntegrableOn (fun x => gaussKernel t x * E.chartCount c a (c + x))
      (ball (0 : Phys) ρ) := (hsplit l hl E c t ht 0 le_rfl).1
  have hsub : ball (0 : Phys) (A * t) ⊆ ball (0 : Phys) ρ := ball_subset_ball hAt
  have hcc0 (x : Phys) : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
  have hk (x : Phys) (hx : x ∈ ball (0 : Phys) (A * t)) :
      E.chartCount c a (c + x) ≤
        Real.exp (A ^ 2 / 2) * (gaussKernel t x * E.chartCount c a (c + x)) := by
    have hxn : ‖x‖ < A * t := by simpa using hx
    have h2 : ‖x‖ ^ 2 / (2 * t ^ 2) ≤ A ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : ‖x‖ ^ 2 ≤ (A * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn.le 2
      nlinarith
    have hk1 : 1 ≤ Real.exp (A ^ 2 / 2) * gaussKernel t x := by
      rw [gaussKernel, ← Real.exp_add, Real.one_le_exp_iff, neg_div]
      linarith
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hcc0 x) hk1
  have hint' : IntegrableOn (fun x => E.chartCount c a (c + x)) (ball (0 : Phys) (A * t)) := by
    refine Integrable.mono' ((hint.mono_set hsub).const_mul (Real.exp (A ^ 2 / 2))) ?_ ?_
    · exact ((E.aemeasurable_chartCount c a).comp_quasiMeasurePreserving
        (measurePreserving_add_left volume c).quasiMeasurePreserving).aestronglyMeasurable.restrict
    · refine (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx => ?_)
      rw [Real.norm_of_nonneg (hcc0 x)]
      exact hk x hx
  refine ⟨hint', ?_⟩
  calc ∫ x in ball (0 : Phys) (A * t), E.chartCount c a (c + x)
      ≤ ∫ x in ball (0 : Phys) (A * t),
          Real.exp (A ^ 2 / 2) * (gaussKernel t x * E.chartCount c a (c + x)) :=
        setIntegral_mono_on hint' ((hint.mono_set hsub).const_mul _) measurableSet_ball hk
    _ = Real.exp (A ^ 2 / 2) *
          ∫ x in ball (0 : Phys) (A * t), gaussKernel t x * E.chartCount c a (c + x) :=
        integral_const_mul _ _
    _ ≤ Real.exp (A ^ 2 / 2) *
          ∫ x in ball (0 : Phys) ρ, gaussKernel t x * E.chartCount c a (c + x) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hint
          (ae_of_all _ fun x => mul_nonneg (gaussKernel_pos t x).le (hcc0 x))
          (Eventually.of_forall hsub)) (Real.exp_pos _).le
    _ ≤ Real.exp (A ^ 2 / 2) * (C₁ * (1 + |Real.log t|) ^ (8 / 5 : ℝ) *
          (E.gaussMass c t).toReal) :=
        mul_le_mul_of_nonneg_left (hgauss l hl E c t ht htr hlow) (Real.exp_pos _).le
    _ = _ := by ring

/-! ## Along a ground sequence -/

section Sequence

variable {M : NeutralMotif Λ}

/-- (9) along a ground sequence: one constant for every index, centre, radius and every
`B ≥ max 1 M_j(r)`. -/
theorem GroundSequence.countBound_log (hmom : GroundCountExpMoment M) (G : GroundSequence M)
    {a ρ : ℝ} (hρa : ρ ≤ 2 * a) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (c : Phys) (r : ℝ), 0 < r → ∀ B : ℝ, G.mass c j r ≤ B → 1 ≤ B →
      (∫ x in ball (0 : Phys) ρ, gaussKernel r x * (G.ensemble j).chartCount c a (c + x)) /
          G.mass c j r ≤
        C * (1 + Real.log (B / G.mass c j r)) ^ (8 / 5 : ℝ) := by
  obtain ⟨C, hC, h⟩ := ThermalCrystals.Ground.countBound_log hmom hρa
  exact ⟨C, hC, fun j c r hr B hMB hB => h _ _ (G.ensemble j) c r hr B hMB hB⟩

/-- The Gaussian mass along a ground sequence is eventually at most `B (2π)^{3/2} r³`, with the
density ceiling `B`. -/
theorem GroundSequence.countBound_mass_le_cube (G : GroundSequence M) (hH : GroundUniformH2 M) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ (c : Phys) (r : ℝ), 0 < r →
      G.mass c j r ≤ B * (2 * Real.pi) ^ (3 / 2 : ℝ) * r ^ 3 := by
  obtain ⟨B, hB, L₀, h⟩ := ThermalCrystals.Ground.countBound_mass_le_cube hH
  exact ⟨B, hB, (G.size_tendsto.eventually_ge_atTop L₀).mono fun j hj c r hr =>
    h _ _ hj (G.ensemble j) c r hr⟩

/-- **The Gaussian count average along a ground sequence, from a polynomial mass lower
bound.** If eventually `m t^κ ≤ M_j(t)` for `t ∈ (0, r₀]`, then there is `C ≥ 0` with,
eventually, `Q_j(t) = ∫_{B_ρ(0)} k_t(x) C_j(c + x) dx ≤ C (1 + |log t|)^{8/5} M_j(t)` for
`t ∈ (0, r₀]`. -/
theorem GroundSequence.countBound_gauss_log (hmom : GroundCountExpMoment M) (G : GroundSequence M)
    (c : Phys) {a ρ r₀ m κ : ℝ} (hρa : ρ ≤ 2 * a) (hm : 0 < m) (hκ : 0 ≤ κ)
    (hlow : ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ → m * t ^ κ ≤ G.mass c j t) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ →
      ∫ x in ball (0 : Phys) ρ, gaussKernel t x * (G.ensemble j).chartCount c a (c + x) ≤
        C * (1 + |Real.log t|) ^ (8 / 5 : ℝ) * G.mass c j t := by
  obtain ⟨C, hC, h⟩ := ThermalCrystals.Ground.countBound_gauss_log hmom hρa r₀ hm hκ
  exact ⟨C, hC, hlow.mono fun j hj t ht htr => h _ _ (G.ensemble j) c t ht htr (hj t ht htr)⟩

/-- **(F4) along a ground sequence, from a polynomial mass lower bound.** If eventually
`m t^κ ≤ M_j(t)` for `t ∈ (0, r₀]` (the third conclusion of the frequency ceiling (F1), with
`κ = 3 + 2 N_*`), then for every aperture `A > 0` there are `C ≥ 0` and `r₁ > 0` with, eventually,
`∫_{B_{At}(0)} C_j(c + x) dx ≤ C (1 + |log t|)^{8/5} M_j(t)` for `t ∈ (0, r₁]`. This is the
conclusion of `count_ball_statement`. -/
theorem GroundSequence.countBound_ball (hmom : GroundCountExpMoment M) (G : GroundSequence M)
    (c : Phys) {a A r₀ m κ : ℝ} (ha : 0 < a) (hA : 0 < A) (hr₀ : 0 < r₀) (hm : 0 < m)
    (hκ : 0 ≤ κ) (hlow : ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ → m * t ^ κ ≤ G.mass c j t) :
    ∃ C ≥ (0 : ℝ), ∃ r₁ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ →
      ∫ x in ball (0 : Phys) (A * t), (G.ensemble j).chartCount c a (c + x) ≤
        C * (1 + |Real.log t|) ^ (8 / 5 : ℝ) * G.mass c j t := by
  obtain ⟨C, hC, h⟩ := ThermalCrystals.Ground.countBound_ball (A := A) hmom (le_refl (2 * a)) r₀ hm hκ
  refine ⟨C, hC, min r₀ (2 * a / A), lt_min hr₀ (by positivity),
    hlow.mono fun j hj t ht htr => ?_⟩
  have ht₀ : t ≤ r₀ := htr.trans (min_le_left _ _)
  have hAt : A * t ≤ 2 * a := by
    have h' := htr.trans (min_le_right _ _)
    rw [le_div_iff₀ hA] at h'
    linarith
  exact (h _ _ (G.ensemble j) c t ht ht₀ hAt (hj t ht ht₀)).2

end Sequence

end ThermalCrystals.Ground
