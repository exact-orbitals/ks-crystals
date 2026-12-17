import ThermalCrystals.Ground.SmearDipoleKernel
import ThermalCrystals.Ground.PairHardy
import ThermalCrystals.Ground.GaussianMass
import ThermalCrystals.SharedCountCalibratedGradientEmbedding
import ThermalCrystals.SharedCountClassicalInputs

/-!
# Pair exchange for a radial weight (Prop X)

Proposition X: for a nonnegative chart weight `ω` that is nonincreasing in `‖x‖` and
vanishes outside the ball of radius `R`,

  `∫ ω(x) 𝒫(x) dx ≥ 0`,   `𝒫(x) = ⟨F(x), Σ_k 1_{d_k < ρ} (1/d_k - x·(x - y_k)/d_k³) F(x)⟩`,

and the integrand is integrable (`pair_exchange`). Here `F(x)` is the tagged column at the torus
point of the chart point `x` about the centre `c`, and `d_k` is the distance from the tag to the
nearest image of spectator `k`. The chart condition is `2 (ρ + R) ≤ greenInjectivityRadius S`.

* Definitions `dipolePairWeight`, `dipolePairForm`,
  `GroundCell.dipolePairDensity`.
* `abs_dipolePole_le`: `|dipolePole ρ x w| ≤ (1 + ‖x‖)(1 + 1/‖w‖²)` for `‖w‖ < ρ` and `0`
  otherwise, the hypothesis of `pair_hardy_of_abs_le`.
* `measurable_of_norm_antitone`: a weight that is nonincreasing in the norm is Borel (it is an
  antitone function of the norm), so `pair_exchange` needs no measurability hypothesis.
* `pair_exchange_gauss_cutoff`: the weight `gaussKernel r x * χ₀ ((a/24)⁻¹ • x)` of `frequency_derivative_lower`.

Route. A measurable chart `L` inverts the projection on the closed ball of radius `ρ + R` about
`c` (`BlobBudget.windowGate_lift`), and a second chart `L₀` on the closed ball of radius `ρ` about
`0` describes the periodized pole. The chart weight becomes the cell function
`chartWeight t = 1_V(t) wt(L t - c)` and the pair function on the cell is
`pairFun t s = chartWeight t · greenPeriodize S (dipolePole ρ (L t - c)) (t - s)`. Since the
projection carries the volume of the chart ball to the cell measure on its image
(`map_greenProjection_closedBall`), `∫ wt 𝒫` is the cell integral of the pair function against the
column density. The column law of `PairHardy.lean`, applied to the positive and negative parts
(both finite by pair Hardy), turns it into `N Σ_k ∫ pairFun(x_tag, x_k) dP_Γ`. Exchanging the tag
with spectator `k` (`GroundCell.lintegral_configurationLaw_perm`) gives
`2 ∫ pairFun(x_tag, x_k) = ∫ (pairFun(x_tag, x_k) + pairFun(x_k, x_tag))`. Pointwise, both particles
lie in the chart about `c`, the spectator's chart coordinate is `x - w` with `w` the short image of
the pair difference, and
`ω(x)(1/d - x·w/d³) + ω(x - w)(1/d + (x - w)·w/d³) = (ω(x) d² + (ω(x - w) - ω(x)) x·w)/d³ ≥ 0`
by `2 x·w = |x|² - |x - w|² + d²` and the monotonicity of `ω`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology Function
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-! ## The dipole pair weight, form and density -/

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The dipole pair weight `Σ_k 1_{d_k < ρ} (1/d_k - x·(x - y_k)/d_k³)` with the tag at `z` and
chart coordinate `x`. -/
def dipolePairWeight (S : Lattice) {n : ℕ} (ρ : ℝ) (x : Phys) (z : Cell)
    (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ k, greenPeriodize S (dipolePole ρ x) (z - (q k).1)

/-- The dipole pair form `⟨v, Σ_k 1_{d_k<ρ}(1/d_k - x·(x - y_k)/d_k³) v⟩`. -/
def dipolePairForm (S : Lattice) {n : ℕ} (ρ : ℝ) (x : Phys) (z : Cell)
    (v : ColumnSpace S n) : ℝ :=
  ∫ p, dipolePairWeight S ρ x z p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n

/-- `𝒫(x)` of (R′) at the chart point `x` about the centre `c`. -/
def GroundCell.dipolePairDensity (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) (x : Phys) : ℝ :=
  dipolePairForm (Λ.supercell l hl) ρ x (greenProjection (Λ.supercell l hl) (c + x))
    (E.column (greenProjection (Λ.supercell l hl) (c + x)))

end Cell

/-! ## Radial weights -/

/-- A real weight on `Phys` that is nonincreasing in the norm is Borel measurable: it is an
antitone function of the norm. -/
theorem measurable_of_norm_antitone {wt : Phys → ℝ}
    (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → wt y ≤ wt x) : Measurable wt := by
  let e : Phys := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hnorm : ∀ r : ℝ, ‖max r 0 • e‖ = max r 0 := fun r => by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (le_max_right r 0)]
  have hφ : Antitone fun r : ℝ => wt (max r 0 • e) := fun r s hrs =>
    hanti _ _ (by rw [hnorm, hnorm]; exact max_le_max hrs le_rfl)
  have hwt : wt = (fun r : ℝ => wt (max r 0 • e)) ∘ norm := by
    funext x
    have hx : ‖max ‖x‖ 0 • e‖ = ‖x‖ := by rw [hnorm, max_eq_left (norm_nonneg x)]
    exact le_antisymm (hanti _ _ hx.le) (hanti _ _ hx.ge)
  rw [hwt]
  exact hφ.measurable.comp measurable_norm

/-! ## The pole -/

/-- The pole vanishes on and outside the sphere of radius `ρ`. -/
theorem dipolePole_eq_zero {ρ : ℝ} (x : Phys) {w : Phys} (hw : ρ ≤ ‖w‖) :
    dipolePole ρ x w = 0 := by
  unfold dipolePole
  simp [not_lt.mpr hw]

/-- The pole is jointly measurable in the chart point and the pair difference. -/
theorem measurable_dipolePole (ρ : ℝ) :
    Measurable fun xw : Phys × Phys => dipolePole ρ xw.1 xw.2 := by
  have h : (fun xw : Phys × Phys => dipolePole ρ xw.1 xw.2) = fun xw : Phys × Phys =>
      if ‖xw.2‖ < ρ then 1 / ‖xw.2‖ - ⟪xw.1, xw.2⟫_ℝ / ‖xw.2‖ ^ 3 else 0 := by
    funext xw
    rfl
  rw [h]
  refine Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_snd) measurable_const)
    ?_ measurable_const
  exact (measurable_const.div (measurable_norm.comp measurable_snd)).sub
    ((measurable_fst.inner measurable_snd).div ((measurable_norm.comp measurable_snd).pow_const 3))

/-- The pole at a fixed chart point is measurable. -/
theorem measurable_dipolePole_apply (ρ : ℝ) (x : Phys) : Measurable (dipolePole ρ x) := by
  have h := (measurable_dipolePole ρ).comp
    ((measurable_const : Measurable fun _ : Phys => x).prodMk measurable_id)
  exact h

/-- **Domination of the pole**, in the form `pair_hardy_of_abs_le` takes:
`|dipolePole ρ x w| ≤ (1 + ‖x‖)(1 + 1/‖w‖²)` for `‖w‖ < ρ`, and `0` otherwise. -/
theorem abs_dipolePole_le (ρ : ℝ) (x w : Phys) :
    |dipolePole ρ x w| ≤ if ‖w‖ < ρ then (1 + ‖x‖) * (1 + 1 / ‖w‖ ^ 2) else 0 := by
  unfold dipolePole
  split_ifs with hw
  · rcases eq_or_ne w 0 with rfl | hw0
    · have h0 : |1 / ‖(0 : Phys)‖ - ⟪x, (0 : Phys)⟫_ℝ / ‖(0 : Phys)‖ ^ 3| = 0 := by simp
      rw [h0]
      positivity
    · have hd : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : |⟪x, w⟫_ℝ / ‖w‖ ^ 3| ≤ ‖x‖ * (1 / ‖w‖ ^ 2) := by
        rw [abs_div, abs_of_pos (pow_pos hd 3), div_le_iff₀ (pow_pos hd 3)]
        calc |⟪x, w⟫_ℝ| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
          _ = ‖x‖ * (1 / ‖w‖ ^ 2) * ‖w‖ ^ 3 := by field_simp
      have h2 : 1 / ‖w‖ ≤ 1 + 1 / ‖w‖ ^ 2 := by
        have hu : 0 ≤ 1 / ‖w‖ := by positivity
        rw [show 1 / ‖w‖ ^ 2 = (1 / ‖w‖) ^ 2 by rw [div_pow, one_pow]]
        nlinarith [sq_nonneg (1 / ‖w‖ - 1)]
      have h3 : 0 ≤ 1 / ‖w‖ ^ 2 := by positivity
      calc |1 / ‖w‖ - ⟪x, w⟫_ℝ / ‖w‖ ^ 3|
          ≤ |1 / ‖w‖| + |⟪x, w⟫_ℝ / ‖w‖ ^ 3| := by
            have h := abs_add_le (1 / ‖w‖) (-(⟪x, w⟫_ℝ / ‖w‖ ^ 3))
            rwa [abs_neg, ← sub_eq_add_neg] at h
        _ ≤ (1 + 1 / ‖w‖ ^ 2) + ‖x‖ * (1 / ‖w‖ ^ 2) := by
            rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ‖w‖)]
            exact add_le_add h2 h1
        _ ≤ (1 + ‖x‖) * (1 + 1 / ‖w‖ ^ 2) := by nlinarith [norm_nonneg x]
  · simp

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

end Cell

/-! ## Charts and the pair function on the cell -/

private theorem pairProj_sub (S : Lattice) (x y : Phys) :
    greenProjection S (x - y) = greenProjection S x - greenProjection S y := by
  funext i
  simp only [greenProjection, Lattice.lift, id, Pi.sub_apply]
  rw [← AddCircle.coe_sub]
  congr 1
  simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, mul_sub]

private theorem pairProj_neg (S : Lattice) (w : Phys) :
    greenProjection S (-w) = -greenProjection S w := by
  have h0 : greenProjection S 0 = 0 := by simpa using pairProj_sub S 0 0
  rw [← zero_sub, pairProj_sub, h0, zero_sub]

/-- The periodization of a kernel that vanishes outside the ball of radius `r` is read off a chart
`L₀` of that ball. -/
private theorem greenPeriodize_eq_indicator (S : Lattice) {r : ℝ} {L₀ : Cell → Phys}
    (left : ∀ w ∈ closedBall (0 : Phys) r, L₀ (greenProjection S w) = w)
    {f : Phys → ℝ} (hf : ∀ w, r ≤ ‖w‖ → f w = 0) (θ : Cell) :
    greenPeriodize S f θ =
      (greenProjection S '' closedBall 0 r).indicator (fun t => f (L₀ t)) θ := by
  rw [greenPeriodize_eq_periodizedSmear]
  refine chart_periodized S L₀ left ?_ θ
  refine closure_minimal (fun w hw => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hw (hf w (not_le.mp h).le)

/-- The two charts of the exchange: `L` inverts the projection on the closed ball of radius `r`
about `c`, and `L₀` on the closed ball of radius `ρ` about `0`. -/
private structure PairChart (S : Lattice) (c : Phys) (r ρ : ℝ) (L L₀ : Cell → Phys) : Prop where
  measurable : Measurable L
  measurable₀ : Measurable L₀
  measurableSet : MeasurableSet (greenProjection S '' closedBall c r)
  measurableSet₀ : MeasurableSet (greenProjection S '' closedBall (0 : Phys) ρ)
  left : ∀ y ∈ closedBall c r, L (greenProjection S y) = y
  right : ∀ θ ∈ greenProjection S '' closedBall c r,
    greenProjection S (L θ) = θ ∧ L θ ∈ closedBall c r
  left₀ : ∀ w ∈ closedBall (0 : Phys) ρ, L₀ (greenProjection S w) = w

/-- The hypotheses on the weight. -/
private structure RadialWeight (wt : Phys → ℝ) (R : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ wt x
  anti : ∀ x y, ‖x‖ ≤ ‖y‖ → wt y ≤ wt x
  zero : ∀ x, R ≤ ‖x‖ → wt x = 0

/-- The chart weight on the cell: `wt (L t - c)` on the image of the chart ball, `0` off it. -/
private def chartWeight (S : Lattice) (c : Phys) (r : ℝ) (L : Cell → Phys) (wt : Phys → ℝ) :
    Cell → ℝ :=
  (greenProjection S '' closedBall c r).indicator fun t => wt (L t - c)

/-- The pair function on the cell: the weighted periodized pole with the tag at `t` and the
spectator at `s`. -/
private def pairFun (S : Lattice) (c : Phys) (r ρ : ℝ) (L : Cell → Phys) (wt : Phys → ℝ)
    (t s : Cell) : ℝ :=
  chartWeight S c r L wt t * greenPeriodize S (dipolePole ρ (L t - c)) (t - s)

/-- The majorant `1_{‖w‖ < ρ} (1 + r)(1 + 1/‖w‖²)` of the pole on the chart ball of radius `r`. -/
private def poleMajorant (ρ r : ℝ) (w : Phys) : ℝ :=
  if ‖w‖ < ρ then (1 + r) * (1 + 1 / ‖w‖ ^ 2) else 0

private theorem poleMajorant_eq_zero {ρ r : ℝ} {w : Phys} (hw : ρ ≤ ‖w‖) :
    poleMajorant ρ r w = 0 := by
  unfold poleMajorant
  simp [not_lt.mpr hw]

private theorem poleMajorant_nonneg {ρ r : ℝ} (hr : 0 ≤ r) (w : Phys) : 0 ≤ poleMajorant ρ r w := by
  unfold poleMajorant
  split_ifs
  · exact mul_nonneg (by linarith) (by positivity)
  · exact le_rfl

private theorem abs_poleMajorant_le (ρ : ℝ) {r : ℝ} (hr : 0 ≤ r) (w : Phys) :
    |poleMajorant ρ r w| ≤ if ‖w‖ < ρ then (1 + r) * (1 + 1 / ‖w‖ ^ 2) else 0 := by
  rw [abs_of_nonneg (poleMajorant_nonneg hr w)]
  exact le_rfl

section Pair

variable {S : Lattice} {c : Phys} {r ρ R : ℝ} {L L₀ : Cell → Phys} {wt : Phys → ℝ}

private theorem pairFun_eq (hc : PairChart S c r ρ L L₀) (t s : Cell) :
    pairFun S c r ρ L wt t s = chartWeight S c r L wt t *
      (greenProjection S '' closedBall 0 ρ).indicator
        (fun θ => dipolePole ρ (L t - c) (L₀ θ)) (t - s) := by
  rw [pairFun, greenPeriodize_eq_indicator S hc.left₀ (fun w hw => dipolePole_eq_zero _ hw)]

private theorem measurable_pairFun (hc : PairChart S c r ρ L L₀) (hwt : Measurable wt) :
    Measurable fun ts : Cell × Cell => pairFun S c r ρ L wt ts.1 ts.2 := by
  have hcw0 := (hwt.comp (hc.measurable.sub_const c)).indicator hc.measurableSet
  have hcw : Measurable (chartWeight S c r L wt) := hcw0
  have hsub : Measurable fun ts : Cell × Cell => ts.1 - ts.2 := by fun_prop
  have hset : MeasurableSet ((fun ts : Cell × Cell => ts.1 - ts.2) ⁻¹'
      (greenProjection S '' closedBall 0 ρ)) := hsub hc.measurableSet₀
  have harg : Measurable fun ts : Cell × Cell => (L ts.1 - c, L₀ (ts.1 - ts.2)) :=
    ((hc.measurable.comp measurable_fst).sub_const c).prodMk (hc.measurable₀.comp hsub)
  have hpole0 := (measurable_dipolePole ρ).comp harg
  have hpole : Measurable fun ts : Cell × Cell => dipolePole ρ (L ts.1 - c) (L₀ (ts.1 - ts.2)) :=
    hpole0
  have h : (fun ts : Cell × Cell => pairFun S c r ρ L wt ts.1 ts.2) = fun ts =>
      chartWeight S c r L wt ts.1 *
      ((fun ts : Cell × Cell => ts.1 - ts.2) ⁻¹' (greenProjection S '' closedBall 0 ρ)).indicator
        (fun ts => dipolePole ρ (L ts.1 - c) (L₀ (ts.1 - ts.2))) ts := by
    funext ts
    classical
    rw [pairFun_eq hc]
    simp only [indicator_apply, mem_preimage]
  rw [h]
  have h2 := (hcw.comp measurable_fst).mul (hpole.indicator hset)
  exact h2

/-- The pair function is dominated by `wt 0` times the periodized majorant. -/
private theorem abs_pairFun_le (hc : PairChart S c r ρ L L₀) (hr : 0 ≤ r) (hw : RadialWeight wt R)
    (t s : Cell) :
    |pairFun S c r ρ L wt t s| ≤ wt 0 * greenPeriodize S (poleMajorant ρ r) (t - s) := by
  rw [pairFun_eq hc, greenPeriodize_eq_indicator S hc.left₀ (fun w hw => poleMajorant_eq_zero hw),
    abs_mul]
  have hm0 : 0 ≤ (greenProjection S '' closedBall 0 ρ).indicator
      (fun θ => poleMajorant ρ r (L₀ θ)) (t - s) :=
    indicator_nonneg (fun θ _ => poleMajorant_nonneg hr _) _
  by_cases ht : t ∈ greenProjection S '' closedBall c r
  · have hxr : ‖L t - c‖ ≤ r := by
      have h := (hc.right t ht).2
      rwa [mem_closedBall, dist_eq_norm] at h
    have hwt : |chartWeight S c r L wt t| ≤ wt 0 := by
      simp only [chartWeight, indicator_of_mem ht]
      rw [abs_of_nonneg (hw.nonneg _)]
      exact hw.anti _ _ (by simp)
    refine mul_le_mul hwt ?_ (abs_nonneg _) (hw.nonneg 0)
    by_cases hθ : t - s ∈ greenProjection S '' closedBall 0 ρ
    · simp only [indicator_of_mem hθ]
      refine (abs_dipolePole_le ρ _ _).trans ?_
      unfold poleMajorant
      split_ifs
      · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact le_rfl
    · simp only [indicator_of_notMem hθ, abs_zero, le_refl]
  · simp only [chartWeight, indicator_of_notMem ht, abs_zero, zero_mul]
    exact mul_nonneg (hw.nonneg 0) hm0

end Pair

/-- **The pointwise exchange inequality.** For a nonnegative weight that is nonincreasing in the
norm, `ω(x) P(x, w) + ω(x - w) P(x - w, -w) ≥ 0`, where `P = dipolePole ρ`: the tag at chart point
`x`, the spectator at `x - w`, and the same pair seen from the spectator. -/
private theorem pole_pair_nonneg {wt : Phys → ℝ} (hw0 : ∀ x, 0 ≤ wt x)
    (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → wt y ≤ wt x) (ρ : ℝ) (x w : Phys) :
    0 ≤ wt x * dipolePole ρ x w + wt (x - w) * dipolePole ρ (x - w) (-w) := by
  unfold dipolePole
  rw [norm_neg]
  split_ifs with hw
  · rcases eq_or_ne w 0 with rfl | hw0'
    · simp
    · have hd : 0 < ‖w‖ := norm_pos_iff.mpr hw0'
      have hd' : ‖w‖ ≠ 0 := hd.ne'
      have hinner : ⟪x - w, -w⟫_ℝ = ‖w‖ ^ 2 - ⟪x, w⟫_ℝ := by
        rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
        ring
      have hp : ⟪x, w⟫_ℝ = (‖x‖ ^ 2 - ‖x - w‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
        rw [norm_sub_sq_real]
        ring
      have hprod : 0 ≤ (wt (x - w) - wt x) * (‖x‖ ^ 2 - ‖x - w‖ ^ 2) := by
        rcases le_total ‖x‖ ‖x - w‖ with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hanti _ _ h))
            (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))
        · exact mul_nonneg (sub_nonneg.mpr (hanti _ _ h))
            (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))
      have key : 0 ≤ wt x * ‖w‖ ^ 2 + (wt (x - w) - wt x) * ⟪x, w⟫_ℝ := by
        rw [hp]
        nlinarith [mul_nonneg (add_nonneg (hw0 x) (hw0 (x - w))) (sq_nonneg ‖w‖)]
      have heq : wt x * (1 / ‖w‖ - ⟪x, w⟫_ℝ / ‖w‖ ^ 3) +
          wt (x - w) * (1 / ‖w‖ - ⟪x - w, -w⟫_ℝ / ‖w‖ ^ 3) =
          (wt x * ‖w‖ ^ 2 + (wt (x - w) - wt x) * ⟪x, w⟫_ℝ) / ‖w‖ ^ 3 := by
        rw [hinner]
        field_simp
        ring
      rw [heq]
      exact div_nonneg key (by positivity)
  · simp

section Pair

variable {S : Lattice} {c : Phys} {r ρ R : ℝ} {L L₀ : Cell → Phys} {wt : Phys → ℝ}

private theorem pairFun_add_swap_nonneg_of (hc : PairChart S c r ρ L L₀) (hr : ρ + R ≤ r)
    (hw : RadialWeight wt R) {t s : Cell} (ht : chartWeight S c r L wt t ≠ 0) :
    0 ≤ pairFun S c r ρ L wt t s + pairFun S c r ρ L wt s t := by
  have htV : t ∈ greenProjection S '' closedBall c r := by
    by_contra h
    exact ht (indicator_of_notMem h _)
  have hxR : ‖L t - c‖ < R := by
    by_contra h
    apply ht
    simp only [chartWeight, indicator_of_mem htV]
    exact hw.zero _ (not_lt.mp h)
  have hproj_t : greenProjection S (L t) = t := (hc.right t htV).1
  rw [pairFun_eq hc, pairFun_eq hc]
  by_cases hθ : t - s ∈ greenProjection S '' closedBall 0 ρ
  · obtain ⟨w, hw0, hwproj⟩ := hθ
    have hwρ : ‖w‖ ≤ ρ := mem_closedBall_zero_iff.mp hw0
    have hmw : -w ∈ closedBall (0 : Phys) ρ := mem_closedBall_zero_iff.mpr (by rwa [norm_neg])
    have hst : greenProjection S (-w) = s - t := by rw [pairProj_neg, hwproj, neg_sub]
    have hy : L t - w ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, show L t - w - c = (L t - c) - w by abel]
      linarith [norm_sub_le (L t - c) w]
    have hproj_s : greenProjection S (L t - w) = s := by
      rw [pairProj_sub, hproj_t, hwproj, sub_sub_cancel]
    have hsV : s ∈ greenProjection S '' closedBall c r := ⟨_, hy, hproj_s⟩
    have hLs : L s = L t - w := by rw [← hproj_s]; exact hc.left _ hy
    have hm1 : t - s ∈ greenProjection S '' closedBall 0 ρ := ⟨w, hw0, hwproj⟩
    have hm2 : s - t ∈ greenProjection S '' closedBall 0 ρ := ⟨-w, hmw, hst⟩
    simp only [chartWeight, indicator_of_mem htV, indicator_of_mem hsV, indicator_of_mem hm1,
      indicator_of_mem hm2]
    rw [← hwproj, hc.left₀ w hw0, ← hst, hc.left₀ (-w) hmw, hLs,
      show L t - w - c = L t - c - w by abel]
    exact pole_pair_nonneg hw.nonneg hw.anti ρ (L t - c) w
  · have hθ' : s - t ∉ greenProjection S '' closedBall 0 ρ := by
      rintro ⟨w, hw0, hwproj⟩
      have hmw : -w ∈ closedBall (0 : Phys) ρ := by
        rw [mem_closedBall_zero_iff, norm_neg]
        exact mem_closedBall_zero_iff.mp hw0
      exact hθ ⟨-w, hmw, by rw [pairProj_neg, hwproj, neg_sub]⟩
    simp only [indicator_of_notMem hθ, indicator_of_notMem hθ', mul_zero, add_zero, le_refl]

/-- **The symmetrized pair function is nonnegative**: both particles lie in the chart about `c`
whenever the pair function is nonzero. -/
private theorem pairFun_add_swap_nonneg (hc : PairChart S c r ρ L L₀) (hr : ρ + R ≤ r)
    (hw : RadialWeight wt R) (t s : Cell) :
    0 ≤ pairFun S c r ρ L wt t s + pairFun S c r ρ L wt s t := by
  by_cases ht : chartWeight S c r L wt t = 0
  · by_cases hs : chartWeight S c r L wt s = 0
    · simp [pairFun, ht, hs]
    · rw [add_comm]
      exact pairFun_add_swap_nonneg_of hc hr hw hs
  · exact pairFun_add_swap_nonneg_of hc hr hw ht

end Pair

/-! ## The column law for signed functions and the exchange -/

section Ground

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem pairExchange_lintegral_ofReal (E : GroundCell M l hl)
    {g : Cell → (Fin (spectators M l) → Cell × Fin 2) → ℝ} (hg : Measurable (uncurry g)) :
    ∫⁻ zp : Cell × ColumnIndex (spectators M l),
        ENNReal.ofReal (g zp.1 zp.2.2.2 * ‖E.columnFun zp.1 zp.2‖ ^ 2)
        ∂((cellMeasure (Λ.supercell l hl)).prod
          (columnMeasure (Λ.supercell l hl) (spectators M l))) =
      ((M.q * l ^ 3 : ℕ) : ℝ≥0∞) * ∫⁻ c, ENNReal.ofReal (g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ))) ∂E.configurationLaw := by
  have harg : Measurable fun zp : Cell × ColumnIndex (spectators M l) => (zp.1, zp.2.2.2) := by
    fun_prop
  have hm0 := (ENNReal.measurable_ofReal.comp (hg.comp harg)).mul
    (E.columnFun_stronglyMeasurable.measurable.eNorm.pow_const 2)
  have hm : Measurable fun zp : Cell × ColumnIndex (spectators M l) =>
      ENNReal.ofReal (g zp.1 zp.2.2.2) * ‖E.columnFun zp.1 zp.2‖ₑ ^ 2 := hm0
  have hpt : ∀ zp : Cell × ColumnIndex (spectators M l),
      ENNReal.ofReal (g zp.1 zp.2.2.2 * ‖E.columnFun zp.1 zp.2‖ ^ 2) =
        ENNReal.ofReal (g zp.1 zp.2.2.2) * ‖E.columnFun zp.1 zp.2‖ₑ ^ 2 := fun zp => by
    rw [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [lintegral_congr hpt, lintegral_prod _ hm.aemeasurable]
  exact E.lintegral_columnFun_spectators (g := fun z q => ENNReal.ofReal (g z q))
    (ENNReal.measurable_ofReal.comp hg)

/-- **Column law for signed functions of the tag and the spectators**, on the entry function: if
the absolute double integral is finite, both sides are integrable and
`∫ g(z, q) ‖F(z) p‖² = N ∫ g(x_tag, spectators) dP_Γ`. -/
private theorem pairExchange_integral_columnFun (E : GroundCell M l hl)
    {g : Cell → (Fin (spectators M l) → Cell × Fin 2) → ℝ} (hg : Measurable (uncurry g))
    (hfin : ∫⁻ z, ∫⁻ p, ENNReal.ofReal |g z p.2.2| * ‖E.columnFun z p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) < ⊤) :
    Integrable (fun zp : Cell × ColumnIndex (spectators M l) =>
        g zp.1 zp.2.2.2 * ‖E.columnFun zp.1 zp.2‖ ^ 2)
      ((cellMeasure (Λ.supercell l hl)).prod (columnMeasure (Λ.supercell l hl) (spectators M l))) ∧
    Integrable (fun c => g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ))) E.configurationLaw ∧
    ∫ zp, g zp.1 zp.2.2.2 * ‖E.columnFun zp.1 zp.2‖ ^ 2
        ∂((cellMeasure (Λ.supercell l hl)).prod
          (columnMeasure (Λ.supercell l hl) (spectators M l))) =
      ((M.q * l ^ 3 : ℕ) : ℝ) * ∫ c, g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ)) ∂E.configurationLaw := by
  have harg : Measurable fun zp : Cell × ColumnIndex (spectators M l) => (zp.1, zp.2.2.2) := by
    fun_prop
  have hGm0 := (hg.comp harg).mul (E.columnFun_stronglyMeasurable.measurable.norm.pow_const 2)
  have hGm : Measurable fun zp : Cell × ColumnIndex (spectators M l) =>
      g zp.1 zp.2.2.2 * ‖E.columnFun zp.1 zp.2‖ ^ 2 := hGm0
  have hπ : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      ((c (tagSlot (particles_succ M hl))).1,
        fun k : Fin (spectators M l) => c (Fin.cast (particles_succ M hl).symm k.succ)) := by
    fun_prop
  have hPm0 := hg.comp hπ
  have hPm : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 =>
      g (c (tagSlot (particles_succ M hl))).1
        (fun k => c (Fin.cast (particles_succ M hl).symm k.succ)) := hPm0
  have habs := pairExchange_lintegral_ofReal E (g := fun z q => |g z q|)
    (continuous_abs.measurable.comp hg)
  have hGfin : ∫⁻ zp, ‖g zp.1 zp.2.2.2 * ‖E.columnFun zp.1 zp.2‖ ^ 2‖ₑ
      ∂((cellMeasure (Λ.supercell l hl)).prod (columnMeasure (Λ.supercell l hl) (spectators M l)))
        < ⊤ := by
    rw [lintegral_prod _ hGm.eNorm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun z => lintegral_congr fun p => ?_) hfin
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_pow, abs_norm,
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hGint : Integrable (fun zp : Cell × ColumnIndex (spectators M l) =>
      g zp.1 zp.2.2.2 * ‖E.columnFun zp.1 zp.2‖ ^ 2)
      ((cellMeasure (Λ.supercell l hl)).prod (columnMeasure (Λ.supercell l hl) (spectators M l))) :=
    ⟨hGm.aestronglyMeasurable, hGfin⟩
  have hN0 : ((M.q * l ^ 3 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [particles_succ M hl]; exact Nat.succ_ne_zero _)
  have hPfin : ∫⁻ c, ENNReal.ofReal |g (c (tagSlot (particles_succ M hl))).1
      (fun k => c (Fin.cast (particles_succ M hl).symm k.succ))| ∂E.configurationLaw < ⊤ := by
    refine ENNReal.lt_top_of_mul_ne_top_right ?_ hN0
    rw [← habs]
    refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun zp => ?_) hGfin)
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_pow, abs_norm]
  have hPint : Integrable (fun c => g (c (tagSlot (particles_succ M hl))).1
      (fun k => c (Fin.cast (particles_succ M hl).symm k.succ))) E.configurationLaw := by
    refine ⟨hPm.aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hPfin
  refine ⟨hGint, hPint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hGint,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hPint]
  have hpos := pairExchange_lintegral_ofReal E hg
  have hneg := pairExchange_lintegral_ofReal E (g := fun z q => -g z q) hg.neg
  simp only [neg_mul] at hneg
  rw [hpos, hneg, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  ring

/-- **Tag exchange.** For a pair function whose symmetrization is nonnegative, the ground average
of `Φ(x_i, x_j)` is nonnegative: the ground law is invariant under the transposition of `i` and
`j` (`GroundCell.lintegral_configurationLaw_perm`). -/
private theorem pairExchange_integral_nonneg (E : GroundCell M l hl) (i j : Fin (M.q * l ^ 3))
    {Φ : Cell → Cell → ℝ} (hΦ : Measurable fun ab : Cell × Cell => Φ ab.1 ab.2)
    (hint : Integrable (fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 => Φ (c i).1 (c j).1)
      E.configurationLaw)
    (hsym : ∀ a b, 0 ≤ Φ a b + Φ b a) :
    0 ≤ ∫ c, Φ (c i).1 (c j).1 ∂E.configurationLaw := by
  let σ : Equiv.Perm (Fin (M.q * l ^ 3)) := Equiv.swap i j
  let T : (Fin (M.q * l ^ 3) → Cell × Fin 2) → Fin (M.q * l ^ 3) → Cell × Fin 2 := fun c => c ∘ σ
  have hT : Measurable T := measurable_pi_iff.2 fun k => measurable_pi_apply (σ k)
  have hmap : Measure.map T E.configurationLaw = E.configurationLaw := by
    refine Measure.ext_of_lintegral _ fun G hG => ?_
    rw [lintegral_map hG hT]
    exact E.lintegral_configurationLaw_perm σ hG
  let f : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ := fun c => Φ (c i).1 (c j).1
  have harg : Measurable fun c : Fin (M.q * l ^ 3) → Cell × Fin 2 => ((c i).1, (c j).1) := by
    fun_prop
  have hfm0 := hΦ.comp harg
  have hfm : Measurable f := hfm0
  have hfT : ∀ c, f (T c) = Φ (c j).1 (c i).1 := fun c => by
    simp only [f, T, σ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hint' : Integrable (fun c => f (T c)) E.configurationLaw := by
    have h : Integrable f (Measure.map T E.configurationLaw) := by rw [hmap]; exact hint
    exact h.comp_measurable hT
  have heq : ∫ c, f c ∂E.configurationLaw = ∫ c, f (T c) ∂E.configurationLaw := by
    calc ∫ c, f c ∂E.configurationLaw = ∫ c, f c ∂(Measure.map T E.configurationLaw) := by
          rw [hmap]
      _ = ∫ c, f (T c) ∂E.configurationLaw :=
          integral_map hT.aemeasurable hfm.aestronglyMeasurable
  have h2 : 0 ≤ ∫ c, f c ∂E.configurationLaw + ∫ c, f (T c) ∂E.configurationLaw := by
    rw [← integral_add hint hint']
    exact integral_nonneg fun c => by rw [hfT]; exact hsym _ _
  change 0 ≤ ∫ c, f c ∂E.configurationLaw
  linarith

/-! ## The cell integral -/

variable {c : Phys} {r ρ R : ℝ} {L L₀ : Cell → Phys} {wt : Phys → ℝ}

/-- The cell density of the weighted pair: `∫ Σ_k pairFun(z, y_k) ‖F(z) p‖²`. -/
private def cellPairDensity (E : GroundCell M l hl) (c : Phys) (r ρ : ℝ) (L : Cell → Phys)
    (wt : Phys → ℝ) (z : Cell) : ℝ :=
  ∫ p, (∑ k, pairFun (Λ.supercell l hl) c r ρ L wt z (p.2.2 k).1) * ‖E.column z p‖ ^ 2
    ∂columnMeasure (Λ.supercell l hl) (spectators M l)

private theorem cellPairDensity_eq_zero (E : GroundCell M l hl) {z : Cell}
    (hz : z ∉ greenProjection (Λ.supercell l hl) '' closedBall c r) :
    cellPairDensity E c r ρ L wt z = 0 := by
  simp [cellPairDensity, pairFun, chartWeight, indicator_of_notMem hz]

/-- **The cell integral is integrable and nonnegative.** -/
private theorem cellPairDensity_integrable_nonneg (E : GroundCell M l hl)
    (hc : PairChart (Λ.supercell l hl) c r ρ L L₀) (hr0 : 0 ≤ r) (hr : ρ + R ≤ r)
    (hw : RadialWeight wt R) (hwm : Measurable wt) :
    Integrable (cellPairDensity E c r ρ L wt) (cellMeasure (Λ.supercell l hl)) ∧
      0 ≤ ∫ z, cellPairDensity E c r ρ L wt z ∂cellMeasure (Λ.supercell l hl) := by
  have hΦm := measurable_pairFun (wt := wt) hc hwm
  have hgm : ∀ k : Fin (spectators M l), Measurable (uncurry fun (z : Cell)
      (q : Fin (spectators M l) → Cell × Fin 2) =>
        pairFun (Λ.supercell l hl) c r ρ L wt z (q k).1) := by
    intro k
    have harg : Measurable fun zq : Cell × (Fin (spectators M l) → Cell × Fin 2) =>
        (zq.1, (zq.2 k).1) := by
      fun_prop
    have h := hΦm.comp harg
    exact h
  have hPH : ∫⁻ z, ∫⁻ p, ENNReal.ofReal (∑ k, |greenPeriodize (Λ.supercell l hl)
      (poleMajorant ρ r) (z - (p.2.2 k).1)|) * ‖E.columnFun z p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) < ⊤ := by
    refine lt_of_eq_of_lt ?_ (pair_hardy_of_abs_le E (abs_poleMajorant_le ρ hr0))
    refine lintegral_congr_ae ?_
    filter_upwards [E.ae_column_eq_columnFun] with z hz
    refine lintegral_congr_ae ?_
    filter_upwards [hz] with p hp
    rw [hp]
  have hfin : ∀ k : Fin (spectators M l), ∫⁻ z, ∫⁻ p,
      ENNReal.ofReal |pairFun (Λ.supercell l hl) c r ρ L wt z (p.2.2 k).1| *
        ‖E.columnFun z p‖ₑ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l) ∂cellMeasure (Λ.supercell l hl) < ⊤ := by
    intro k
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := wt 0)) hPH)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hw.nonneg 0)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    refine (abs_pairFun_le hc hr0 hw _ _).trans (mul_le_mul_of_nonneg_left ?_ (hw.nonneg 0))
    exact (le_abs_self _).trans (Finset.single_le_sum
      (f := fun k' => |greenPeriodize (Λ.supercell l hl) (poleMajorant ρ r) (z - (p.2.2 k').1)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hlaw := fun k => pairExchange_integral_columnFun E (hgm k) (hfin k)
  let H : Cell × ColumnIndex (spectators M l) → ℝ := fun zp =>
    ∑ k, pairFun (Λ.supercell l hl) c r ρ L wt zp.1 (zp.2.2.2 k).1 *
      ‖E.columnFun zp.1 zp.2‖ ^ 2
  have hH : Integrable H
      ((cellMeasure (Λ.supercell l hl)).prod (columnMeasure (Λ.supercell l hl) (spectators M l))) :=
    integrable_finsetSum _ fun k _ => (hlaw k).1
  have hae : (fun z => ∫ p, H (z, p) ∂columnMeasure (Λ.supercell l hl) (spectators M l)) =ᵐ[
      cellMeasure (Λ.supercell l hl)] cellPairDensity E c r ρ L wt := by
    filter_upwards [E.ae_column_eq_columnFun] with z hz
    refine integral_congr_ae (hz.mono fun p hp => ?_)
    simp only [H, Finset.sum_mul, hp]
  refine ⟨hH.integral_prod_left.congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← integral_prod H hH,
    integral_finsetSum _ fun k _ => (hlaw k).1]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [(hlaw k).2.2]
  exact mul_nonneg (Nat.cast_nonneg _)
    (pairExchange_integral_nonneg E _ _ hΦm (hlaw k).2.1 (pairFun_add_swap_nonneg hc hr hw))

/-! ## From the chart to the cell -/

/-- The weighted pair density at a chart point is the cell density at its torus point, cut to
the chart ball. -/
private theorem wt_mul_dipolePairDensity_eq (E : GroundCell M l hl)
    (hc : PairChart (Λ.supercell l hl) c r ρ L L₀) (hRr : R ≤ r) (hw : RadialWeight wt R)
    (x : Phys) :
    wt x * E.dipolePairDensity c ρ x = (closedBall c r).indicator
      (fun y => cellPairDensity E c r ρ L wt (greenProjection (Λ.supercell l hl) y)) (c + x) := by
  by_cases hx : c + x ∈ closedBall c r
  · have hz : greenProjection (Λ.supercell l hl) (c + x) ∈
        greenProjection (Λ.supercell l hl) '' closedBall c r := mem_image_of_mem _ hx
    have hL : L (greenProjection (Λ.supercell l hl) (c + x)) - c = x := by
      rw [hc.left _ hx, add_sub_cancel_left]
    simp only [indicator_of_mem hx, cellPairDensity, pairFun, chartWeight, indicator_of_mem hz,
      hL, GroundCell.dipolePairDensity, dipolePairForm, dipolePairWeight]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [← Finset.mul_sum]
    ring
  · rw [indicator_of_notMem hx, hw.zero x ?_, zero_mul]
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, not_le] at hx
    linarith

private theorem pairExchange_of_cell (E : GroundCell M l hl)
    (hc : PairChart (Λ.supercell l hl) c r ρ L L₀) (hRr : R ≤ r) (hw : RadialWeight wt R)
    (hint : Integrable (cellPairDensity E c r ρ L wt) (cellMeasure (Λ.supercell l hl)))
    (hnn : 0 ≤ ∫ z, cellPairDensity E c r ρ L wt z ∂cellMeasure (Λ.supercell l hl)) :
    Integrable (fun x => wt x * E.dipolePairDensity c ρ x) ∧
      0 ≤ ∫ x, wt x * E.dipolePairDensity c ρ x := by
  have hmap := map_greenProjection_closedBall (Λ.supercell l hl) L c r hc.left
  have heq : (fun x => wt x * E.dipolePairDensity c ρ x) = fun x => (closedBall c r).indicator
      (fun y => cellPairDensity E c r ρ L wt (greenProjection (Λ.supercell l hl) y)) (c + x) :=
    funext (wt_mul_dipolePairDensity_eq E hc hRr hw)
  have hproj : AEMeasurable (greenProjection (Λ.supercell l hl))
      ((volume : Measure Phys).restrict (closedBall c r)) :=
    (measurable_liftId (Λ.supercell l hl)).aemeasurable
  have hΨm : AEStronglyMeasurable (cellPairDensity E c r ρ L wt)
      (Measure.map (greenProjection (Λ.supercell l hl))
        ((volume : Measure Phys).restrict (closedBall c r))) := by
    rw [hmap]
    exact hint.aestronglyMeasurable.restrict
  have hΨi : Integrable (cellPairDensity E c r ρ L wt)
      (Measure.map (greenProjection (Λ.supercell l hl))
        ((volume : Measure Phys).restrict (closedBall c r))) := by
    rw [hmap]
    exact hint.restrict
  have hon : Integrable ((closedBall c r).indicator
      fun y => cellPairDensity E c r ρ L wt (greenProjection (Λ.supercell l hl) y)) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (integrable_map_measure hΨm hproj).1 hΨi
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hon.comp_add_left c
  · rw [heq, integral_add_left_eq_self ((closedBall c r).indicator
      fun y => cellPairDensity E c r ρ L wt (greenProjection (Λ.supercell l hl) y)) c,
      integral_indicator measurableSet_closedBall, ← integral_map hproj hΨm, hmap,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := radialCoreBall (Λ.supercell l hl) c r) fun z hz => cellPairDensity_eq_zero E hz]
    exact hnn

end Ground

/-! ## Prop X -/

/-- **Prop X (pair exchange).** For a nonnegative weight `wt` on the chart that
is nonincreasing in the norm and vanishes outside the ball of radius `R`, with
`2 (ρ + R) ≤ greenInjectivityRadius S`, the weighted dipole pair density is integrable and its
integral is nonnegative. The weight is not assumed measurable: it is a monotone function of the
norm (`measurable_of_norm_antitone`). -/
theorem pair_exchange {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c : Phys) (ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (hinj : 2 * (ρ + R) ≤ greenInjectivityRadius (Λ.supercell l hl))
    (wt : Phys → ℝ) (hwt0 : ∀ x, 0 ≤ wt x) (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → wt y ≤ wt x)
    (hzero : ∀ x, R ≤ ‖x‖ → wt x = 0) :
    Integrable (fun x => wt x * E.dipolePairDensity c ρ x) ∧
      0 ≤ ∫ x, wt x * E.dipolePairDensity c ρ x := by
  have hw : RadialWeight wt R := ⟨hwt0, hanti, hzero⟩
  have hwm : Measurable wt := measurable_of_norm_antitone hanti
  have hpos := (greenInjectivityRadius_spec (Λ.supercell l hl)).1
  obtain ⟨hV, L, hLm, hleft, hright⟩ := BlobBudget.windowGate_lift (Λ.supercell l hl) c
    (R := ρ + R) (by linarith) (by linarith)
  obtain ⟨hV₀, L₀, hL₀m, hleft₀, -⟩ := BlobBudget.windowGate_lift (Λ.supercell l hl) 0
    (R := ρ) hρ.le (by linarith)
  have hc : PairChart (Λ.supercell l hl) c (ρ + R) ρ L L₀ :=
    ⟨hLm, hL₀m, hV, hV₀, hleft, hright, hleft₀⟩
  obtain ⟨hint, hnn⟩ := cellPairDensity_integrable_nonneg E hc (by linarith) le_rfl hw hwm
  exact pairExchange_of_cell E hc (by linarith) hw hint hnn

/-- **Prop X for the weight of `frequency_derivative_lower`**: `wt x = gaussKernel r x * χ₀ ((a/24)⁻¹ • x)` for a
cutoff profile `χ₀` that is nonincreasing in the norm and vanishes outside the unit ball (the
fields `antitone` and `zero` of a chart cutoff of radius `1`). -/
theorem pair_exchange_gauss_cutoff {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hinj : 2 * (ρ + a / 24) ≤ greenInjectivityRadius (Λ.supercell l hl)) (r : ℝ)
    {χ₀ : Phys → ℝ} (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → χ₀ y ≤ χ₀ x)
    (hzero : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0) :
    Integrable (fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.dipolePairDensity c ρ x) ∧
      0 ≤ ∫ x, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.dipolePairDensity c ρ x := by
  have hs : 0 < (a / 24)⁻¹ := by positivity
  have hsn : ∀ x : Phys, ‖(a / 24)⁻¹ • x‖ = (a / 24)⁻¹ * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hχ0 : ∀ x, 0 ≤ χ₀ x := fun x => by
    let e : Phys := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    let y : Phys := max 1 ‖x‖ • e
    have hy : ‖y‖ = max 1 ‖x‖ := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    have h1 := hanti x y (by rw [hy]; exact le_max_right _ _)
    rwa [hzero y (by rw [hy]; exact le_max_left _ _)] at h1
  have hg0 : ∀ x, 0 ≤ gaussKernel r x := fun x => (Real.exp_pos _).le
  have hganti : ∀ x y : Phys, ‖x‖ ≤ ‖y‖ → gaussKernel r y ≤ gaussKernel r x := by
    intro x y h
    unfold gaussKernel
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)
  refine pair_exchange E c ρ (a / 24) hρ (by positivity) hinj
    (fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x))
    (fun x => mul_nonneg (hg0 x) (hχ0 _)) (fun x y h => ?_) (fun x h => ?_)
  · refine mul_le_mul (hganti x y h) (hanti _ _ ?_) (hχ0 _) (hg0 x)
    rw [hsn, hsn]
    exact mul_le_mul_of_nonneg_left h hs.le
  · rw [hzero _ ?_, mul_zero]
    rw [hsn, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
    exact h

end ThermalCrystals.Ground
