import ThermalCrystals.Ground.TwoColumn
import ThermalCrystals.Ground.OneHoleMask
import ThermalCrystals.KatoLp

/-!
# The two-hole chart masks

Every Step-2 estimate is stated on the two-tag column
`E.twoColumn hN : Cell × Cell → ColumnSpace' S (N - 2)` behind spectator masks that keep the
`N - 2` spectators out of two holes, one at the centre `c` and one at the nucleus `R`. The sharp
mask is a projection and cannot be used in an IMS formula, so the Step-2 nodes need, in addition,
smooth symmetric masks between two sharp ones, whose configuration gradient is bounded
independently of the supercell size.

Distances are the periodic supercell distance of `Cell` (the metric of `UnitAddTorus (Fin 3)`,
i.e. the largest circle distance of the three reduced coordinates), exactly as in `oneHoleSymbol`.
A reduced radius `δ` is the physical length `l δ` on `Λ.supercell l hl`.

* `twoHoleSymbol c R δ n`: the indicator that every spectator has distance at least `2 δ` from `c`
  and from `R`.
* `twoHoleSmooth c R δ n p = ∏ᵢ twoHoleFactor c R δ yᵢ`, with
  `twoHoleFactor c R δ = holeFactor c δ · holeFactor R δ` and
  `holeFactor c δ θ = cos (π/2 · ∏ₐ holeStep (sin (π dₐ)² / δ²))`, `dₐ` the circle distance of
  the `a`-th reduced coordinates of `θ` and `c`, and `holeStep` a smooth step that is `1` on
  `(-∞, 40]` and `0` on `[64, ∞)`.
  - `0 ≤ twoHoleSmooth ≤ 1` (`twoHoleSmooth_nonneg`, `twoHoleSmooth_le_one`);
  - `twoHoleSmooth = 1` where the sharp `2δ`-symbol is `1`, and `= 0` where the sharp `δ`-symbol
    is `0` (`twoHoleSmooth_eq_one`, `twoHoleSmooth_eq_zero`); hence
    `twoHoleSymbol (2δ) ≤ twoHoleSmooth δ ≤ twoHoleSymbol δ`;
  - permutation symmetric (`twoHoleSmooth_perm`).
* Configuration gradient, **independent of the number of spectators**:
  `twoHoleSmooth_configGradient`: there is an absolute constant `K` such that for every lattice
  `S`, centres, `δ > 0`, `n`, and physical spectator positions `Y : Fin n → Phys`,
  `∑ᵢ ‖∇_{yᵢ} J(Y)‖² ≤ K ‖toCoordCLM S‖² / δ²`, where `J(Y) = ∏ⱼ twoHoleFactor (lift Yⱼ)` and
  `∇_{yᵢ}` is the physical Fréchet derivative in the `i`-th position. On `Λ.supercell l hl`,
  `‖toCoordCLM‖ = ‖toCoordCLM Λ‖ / l` (`toCoordCLM_supercell_norm`), so with the physical radius
  `r = l δ` the bound is `K ‖toCoordCLM Λ‖² / r²`, independent of `l`
  (`twoHoleSmooth_configGradient_supercell`). The proof is ES's: every factor satisfies
  `‖∇f‖² ≤ Q (1 - f²)` (`twoHoleFactor_grad_sq_le`), and `∑ᵢ (1 - aᵢ) ∏_{j≠i} aⱼ ≤ 1` on `[0,1]`
  (`sum_one_sub_mul_prod_erase_le_one`).
* `twoHoleMask S n c R δ`, `twoHoleSmoothMask S n c R δ`: the multiplications on
  `ColumnSpace' S n`.
-/

noncomputable section

open MeasureTheory Set Function Real
open scoped ENNReal ComplexConjugate InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

/-! ## Generic real multipliers on the two-tag fibre -/

section Multiplier

variable (S : Lattice) (n : ℕ)

open Classical in
/-- Multiplication on `ColumnSpace' S n` by a real function of the index (zero if the
function is not essentially bounded). -/
@[irreducible] def spectatorMul' (g : ColumnIndex' n → ℝ) : ColumnSpace' S n →L[ℂ] ColumnSpace' S n :=
  if h : MemLp (fun p => (g p : ℂ)) ∞ (columnMeasure' S n) then
    (ContinuousLinearMap.mul ℂ ℂ).holderL (columnMeasure' S n) ∞ 2 2 (h.toLp _)
  else 0

variable {S n}

theorem memLp_top_of_bounded {g : ColumnIndex' n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ p, |g p| ≤ B) : MemLp (fun p => (g p : ℂ)) ∞ (columnMeasure' S n) :=
  memLp_top_of_bound (Complex.measurable_ofReal.comp hg).aestronglyMeasurable B
    (ae_of_all _ fun p => by simpa [Complex.norm_real] using hB p)

theorem spectatorMul'_coe {g : ColumnIndex' n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ p, |g p| ≤ B) (u : ColumnSpace' S n) :
    spectatorMul' S n g u =ᵐ[columnMeasure' S n] fun p => (g p : ℂ) * u p := by
  have hm := memLp_top_of_bounded (S := S) hg hB
  unfold spectatorMul'
  classical
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp _) u
  filter_upwards [h, hm.coeFn_toLp] with p hp hsp
  exact hp.trans (by rw [hsp]; rfl)

theorem isSelfAdjoint_spectatorMul' {g : ColumnIndex' n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ p, |g p| ≤ B) : IsSelfAdjoint (spectatorMul' S n g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectatorMul'_coe hg hB u, spectatorMul'_coe hg hB v] with p hu hv
  change inner ℂ ((spectatorMul' S n g u) p) (v p) = inner ℂ (u p) ((spectatorMul' S n g v) p)
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem norm_spectatorMul'_le {g : ColumnIndex' n → ℝ} (hg : Measurable g) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ p, |g p| ≤ B) : ‖spectatorMul' S n g‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB0
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [spectatorMul'_coe hg hB u] with p hp
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB p) (norm_nonneg _)

end Multiplier


/-! ## The sharp two-hole symbol -/

/-- Two-tag configurations whose spectators all keep distance at least `2 δ` from `c` and
from `R`. -/
def twoHoleSupport (c R : Cell) (δ : ℝ) (n : ℕ) : Set (ColumnIndex' n) :=
  {p | ∀ i, 2 * δ ≤ dist c (p.2.2.2 i).1 ∧ 2 * δ ≤ dist R (p.2.2.2 i).1}

/-- The sharp two-hole symbol: the indicator of `twoHoleSupport`. -/
def twoHoleSymbol (c R : Cell) (δ : ℝ) (n : ℕ) : ColumnIndex' n → ℝ :=
  (twoHoleSupport c R δ n).indicator 1

theorem measurableSet_twoHoleSupport (c R : Cell) (δ : ℝ) (n : ℕ) :
    MeasurableSet (twoHoleSupport c R δ n) := by
  have hpos (i : Fin n) : Measurable fun p : ColumnIndex' n => (p.2.2.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  rw [show twoHoleSupport c R δ n = ⋂ i, ({p | 2 * δ ≤ dist c (p.2.2.2 i).1} ∩
      {p | 2 * δ ≤ dist R (p.2.2.2 i).1}) by
    ext p
    simp [twoHoleSupport, forall_and]]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le measurable_const (measurable_const.dist (hpos i))).inter
      (measurableSet_le measurable_const (measurable_const.dist (hpos i)))

theorem measurable_twoHoleSymbol (c R : Cell) (δ : ℝ) (n : ℕ) :
    Measurable (twoHoleSymbol c R δ n) :=
  measurable_const.indicator (measurableSet_twoHoleSupport c R δ n)

theorem twoHoleSymbol_mem (c R : Cell) (δ : ℝ) (n : ℕ) (p : ColumnIndex' n) :
    twoHoleSymbol c R δ n p = 0 ∨ twoHoleSymbol c R δ n p = 1 := by
  by_cases h : p ∈ twoHoleSupport c R δ n <;> simp [twoHoleSymbol, h]

theorem abs_twoHoleSymbol_le (c R : Cell) (δ : ℝ) (n : ℕ) (p : ColumnIndex' n) :
    |twoHoleSymbol c R δ n p| ≤ 1 := by
  rcases twoHoleSymbol_mem c R δ n p with h | h <;> simp [h]

/-! ## The smooth profile -/

/-- A smooth step: `1` on `(-∞, 40]`, `0` on `[64, ∞)`. -/
def holeStep (x : ℝ) : ℝ := 1 - Real.smoothTransition ((x - 40) / 24)

theorem holeStep_contDiff : ContDiff ℝ ∞ holeStep :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem holeStep_nonneg (x : ℝ) : 0 ≤ holeStep x :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

theorem holeStep_le_one (x : ℝ) : holeStep x ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

theorem holeStep_of_le {x : ℝ} (hx : x ≤ 40) : holeStep x = 1 := by
  rw [holeStep, Real.smoothTransition.zero_of_nonpos (by
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith), sub_zero]

theorem holeStep_of_ge {x : ℝ} (hx : 64 ≤ x) : holeStep x = 0 := by
  rw [holeStep, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith),
    sub_self]

/-- The derivative of the smooth step is bounded, and vanishes on `[64, ∞)`. -/
theorem holeStep_deriv : ∃ K, 0 ≤ K ∧ (∀ x, |deriv holeStep x| ≤ K) ∧
    ∀ x, 64 ≤ x → deriv holeStep x = 0 := by
  have hc : Continuous (deriv holeStep) := holeStep_contDiff.continuous_deriv (by simp)
  have hzero : ∀ x, 64 ≤ x → deriv holeStep x = 0 := by
    have hopen : ∀ x, 64 < x → deriv holeStep x = 0 := fun x hx => by
      have hev : holeStep =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => holeStep_of_ge (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const]
    have hcl : closure (Ioi (64 : ℝ)) ⊆ {x | deriv holeStep x = 0} :=
      closure_minimal (fun x hx => hopen x hx) (isClosed_eq hc continuous_const)
    intro x hx
    rw [closure_Ioi] at hcl
    exact hcl hx
  have hlow : ∀ x, x < 40 → deriv holeStep x = 0 := fun x hx => by
    have hev : holeStep =ᶠ[nhds x] fun _ => 1 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => holeStep_of_le (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (40 : ℝ)) (b := 64)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x => ?_, hzero⟩
  by_cases h1 : x < 40
  · rw [hlow x h1]; simp
  by_cases h2 : 64 ≤ x
  · rw [hzero x h2]; simp
  · rw [← Real.norm_eq_abs]
    exact (hK x ⟨not_lt.1 h1, (not_le.1 h2).le⟩).trans (le_max_left _ _)

/-- The circle function `t ↦ sin (π ‖t‖)²`; on `↑x` it is `sin (π x)²`. -/
def circleSinSq (t : UnitAddCircle) : ℝ := Real.sin (π * ‖t‖) ^ 2

theorem circleSinSq_coe (x : ℝ) : circleSinSq (x : UnitAddCircle) = Real.sin (π * x) ^ 2 := by
  rw [circleSinSq, UnitAddCircle.norm_eq]
  have h1 : Real.sin (π * |x - round x|) ^ 2 = Real.sin (π * (x - round x)) ^ 2 := by
    rcases abs_choice (x - round x) with h | h <;> rw [h]
    rw [mul_neg, Real.sin_neg, neg_sq]
  rw [h1, show π * (x - round x) = π * x - (round x : ℤ) * π by ring, Real.sin_sub_int_mul_pi,
    mul_pow, ← zpow_natCast, ← zpow_mul, show ((round x : ℤ) * ((2 : ℕ) : ℤ)) = 2 * round x by
      push_cast; ring, zpow_mul]
  norm_num

theorem continuous_circleSinSq : Continuous circleSinSq :=
  ((Real.continuous_sin.comp (continuous_const.mul continuous_norm)).pow 2)

/-- The coordinate factor: `1` near the centre coordinate, `0` far from it. -/
def holeCoord (δ : ℝ) (t : UnitAddCircle) : ℝ := holeStep (circleSinSq t / δ ^ 2)

/-- The in-box function of one centre: `1` on the sharp `δ` box, `0` outside the `2δ` box. -/
def holeBox (c : Cell) (δ : ℝ) (θ : Cell) : ℝ := ∏ a, holeCoord δ (θ a - c a)

/-- The one-centre hole factor. -/
def holeFactor (c : Cell) (δ : ℝ) (θ : Cell) : ℝ := Real.cos (π / 2 * holeBox c δ θ)

/-- The per-spectator factor of the smooth two-hole mask. -/
def twoHoleFactor (c R : Cell) (δ : ℝ) (θ : Cell) : ℝ := holeFactor c δ θ * holeFactor R δ θ

/-- **The smooth two-hole mask** on the two-tag fibre: the product over spectators. -/
def twoHoleSmooth (c R : Cell) (δ : ℝ) (n : ℕ) (p : ColumnIndex' n) : ℝ :=
  ∏ i, twoHoleFactor c R δ (p.2.2.2 i).1

theorem holeBox_mem (c : Cell) (δ : ℝ) (θ : Cell) : holeBox c δ θ ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => holeStep_nonneg _,
    Finset.prod_le_one₀ (fun _ _ => holeStep_nonneg _) fun _ _ => holeStep_le_one _⟩

theorem holeFactor_mem (c : Cell) (δ : ℝ) (θ : Cell) : holeFactor c δ θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := holeBox_mem c δ θ
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩, Real.cos_le_one _⟩ <;> nlinarith [Real.pi_pos]

theorem twoHoleFactor_mem (c R : Cell) (δ : ℝ) (θ : Cell) :
    twoHoleFactor c R δ θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a0, a1⟩ := holeFactor_mem c δ θ
  obtain ⟨b0, b1⟩ := holeFactor_mem R δ θ
  exact ⟨mul_nonneg a0 b0, by rw [twoHoleFactor]; nlinarith⟩

theorem twoHoleSmooth_nonneg (c R : Cell) (δ : ℝ) (n : ℕ) (p : ColumnIndex' n) :
    0 ≤ twoHoleSmooth c R δ n p :=
  Finset.prod_nonneg fun _ _ => (twoHoleFactor_mem c R δ _).1

theorem twoHoleSmooth_le_one (c R : Cell) (δ : ℝ) (n : ℕ) (p : ColumnIndex' n) :
    twoHoleSmooth c R δ n p ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (twoHoleFactor_mem c R δ _).1)
    fun _ _ => (twoHoleFactor_mem c R δ _).2

theorem abs_twoHoleSmooth_le (c R : Cell) (δ : ℝ) (n : ℕ) (p : ColumnIndex' n) :
    |twoHoleSmooth c R δ n p| ≤ 1 := by
  rw [abs_of_nonneg (twoHoleSmooth_nonneg c R δ n p)]
  exact twoHoleSmooth_le_one c R δ n p

/-- **Permutation symmetry** of the smooth mask in the spectators. -/
theorem twoHoleSmooth_perm (c R : Cell) (δ : ℝ) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : ColumnIndex' n) :
    twoHoleSmooth c R δ n (p.1, p.2.1, p.2.2.1, p.2.2.2 ∘ σ) = twoHoleSmooth c R δ n p := by
  unfold twoHoleSmooth
  exact Equiv.prod_comp σ (fun i => twoHoleFactor c R δ (p.2.2.2 i).1)

/-! ### Comparison with the sharp symbols -/

private theorem dist_coord_le (c θ : Cell) (a : Fin 3) : dist (c a) (θ a) ≤ dist c θ :=
  dist_le_pi_dist c θ a

private theorem circleSinSq_eq_dist (c θ : Cell) (a : Fin 3) :
    circleSinSq (θ a - c a) = Real.sin (π * dist (c a) (θ a)) ^ 2 := by
  rw [circleSinSq, dist_eq_norm, ← norm_neg, neg_sub]

private theorem dist_coord_le_half (c θ : Cell) (a : Fin 3) : dist (c a) (θ a) ≤ 1 / 2 := by
  rw [dist_eq_norm]
  have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := c a - θ a) one_ne_zero
  simpa using this

/-- Near the centre (inside the sharp `δ` box) the box function is `1`. -/
theorem holeBox_eq_one {c θ : Cell} {δ : ℝ} (hδ : 0 < δ) (h : dist c θ < 2 * δ) :
    holeBox c δ θ = 1 := by
  refine Finset.prod_eq_one fun a _ => holeStep_of_le ?_
  rw [circleSinSq_eq_dist, div_le_iff₀ (by positivity)]
  have hd0 : 0 ≤ dist (c a) (θ a) := dist_nonneg
  have hd : dist (c a) (θ a) < 2 * δ := (dist_coord_le c θ a).trans_lt h
  have hs : Real.sin (π * dist (c a) (θ a)) ^ 2 ≤ (π * dist (c a) (θ a)) ^ 2 :=
    Real.sin_sq_le_sq
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have : (π * dist (c a) (θ a)) ^ 2 ≤ (π * (2 * δ)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left hd.le hpi0.le
  have hpi2 : π ^ 2 < 10 := by nlinarith
  nlinarith [sq_nonneg δ]

/-- Far from the centre (outside the sharp `2δ` box) the box function is `0`. -/
theorem holeBox_eq_zero {c θ : Cell} {δ : ℝ} (hδ : 0 < δ) (h : 4 * δ ≤ dist c θ) :
    holeBox c δ θ = 0 := by
  have hex : ∃ a, 4 * δ ≤ dist (c a) (θ a) := by
    by_contra hne
    push Not at hne
    have := (dist_pi_lt_iff (by positivity : (0 : ℝ) < 4 * δ)).2 hne
    linarith
  obtain ⟨a, hd⟩ := hex
  refine Finset.prod_eq_zero (Finset.mem_univ a) (holeStep_of_ge ?_)
  rw [circleSinSq_eq_dist, le_div_iff₀ (by positivity)]
  have hhalf := dist_coord_le_half c θ a
  have hj := Real.mul_le_sin (x := π * dist (c a) (θ a)) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hpi0 := Real.pi_pos
  have h2 : 2 * dist (c a) (θ a) ≤ Real.sin (π * dist (c a) (θ a)) := by
    rw [show 2 / π * (π * dist (c a) (θ a)) = 2 * dist (c a) (θ a) by field_simp] at hj
    exact hj
  have h8 : 8 * δ ≤ Real.sin (π * dist (c a) (θ a)) := by linarith
  nlinarith

theorem holeFactor_eq_zero {c θ : Cell} {δ : ℝ} (hδ : 0 < δ) (h : dist c θ < 2 * δ) :
    holeFactor c δ θ = 0 := by
  rw [holeFactor, holeBox_eq_one hδ h, mul_one, Real.cos_pi_div_two]

theorem holeFactor_eq_one {c θ : Cell} {δ : ℝ} (hδ : 0 < δ) (h : 4 * δ ≤ dist c θ) :
    holeFactor c δ θ = 1 := by
  rw [holeFactor, holeBox_eq_zero hδ h, mul_zero, Real.cos_zero]

/-- The smooth mask is `1` wherever the sharp `2δ` symbol is `1`. -/
theorem twoHoleSmooth_eq_one {c R : Cell} {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {p : ColumnIndex' n}
    (hp : twoHoleSymbol c R (2 * δ) n p = 1) : twoHoleSmooth c R δ n p = 1 := by
  have hmem : p ∈ twoHoleSupport c R (2 * δ) n := by
    by_contra h
    simp [twoHoleSymbol, h] at hp
  refine Finset.prod_eq_one fun i _ => ?_
  rw [twoHoleFactor, holeFactor_eq_one hδ (by linarith [(hmem i).1]),
    holeFactor_eq_one hδ (by linarith [(hmem i).2]), mul_one]

/-- The smooth mask is `0` wherever the sharp `δ` symbol is `0`. -/
theorem twoHoleSmooth_eq_zero {c R : Cell} {δ : ℝ} (hδ : 0 < δ) {n : ℕ} {p : ColumnIndex' n}
    (hp : twoHoleSymbol c R δ n p = 0) : twoHoleSmooth c R δ n p = 0 := by
  have hmem : p ∉ twoHoleSupport c R δ n := by
    intro h
    simp [twoHoleSymbol, h] at hp
  simp only [twoHoleSupport, mem_ofPred_eq, not_forall, not_and_or, not_le] at hmem
  obtain ⟨i, hi⟩ := hmem
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases hi with hi | hi
  · rw [twoHoleFactor, holeFactor_eq_zero hδ hi, zero_mul]
  · rw [twoHoleFactor, holeFactor_eq_zero hδ hi, mul_zero]

/-! ## Measurability and the mask operators -/

theorem continuous_holeBox (c : Cell) (δ : ℝ) : Continuous (holeBox c δ) := by
  unfold holeBox holeCoord
  exact continuous_finsetProd _ fun a _ =>
    holeStep_contDiff.continuous.comp ((continuous_circleSinSq.comp
      ((continuous_apply a).sub continuous_const)).div_const _)

theorem continuous_twoHoleFactor (c R : Cell) (δ : ℝ) : Continuous (twoHoleFactor c R δ) :=
  (Real.continuous_cos.comp (continuous_const.mul (continuous_holeBox c δ))).mul
    (Real.continuous_cos.comp (continuous_const.mul (continuous_holeBox R δ)))

theorem measurable_twoHoleSmooth (c R : Cell) (δ : ℝ) (n : ℕ) :
    Measurable (twoHoleSmooth c R δ n) := by
  unfold twoHoleSmooth
  exact Finset.measurable_prod _ fun i _ =>
    (continuous_twoHoleFactor c R δ).measurable.comp (measurable_fst.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

/-- The sharp two-hole mask on `ColumnSpace' S n`. -/
def twoHoleMask (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    ColumnSpace' S n →L[ℂ] ColumnSpace' S n :=
  spectatorMul' S n (twoHoleSymbol c R δ n)

/-- The smooth two-hole mask on `ColumnSpace' S n`. -/
def twoHoleSmoothMask (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    ColumnSpace' S n →L[ℂ] ColumnSpace' S n :=
  spectatorMul' S n (twoHoleSmooth c R δ n)

theorem twoHoleMask_coe (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) (u : ColumnSpace' S n) :
    twoHoleMask S n c R δ u =ᵐ[columnMeasure' S n]
      fun p => (twoHoleSymbol c R δ n p : ℂ) * u p :=
  spectatorMul'_coe (measurable_twoHoleSymbol c R δ n) (abs_twoHoleSymbol_le c R δ n) u

theorem twoHoleSmoothMask_coe (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ)
    (u : ColumnSpace' S n) :
    twoHoleSmoothMask S n c R δ u =ᵐ[columnMeasure' S n]
      fun p => (twoHoleSmooth c R δ n p : ℂ) * u p :=
  spectatorMul'_coe (measurable_twoHoleSmooth c R δ n) (abs_twoHoleSmooth_le c R δ n) u

theorem isSelfAdjoint_twoHoleSmoothMask (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    IsSelfAdjoint (twoHoleSmoothMask S n c R δ) :=
  isSelfAdjoint_spectatorMul' (measurable_twoHoleSmooth c R δ n) (abs_twoHoleSmooth_le c R δ n)

theorem norm_twoHoleSmoothMask_le (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    ‖twoHoleSmoothMask S n c R δ‖ ≤ 1 :=
  norm_spectatorMul'_le (measurable_twoHoleSmooth c R δ n) zero_le_one
    (abs_twoHoleSmooth_le c R δ n)

/-! ## The configuration gradient -/

/-- Reduced coordinates `y ↦ A⁻¹ y` as a continuous linear map. -/
def toCoordCLM (S : Lattice) : Phys →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap

theorem toCoordCLM_apply (S : Lattice) (y : Phys) :
    toCoordCLM S y = S.A⁻¹.mulVec (fun j => y j) := rfl

theorem lift_eq_toCoordCLM (S : Lattice) (y : Phys) :
    S.lift id y = fun a => ((toCoordCLM S y a : ℝ) : UnitAddCircle) := rfl

/-- On the supercell, reduced coordinates scale by `1 / l`. -/
theorem toCoordCLM_supercell (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    toCoordCLM (Λ.supercell l hl) = (l : ℝ)⁻¹ • toCoordCLM Λ := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hinv : (Λ.supercell l hl).A⁻¹ = (l : ℝ)⁻¹ • Λ.A⁻¹ := by
    change ((l : ℝ) • Λ.A)⁻¹ = _
    let _ : Invertible (l : ℝ) := invertibleOfNonzero hl0
    rw [Matrix.inv_smul (A := Λ.A) (k := (l : ℝ)) (h := isUnit_iff_ne_zero.2 Λ.det_ne_zero),
      invOf_eq_inv]
  ext y a
  simp only [toCoordCLM_apply, hinv, Matrix.smul_mulVec]
  rfl

theorem toCoordCLM_supercell_norm (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    ‖toCoordCLM (Λ.supercell l hl)‖ = ‖toCoordCLM Λ‖ / l := by
  rw [toCoordCLM_supercell, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]

/-- The coordinate factor in a real coordinate, centred at `c₀`. -/
def holeCoordReal (δ c₀ x : ℝ) : ℝ := holeStep (Real.sin (π * (x - c₀)) ^ 2 / δ ^ 2)

theorem holeCoord_coe_sub (δ c₀ x : ℝ) :
    holeCoord δ ((x : UnitAddCircle) - (c₀ : UnitAddCircle)) = holeCoordReal δ c₀ x := by
  rw [holeCoord, holeCoordReal, ← AddCircle.coe_sub, circleSinSq_coe]

theorem holeCoordReal_contDiff (δ c₀ : ℝ) : ContDiff ℝ ∞ (holeCoordReal δ c₀) :=
  holeStep_contDiff.comp
    (((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2).div_const _)

/-- The coordinate factor has derivative at most `16 π K / δ`. -/
theorem holeCoordReal_deriv {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |deriv holeStep x| ≤ K)
    (hz : ∀ x, 64 ≤ x → deriv holeStep x = 0) {δ : ℝ} (hδ : 0 < δ) (c₀ x : ℝ) :
    HasDerivAt (holeCoordReal δ c₀)
      (deriv holeStep (Real.sin (π * (x - c₀)) ^ 2 / δ ^ 2) *
        (2 * Real.sin (π * (x - c₀)) * (Real.cos (π * (x - c₀)) * π) / δ ^ 2)) x ∧
    |deriv holeStep (Real.sin (π * (x - c₀)) ^ 2 / δ ^ 2) *
        (2 * Real.sin (π * (x - c₀)) * (Real.cos (π * (x - c₀)) * π) / δ ^ 2)| ≤
      16 * π * K / δ := by
  constructor
  · have h1 : HasDerivAt (fun x => π * (x - c₀)) π x := by
      simpa using ((hasDerivAt_id x).sub_const c₀).const_mul π
    have h2 := (Real.hasDerivAt_sin (π * (x - c₀))).comp x h1
    have h3 : HasDerivAt (fun x => Real.sin (π * (x - c₀)) ^ 2 / δ ^ 2)
        (2 * Real.sin (π * (x - c₀)) * (Real.cos (π * (x - c₀)) * π) / δ ^ 2) x := by
      have h2' : HasDerivAt (fun x => Real.sin (π * (x - c₀))) (Real.cos (π * (x - c₀)) * π) x :=
        h2
      have := (h2'.pow 2).div_const (δ ^ 2)
      convert this using 1
      norm_num
    exact ((holeStep_contDiff.differentiable (by simp)) _).hasDerivAt.comp x h3
  · set t := Real.sin (π * (x - c₀))
    by_cases hbig : 64 ≤ t ^ 2 / δ ^ 2
    · rw [hz _ hbig, zero_mul, abs_zero]; positivity
    · have ht : t ^ 2 < 64 * δ ^ 2 := by
        rw [not_le, div_lt_iff₀ (by positivity)] at hbig; exact hbig
      have ht' : |t| ≤ 8 * δ := by
        apply abs_le_of_sq_le_sq' _ (by positivity) |>.elim (fun h1 h2 => abs_le.2 ⟨h1, h2⟩)
        nlinarith
      have hc : |Real.cos (π * (x - c₀))| ≤ 1 := Real.abs_cos_le_one _
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < δ ^ 2), abs_mul, abs_mul,
        abs_mul, abs_of_pos Real.pi_pos, abs_two]
      have hpi := Real.pi_pos
      calc |deriv holeStep (t ^ 2 / δ ^ 2)| * (2 * |t| * (|Real.cos (π * (x - c₀))| * π) / δ ^ 2)
          ≤ K * (2 * (8 * δ) * (1 * π) / δ ^ 2) := by
            gcongr
            · exact hK _
        _ = 16 * π * K / δ := by field_simp; ring

/-- **Telescoping bound** (ES): `∑ᵢ (1 - aᵢ) ∏_{j ≠ i} aⱼ ≤ 1 - ∏ⱼ aⱼ` for `aⱼ ∈ [0, 1]`. -/
theorem sum_one_sub_mul_prod_erase_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    ∑ i ∈ s, (1 - a i) * ∏ j ∈ s.erase i, a j ≤ 1 - ∏ j ∈ s, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hP0 : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg fun j _ => h0 j
    have hP1 : ∏ j ∈ s, a j ≤ 1 := Finset.prod_le_one₀ (fun j _ => h0 j) fun j _ => h1 j
    rw [Finset.sum_insert hk, Finset.erase_insert hk, Finset.prod_insert hk]
    have hrest : ∑ i ∈ s, (1 - a i) * ∏ j ∈ (insert k s).erase i, a j =
        a k * ∑ i ∈ s, (1 - a i) * ∏ j ∈ s.erase i, a j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne (Ne.symm hik),
        Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    rw [hrest]
    have := mul_le_mul_of_nonneg_left ih (h0 k)
    nlinarith [h0 k, h1 k]

theorem sum_one_sub_mul_prod_erase_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    ∑ i ∈ s, (1 - a i) * ∏ j ∈ s.erase i, a j ≤ 1 :=
  (sum_one_sub_mul_prod_erase_le s a h0 h1).trans
    (sub_le_self _ (Finset.prod_nonneg fun j _ => h0 j))

/-- The smooth per-spectator factor read at a physical position. -/
def twoHoleFactorPhys (S : Lattice) (c R : Cell) (δ : ℝ) (y : Phys) : ℝ :=
  twoHoleFactor c R δ (S.lift id y)

theorem twoHoleFactorPhys_mem (S : Lattice) (c R : Cell) (δ : ℝ) (y : Phys) :
    twoHoleFactorPhys S c R δ y ∈ Icc (0 : ℝ) 1 :=
  twoHoleFactor_mem c R δ _

private theorem holeBox_lift (S : Lattice) (c₀ : Fin 3 → ℝ) (δ : ℝ) (y : Phys) :
    holeBox (fun a => (c₀ a : UnitAddCircle)) δ (S.lift id y) =
      ∏ a, holeCoordReal δ (c₀ a) (toCoordCLM S y a) := by
  unfold holeBox
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [lift_eq_toCoordCLM]
  exact holeCoord_coe_sub δ (c₀ a) _

/-- One-centre factor: derivative bound `‖∇f‖² ≤ Q (1 - f²)`. -/
private theorem holeFactor_lift_deriv {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |deriv holeStep x| ≤ K)
    (hz : ∀ x, 64 ≤ x → deriv holeStep x = 0) (S : Lattice) (c : Cell) {δ : ℝ} (hδ : 0 < δ)
    (y : Phys) : ∃ D : Phys →L[ℝ] ℝ,
      HasFDerivAt (fun y => holeFactor c δ (S.lift id y)) D y ∧
      ‖D‖ ^ 2 ≤ (π / 2 * (3 * (16 * π * K / δ) * ‖toCoordCLM S‖)) ^ 2 *
        (1 - holeFactor c δ (S.lift id y) ^ 2) := by
  classical
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin 3 → ℝ, (fun a => (c₀ a : UnitAddCircle)) = c :=
    ⟨fun a => Classical.choose (QuotientAddGroup.mk_surjective (c a)),
      funext fun a => Classical.choose_spec (QuotientAddGroup.mk_surjective (c a))⟩
  set T := toCoordCLM S
  let ℓ : Fin 3 → Phys →L[ℝ] ℝ := fun a => (ContinuousLinearMap.proj a).comp T
  have hℓ (a : Fin 3) : ‖ℓ a‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by
        have hp : ‖(ContinuousLinearMap.proj a : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            simpa using norm_le_pi_norm x a
        simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg T))
  let g : Fin 3 → Phys → ℝ := fun a y => holeCoordReal δ (c₀ a) (ℓ a y)
  let d : Fin 3 → ℝ := fun a =>
    deriv holeStep (Real.sin (π * (ℓ a y - c₀ a)) ^ 2 / δ ^ 2) *
      (2 * Real.sin (π * (ℓ a y - c₀ a)) * (Real.cos (π * (ℓ a y - c₀ a)) * π) / δ ^ 2)
  have hg (a : Fin 3) : HasFDerivAt (g a) (d a • ℓ a) y :=
    (holeCoordReal_deriv hK0 hK hz hδ (c₀ a) (ℓ a y)).1.comp_hasFDerivAt y (ℓ a).hasFDerivAt
  have hd (a : Fin 3) : |d a| ≤ 16 * π * K / δ :=
    (holeCoordReal_deriv hK0 hK hz hδ (c₀ a) (ℓ a y)).2
  have hbox := HasFDerivAt.finsetProd (u := Finset.univ) (x := y) fun a _ => hg a
  set Db := ∑ a, (∏ j ∈ Finset.univ.erase a, g j y) • (d a • ℓ a)
  have hgmem (j : Fin 3) : g j y ∈ Icc (0 : ℝ) 1 := ⟨holeStep_nonneg _, holeStep_le_one _⟩
  have hDb : ‖Db‖ ≤ 3 * (16 * π * K / δ) * ‖T‖ := by
    calc ‖Db‖ ≤ ∑ a : Fin 3, ‖(∏ j ∈ Finset.univ.erase a, g j y) • (d a • ℓ a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _a : Fin 3, (16 * π * K / δ) * ‖T‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Finset.prod_nonneg fun j _ => (hgmem j).1)]
          have hp : ∏ j ∈ Finset.univ.erase a, g j y ≤ 1 :=
            Finset.prod_le_one₀ (fun j _ => (hgmem j).1) fun j _ => (hgmem j).2
          have := mul_le_mul (hd a) (hℓ a) (norm_nonneg _) (by positivity)
          calc (∏ j ∈ Finset.univ.erase a, g j y) * (|d a| * ‖ℓ a‖) ≤ 1 * (|d a| * ‖ℓ a‖) :=
                mul_le_mul_of_nonneg_right hp (by positivity)
            _ ≤ _ := by rw [one_mul]; exact this
      _ = 3 * (16 * π * K / δ) * ‖T‖ := by simp; ring
  have hval (y' : Phys) : holeFactor (fun a => (c₀ a : UnitAddCircle)) δ (S.lift id y') =
      Real.cos (π / 2 * ∏ a, g a y') := by
    rw [holeFactor, holeBox_lift]
    rfl
  have hcos : HasFDerivAt (fun y => Real.cos (π / 2 * ∏ a, g a y))
      ((-Real.sin (π / 2 * ∏ a, g a y)) • ((π / 2) • Db)) y :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt y (hbox.const_mul (π / 2))
  refine ⟨_, hcos.congr_of_eventuallyEq (Filter.Eventually.of_forall hval), ?_⟩
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    abs_neg, sq_abs, abs_of_pos (by positivity : (0 : ℝ) < π / 2), hval]
  have hsin : Real.sin (π / 2 * ∏ a, g a y) ^ 2 = 1 - Real.cos (π / 2 * ∏ a, g a y) ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq (π / 2 * ∏ a, g a y)]; ring
  rw [hsin]
  have h1 : 0 ≤ 1 - Real.cos (π / 2 * ∏ a, g a y) ^ 2 := by
    rw [← hsin]; positivity
  have h2 : ‖Db‖ ^ 2 ≤ (3 * (16 * π * K / δ) * ‖T‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hDb 2
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1 (sq_nonneg (π / 2)))
  rw [mul_pow (π / 2)]
  nlinarith

/-- Products of two factors with `‖∇f‖² ≤ Q (1 - f²)` satisfy the same bound with `4 Q`. -/
theorem hasFDerivAt_mul_grad_sq_le {f g : Phys → ℝ} {Df Dg : Phys →L[ℝ] ℝ} {y : Phys} {Q : ℝ}
    (hf : HasFDerivAt f Df y) (hg : HasFDerivAt g Dg y)
    (hf01 : f y ∈ Icc (0 : ℝ) 1) (hg01 : g y ∈ Icc (0 : ℝ) 1)
    (hDf : ‖Df‖ ^ 2 ≤ Q * (1 - f y ^ 2)) (hDg : ‖Dg‖ ^ 2 ≤ Q * (1 - g y ^ 2)) :
    HasFDerivAt (fun y => f y * g y) (f y • Dg + g y • Df) y ∧
      ‖f y • Dg + g y • Df‖ ^ 2 ≤ 4 * Q * (1 - (f y * g y) ^ 2) := by
  refine ⟨hf.mul hg, ?_⟩
  obtain ⟨a0, a1⟩ := hf01
  obtain ⟨b0, b1⟩ := hg01
  have hn : ‖f y • Dg + g y • Df‖ ≤ f y * ‖Dg‖ + g y * ‖Df‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg a0,
      abs_of_nonneg b0]
  have hsq : ‖f y • Dg + g y • Df‖ ^ 2 ≤ 2 * (f y ^ 2 * ‖Dg‖ ^ 2 + g y ^ 2 * ‖Df‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (f y * ‖Dg‖ - g y * ‖Df‖)]
  have e1 := mul_le_mul_of_nonneg_left hDg (sq_nonneg (f y))
  have e2 := mul_le_mul_of_nonneg_left hDf (sq_nonneg (g y))
  have hab : f y ^ 2 * (1 - g y ^ 2) + g y ^ 2 * (1 - f y ^ 2) ≤ 2 * (1 - (f y * g y) ^ 2) := by
    nlinarith [mul_nonneg a0 b0]
  nlinarith

/-- **Factor gradient bound** (ES): `‖∇ twoHoleFactor‖² ≤ Q (1 - twoHoleFactor²)`. -/
theorem twoHoleFactor_grad_sq_le : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (S : Lattice) (c R : Cell) (δ : ℝ),
    0 < δ → ∀ y : Phys, ∃ D : Phys →L[ℝ] ℝ, HasFDerivAt (twoHoleFactorPhys S c R δ) D y ∧
      ‖D‖ ^ 2 ≤ K₀ * ‖toCoordCLM S‖ ^ 2 / δ ^ 2 * (1 - twoHoleFactorPhys S c R δ y ^ 2) := by
  obtain ⟨K, hK0, hK, hz⟩ := holeStep_deriv
  refine ⟨4 * (π / 2 * (3 * (16 * π * K))) ^ 2, by positivity, ?_⟩
  intro S c R δ hδ y
  obtain ⟨Dc, hc, hDc⟩ := holeFactor_lift_deriv hK0 hK hz S c hδ y
  obtain ⟨DR, hR, hDR⟩ := holeFactor_lift_deriv hK0 hK hz S R hδ y
  have hQ : 4 * (π / 2 * (3 * (16 * π * K / δ) * ‖toCoordCLM S‖)) ^ 2 =
      4 * (π / 2 * (3 * (16 * π * K))) ^ 2 * ‖toCoordCLM S‖ ^ 2 / δ ^ 2 := by
    field_simp
  obtain ⟨hD, hb⟩ := hasFDerivAt_mul_grad_sq_le hc hR
    (holeFactor_mem c δ (S.lift id y)) (holeFactor_mem R δ (S.lift id y)) hDc hDR
  refine ⟨_, hD, ?_⟩
  rw [← hQ]
  exact hb

theorem twoHoleFactorPhys_contDiff (S : Lattice) (c R : Cell) (δ : ℝ) :
    ContDiff ℝ ∞ (twoHoleFactorPhys S c R δ) := by
  have hbox (c : Cell) : ContDiff ℝ ∞ fun y => holeBox c δ (S.lift id y) := by
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin 3 → ℝ, (fun a => (c₀ a : UnitAddCircle)) = c :=
      ⟨fun a => Classical.choose (QuotientAddGroup.mk_surjective (c a)),
        funext fun a => Classical.choose_spec (QuotientAddGroup.mk_surjective (c a))⟩
    simp_rw [holeBox_lift]
    exact contDiff_prod fun a _ => (holeCoordReal_contDiff δ (c₀ a)).comp
      ((ContinuousLinearMap.proj a).comp (toCoordCLM S)).contDiff
  unfold twoHoleFactorPhys twoHoleFactor holeFactor
  exact (Real.contDiff_cos.comp (contDiff_const.mul (hbox c))).mul
    (Real.contDiff_cos.comp (contDiff_const.mul (hbox R)))

/-- **Product rule bound, independent of `n`** (ES): if every factor obeys
`‖∇f‖² ≤ Q (1 - f²)` with `0 ≤ f ≤ 1`, the configuration gradient of `∏ⱼ f(yⱼ)` has squared
norm at most `Q`. -/
theorem prod_config_grad_sum_le {f : Phys → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hmem : ∀ y, f y ∈ Icc (0 : ℝ) 1)
    (hgrad : ∀ y, ∃ D : Phys →L[ℝ] ℝ, HasFDerivAt f D y ∧ ‖D‖ ^ 2 ≤ Q * (1 - f y ^ 2))
    {n : ℕ} (Y : Fin n → Phys) :
    ∑ i, ‖fderiv ℝ (fun y => ∏ j, f (Function.update Y i y j)) (Y i)‖ ^ 2 ≤ Q := by
  classical
  have hsplit (i : Fin n) : (fun y => ∏ j, f (Function.update Y i y j)) =
      fun y => f y * ∏ j ∈ Finset.univ.erase i, f (Y j) := by
    funext y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hterm (i : Fin n) :
      ‖fderiv ℝ (fun y => ∏ j, f (Function.update Y i y j)) (Y i)‖ ^ 2 ≤
        Q * ((1 - f (Y i) ^ 2) * ∏ j ∈ Finset.univ.erase i, f (Y j) ^ 2) := by
    obtain ⟨D, hD, hDb⟩ := hgrad (Y i)
    rw [hsplit i, (hD.mul_const _).fderiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Finset.prod_pow]
    have hP : 0 ≤ (∏ j ∈ Finset.univ.erase i, f (Y j)) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left hDb hP
    nlinarith
  calc ∑ i, ‖fderiv ℝ (fun y => ∏ j, f (Function.update Y i y j)) (Y i)‖ ^ 2
      ≤ ∑ i, Q * ((1 - f (Y i) ^ 2) * ∏ j ∈ Finset.univ.erase i, f (Y j) ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = Q * ∑ i, (1 - f (Y i) ^ 2) * ∏ j ∈ Finset.univ.erase i, f (Y j) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Q * 1 := mul_le_mul_of_nonneg_left
        (sum_one_sub_mul_prod_erase_le_one Finset.univ (fun j => f (Y j) ^ 2)
          (fun j => sq_nonneg _) fun j => by nlinarith [(hmem (Y j)).1, (hmem (Y j)).2]) hQ
    _ = Q := mul_one Q

/-- **Configuration gradient of the smooth two-hole mask, independent of the number of
spectators.** For physical spectator positions `Y`, let `J(Y) = ∏ⱼ twoHoleFactor (lift Yⱼ)`
(`twoHoleSmooth` at the lifted configuration). The squared derivatives of `J` in the
spectator positions sum to at most `K₀ ‖toCoordCLM S‖² / δ²`, with an absolute constant `K₀`. -/
theorem twoHoleSmooth_configGradient : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (S : Lattice) (c R : Cell) (δ : ℝ),
    0 < δ → ∀ (n : ℕ) (Y : Fin n → Phys),
      ∑ i, ‖fderiv ℝ (fun y => ∏ j, twoHoleFactorPhys S c R δ (Function.update Y i y j))
          (Y i)‖ ^ 2 ≤ K₀ * ‖toCoordCLM S‖ ^ 2 / δ ^ 2 := by
  obtain ⟨K₀, hK₀, hgrad⟩ := twoHoleFactor_grad_sq_le
  exact ⟨K₀, hK₀, fun S c R δ hδ n Y => prod_config_grad_sum_le (by positivity)
    (twoHoleFactorPhys_mem S c R δ) (hgrad S c R δ hδ) Y⟩

/-- **Supercell form.** On `Λ.supercell l hl` the configuration gradient is bounded by
`K₀ ‖toCoordCLM Λ‖² / (l δ)²`: in terms of the physical radius `l δ` the bound does not depend
on `l`. -/
theorem twoHoleSmooth_configGradient_supercell : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (Λ : Lattice) (l : ℕ)
    (hl : 1 ≤ l) (c R : Cell) (δ : ℝ), 0 < δ → ∀ (n : ℕ) (Y : Fin n → Phys),
      ∑ i, ‖fderiv ℝ (fun y => ∏ j, twoHoleFactorPhys (Λ.supercell l hl) c R δ
          (Function.update Y i y j)) (Y i)‖ ^ 2 ≤ K₀ * ‖toCoordCLM Λ‖ ^ 2 / ((l : ℝ) * δ) ^ 2 := by
  obtain ⟨K₀, hK₀, h⟩ := twoHoleSmooth_configGradient
  refine ⟨K₀, hK₀, fun Λ l hl c R δ hδ n Y => ?_⟩
  refine (h _ c R δ hδ n Y).trans_eq ?_
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [toCoordCLM_supercell_norm]
  field_simp

end ThermalCrystals.Ground
