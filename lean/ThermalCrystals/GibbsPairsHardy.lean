import Mathlib.MeasureTheory.Function.Holder
import ThermalCrystals.CoulombHardy
import ThermalCrystals.CoulombPairForm

/-!
# Spectator-damped inverse-square estimates

The counting argument uses the other tags in the larger window. In the
relative-pole integral it is the coordinate of the distinguished tag that
varies, so both this count and the pole list are fixed on each slice.
-/

open MeasureTheory Filter Topology
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace ThermalCrystals

/-- The tags in a physical window. -/
def hardyWindowTags {ι : Type*} [Fintype ι] (U : Set Phys) (q : ι → Phys) : Finset ι := by
  classical
  exact Finset.univ.filter fun j => q j ∈ U

@[simp] theorem mem_hardyWindowTags {ι : Type*} [Fintype ι] (U : Set Phys)
    (q : ι → Phys) (i : ι) : i ∈ hardyWindowTags U q ↔ q i ∈ U := by
  classical
  simp [hardyWindowTags]

/-- The tags in the window, with the distinguished tag removed. -/
def hardySpectators {ι : Type*} [Fintype ι] (U : Set Phys) (q : ι → Phys) (i : ι) :
    Finset ι := by
  classical
  exact (hardyWindowTags U q).erase i

@[simp] theorem mem_hardySpectators {ι : Type*} [Fintype ι] (U : Set Phys)
    (q : ι → Phys) (i j : ι) : j ∈ hardySpectators U q i ↔ j ≠ i ∧ q j ∈ U := by
  classical
  simp [hardySpectators]

/-- The weight on a distinguished tag with `n` other tags in the window. -/
def hardySpectatorWeight (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + (n : ℝ)) ^ 2 * Real.exp (-(2 * ε * n)))

private theorem hardySpectatorWeight_count_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (n + 1 : ℝ≥0∞) * hardySpectatorWeight ε n ≤ ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3) := by
  cases n with
  | zero => simp [hardySpectatorWeight]; positivity
  | succ n =>
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    set t : ℝ := ((n + 1 : ℕ) : ℝ)
    have ht : 0 ≤ t := by linarith
    have ha : 0 < (2 * ε) ^ 3 := by positivity
    have he := Real.pow_div_factorial_le_exp (x := 2 * ε * t) (by positivity) 3
    norm_num at he
    rw [mul_pow] at he
    have hb : (1 + t) ^ 3 ≤ 8 * t ^ 3 := by
      calc
        (1 + t) ^ 3 ≤ (2 * t) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    have hp : 8 * t ^ 3 ≤ (48 / (2 * ε) ^ 3) * Real.exp (2 * ε * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith
    have hc : (1 + t) ^ 3 * Real.exp (-(2 * ε * t)) ≤ 48 / (2 * ε) ^ 3 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hb.trans hp
    have hcast : ((n + 1 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal (t + 1) := by
      rw [ENNReal.ofReal_add ht zero_le_one, ENNReal.ofReal_one]
      exact congrArg (fun x : ℝ≥0∞ => x + 1) (ENNReal.ofReal_natCast (n + 1)).symm
    unfold hardySpectatorWeight
    change (((n + 1 : ℕ) : ℝ≥0∞) + 1) *
      ENNReal.ofReal ((1 + t) ^ 2 * Real.exp (-(2 * ε * t))) ≤ _
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      (t + 1) * ((1 + t) ^ 2 * Real.exp (-(2 * ε * t))) =
          (1 + t) ^ 3 * Real.exp (-(2 * ε * t)) := by ring
      _ ≤ 48 / (2 * ε) ^ 3 := hc
      _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- The total distinguished-tag weight is bounded independently of the sector size. -/
theorem hardySpectatorWeight_sum_le {ι : Type*} [Fintype ι] {K U : Set Phys}
    (hKU : K ⊆ U) (q : ι → Phys) {ε : ℝ} (hε : 0 < ε) :
    (∑ i ∈ hardyWindowTags K q,
      hardySpectatorWeight ε (hardySpectators U q i).card) ≤
      ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3) := by
  classical
  let B : Finset ι := hardyWindowTags U q
  have hsub : hardyWindowTags K q ⊆ B := by
    intro i hi
    exact (mem_hardyWindowTags U q i).mpr (hKU ((mem_hardyWindowTags K q i).mp hi))
  calc
    _ ≤ ∑ i ∈ B, hardySpectatorWeight ε (hardySpectators U q i).card :=
      Finset.sum_le_sum_of_subset hsub
    _ = (B.card : ℝ≥0∞) * hardySpectatorWeight ε (B.card - 1) := by
      have hcard (i : ι) (hi : i ∈ B) : (hardySpectators U q i).card = B.card - 1 := by
        exact Finset.card_erase_of_mem hi
      calc
        _ = ∑ _i ∈ B, hardySpectatorWeight ε (B.card - 1) :=
          Finset.sum_congr rfl fun i hi => by rw [hcard i hi]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      by_cases hB : B = ∅
      · simp [hB]
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
      have he : B.card = (B.card - 1) + 1 := by omega
      have hc : (B.card : ℝ≥0∞) = ((B.card - 1 : ℕ) : ℝ≥0∞) + 1 := by
        exact_mod_cast he
      calc
        _ = (((B.card - 1 : ℕ) : ℝ≥0∞) + 1) *
            hardySpectatorWeight ε (B.card - 1) := congrArg (· * _) hc
        _ ≤ _ := hardySpectatorWeight_count_le hε _

/-- Drop the omitted pole in the nonnegative fixed-center sum, then sum out the
distinguished tag before evaluating the one-coordinate Hardy integrals. -/
theorem hardySpectator_fixedCenter_pointwise {ι : Type*} [Fintype ι] {K U : Set Phys}
    (hKU : K ⊆ U) (q : ι → Phys) {ε : ℝ} (hε : 0 < ε) (pole : ι → ℝ≥0∞) :
    (∑ i ∈ hardyWindowTags K q,
      hardySpectatorWeight ε (hardySpectators U q i).card *
        (∑ j ∈ hardySpectators U q i, pole j)) ≤
      ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3) *
        (∑ j ∈ hardyWindowTags U q, pole j) := by
  classical
  calc
    _ ≤ ∑ i ∈ hardyWindowTags K q,
        hardySpectatorWeight ε (hardySpectators U q i).card *
          (∑ j ∈ hardyWindowTags U q, pole j) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_right
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset i (hardyWindowTags U q))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      gcongr
      exact hardySpectatorWeight_sum_le hKU q hε


/-- Hardy's bound for a real slice supported by a fixed cutoff. The product rule
keeps the cutoff-gradient contribution in the local kinetic energy. -/
theorem hardy_inverseSquare_cutoff {U : Set Phys} (hU : MeasurableSet U)
    {χ f : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hχcs : HasCompactSupport χ) (hone : ∀ y ∈ U, χ y = 1) (a : Phys) :
    (∫⁻ y in U, ENNReal.ofReal (f y ^ 2 / ‖y - a‖ ^ 2)) ≤
      8 * (∫⁻ y, ENNReal.ofReal
        (χ y ^ 2 * ‖gradient f y‖ ^ 2 + ‖gradient χ y‖ ^ 2 * f y ^ 2)) := by
  let g : Phys → ℝ := fun y => χ y * f y
  have hg : ContDiff ℝ ∞ g := hχ.mul hf
  have hgcs : HasCompactSupport g := hχcs.mul_right
  have hd : Integrable (fun y => ‖gradient g y‖ ^ 2) volume := by
    have hmem := AdjointCoulomb.gradient_test_memLp hg hgcs
    simpa using hmem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  obtain ⟨hs, hhardy⟩ := AdjointCoulomb.hardy_inverseSquare_test a hg hgcs
  have hgradient (y : Phys) :
      ‖gradient g y‖ ^ 2 ≤ 2 *
        (χ y ^ 2 * ‖gradient f y‖ ^ 2 + ‖gradient χ y‖ ^ 2 * f y ^ 2) := by
    dsimp [g]
    rw [TwoCentre.OneElectron.gradient_mul (hχ.differentiable (by simp))
      (hf.differentiable (by simp))]
    let u := χ y • gradient f y
    let v := f y • gradient χ y
    have hn := norm_add_le u v
    have hh : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u‖ - ‖v‖),
        mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ ‖u‖ + ‖v‖ + ‖u + v‖ by positivity)]
    simpa [u, v, norm_smul, mul_pow, mul_comm] using hh
  calc
    _ = ∫⁻ y in U, ENNReal.ofReal (g y ^ 2 / ‖y - a‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hU] with y hy using by simp [g, hone y hy]
    _ ≤ ∫⁻ y, ENNReal.ofReal (g y ^ 2 / ‖y - a‖ ^ 2) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ 4 * (∫⁻ y, ENNReal.ofReal (‖gradient g y‖ ^ 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hs (ae_of_all _ fun _ => by positivity),
        ← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ fun _ => by positivity)]
      exact (ENNReal.ofReal_le_ofReal hhardy).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)
    _ ≤ 4 * (∫⁻ y, 2 * ENNReal.ofReal
        (χ y ^ 2 * ‖gradient f y‖ ^ 2 + ‖gradient χ y‖ ^ 2 * f y ^ 2)) := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro y
      exact (ENNReal.ofReal_le_ofReal (hgradient y)).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc]
      norm_num



/-- The complex cutoff estimate uses Hardy separately on the real and imaginary
parts of the same wavefunction. -/
theorem hardy_inverseSquare_cutoff_complex {U : Set Phys} (hU : MeasurableSet U)
    {χ : Phys → ℝ} {f : Phys → ℂ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hχcs : HasCompactSupport χ) (hone : ∀ y ∈ U, χ y = 1) (a : Phys) :
    (∫⁻ y in U, ENNReal.ofReal (‖f y‖ ^ 2 / ‖y - a‖ ^ 2)) ≤
      8 * (∫⁻ y, ENNReal.ofReal
        (χ y ^ 2 * (‖gradient (Complex.re ∘ f) y‖ ^ 2 + ‖gradient (Complex.im ∘ f) y‖ ^ 2) +
          ‖gradient χ y‖ ^ 2 * ‖f y‖ ^ 2)) := by
  have hre : ContDiff ℝ ∞ (Complex.re ∘ f) := Complex.reCLM.contDiff.comp hf
  have him : ContDiff ℝ ∞ (Complex.im ∘ f) := Complex.imCLM.contDiff.comp hf
  let A (g : Phys → ℝ) (y : Phys) := ENNReal.ofReal (g y ^ 2 / ‖y - a‖ ^ 2)
  let E (g : Phys → ℝ) (y : Phys) :=
    ENNReal.ofReal (χ y ^ 2 * ‖gradient g y‖ ^ 2 + ‖gradient χ y‖ ^ 2 * g y ^ 2)
  have hA {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) : Measurable (A g) :=
    (hg.continuous.measurable.pow_const 2 |>.div
      ((continuous_id.sub continuous_const).norm.measurable.pow_const 2)).ennreal_ofReal
  have hE {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) : Measurable (E g) := by
    have hgrad {v : Phys → ℝ} (hv : ContDiff ℝ ∞ v) : Continuous (gradient v) :=
      (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hv.continuous_fderiv (by simp))
    exact (((hχ.continuous.measurable.pow_const 2).mul ((hgrad hg).norm.measurable.pow_const 2)).add
      (((hgrad hχ).norm.measurable.pow_const 2).mul (hg.continuous.measurable.pow_const 2))).ennreal_ofReal
  have hsq (y : Phys) : ‖f y‖ ^ 2 = (Complex.re (f y)) ^ 2 + (Complex.im (f y)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hleft (y : Phys) : ENNReal.ofReal (‖f y‖ ^ 2 / ‖y - a‖ ^ 2) =
      A (Complex.re ∘ f) y + A (Complex.im ∘ f) y := by
    rw [hsq, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    rfl
  have hright (y : Phys) :
      ENNReal.ofReal
        (χ y ^ 2 * (‖gradient (Complex.re ∘ f) y‖ ^ 2 + ‖gradient (Complex.im ∘ f) y‖ ^ 2) +
          ‖gradient χ y‖ ^ 2 * ‖f y‖ ^ 2) =
      E (Complex.re ∘ f) y + E (Complex.im ∘ f) y := by
    rw [hsq]
    unfold E
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [Function.comp_apply]
    ring
  simp_rw [hleft, hright]
  rw [lintegral_add_left (hA hre), lintegral_add_left (hE hre), mul_add]
  exact add_le_add (hardy_inverseSquare_cutoff hU hχ hre hχcs hone a)
    (hardy_inverseSquare_cutoff hU hχ him hχcs hone a)

/-- The two finite position-law estimates pass to countable mixtures with the
same constant. The mixture coefficient multiplies each single-state term once. -/
theorem hardy_spectator_countable_mixture {ι : Type*} (weight fixed relative energy : ι → ℝ≥0∞)
    {C : ℝ≥0∞} (hfixed : ∀ r, fixed r ≤ C * energy r)
    (hrelative : ∀ r, relative r ≤ C * energy r) :
    (∑' r, weight r * fixed r) ≤ C * (∑' r, weight r * energy r) ∧
    (∑' r, weight r * relative r) ≤ C * (∑' r, weight r * energy r) := by
  constructor
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun r => (mul_le_mul_right (hfixed r) _).trans_eq (by ac_rfl)
  · rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun r => (mul_le_mul_right (hrelative r) _).trans_eq (by ac_rfl)


private theorem lintegral_hardy_tag {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] {N : ℕ} (i : Fin (N + 1)) {F : (Fin (N + 1) → α) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ q, F q ∂Measure.pi (fun _ => μ)) =
      ∫⁻ r, ∫⁻ y, F (i.insertNth y r) ∂μ ∂Measure.pi (fun _ : Fin N => μ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) i).symm
  have hpres := (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ) i).symm _
  rw [hpres.lintegral_map_equiv F e]
  exact lintegral_prod_symm' (F ∘ e) (hF.comp e.measurable)

private def hardyPole (a y : Phys) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y - a‖ ^ 2)⁻¹

private theorem measurable_hardyPole {α : Type*} [MeasurableSpace α] {a y : α → Phys}
    (ha : Measurable a) (hy : Measurable y) : Measurable fun q => hardyPole (a q) (y q) :=
  ((((hy.sub ha).norm.pow_const 2).inv).ennreal_ofReal)

private theorem hardySpectators_insertNth {α : Type*} {N : ℕ} (i : Fin (N + 1)) (U : Set Phys)
    (p : α → Phys) (r : Fin N → α) (a b : α) :
    hardySpectators U (p ∘ i.insertNth a r) i =
      hardySpectators U (p ∘ i.insertNth b r) i := by
  classical
  ext j
  by_cases hj : j = i
  · simp [hardySpectators, hj]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [hardySpectators, Fin.succAbove_ne]

private theorem measurable_hardySpectators_card {α : Type*} [MeasurableSpace α] {ι : Type*}
    [Fintype ι] {p : α → Phys} (hp : Measurable p) {U : Set Phys} (hU : MeasurableSet U) (i : ι) :
    Measurable fun q : ι → α => (hardySpectators U (p ∘ q) i).card := by
  classical
  have hf (q : ι → α) : (hardySpectators U (p ∘ q) i).card =
      ∑ j : ι, if j ≠ i ∧ p (q j) ∈ U then (1 : ℕ) else 0 := by
    rw [Finset.card_eq_sum_ones]
    have hfin : hardySpectators U (p ∘ q) i = Finset.univ.filter (fun j => j ≠ i ∧ p (q j) ∈ U) := by
      ext j
      simp [hardySpectators]
    rw [hfin, Finset.sum_filter]
  simp_rw [hf]
  apply Finset.measurable_fun_sum
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · have hset : MeasurableSet {q : ι → α | j ≠ i ∧ p (q j) ∈ U} := by
      have he : {q : ι → α | j ≠ i ∧ p (q j) ∈ U} = (fun q : ι → α => p (q j)) ⁻¹' U := by
        ext q
        simp [hj]
      rw [he]
      exact hU.preimage (hp.comp (measurable_pi_apply (X := fun _ : ι => α) j))
    exact Measurable.ite hset measurable_const measurable_const


private theorem sector_hardy_from_tag_slices {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Nonempty α] {N : ℕ} {p : α → Phys} (hp : Measurable p)
    {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U) (hKU : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) (x : Phys)
    {density : (Fin (N + 1) → α) → ℝ≥0∞} (hd : Measurable density)
    {energy : Fin (N + 1) → (Fin (N + 1) → α) → ℝ≥0∞}
    (he : ∀ i, Measurable (energy i))
    (hslice : ∀ (i : Fin (N + 1)) (r : Fin N → α) (a : Phys),
      (∫⁻ y, (p ⁻¹' U).indicator (fun y =>
        hardyPole a (p y) * density (i.insertNth y r)) y ∂μ) ≤
        8 * (∫⁻ y, energy i (i.insertNth y r) ∂μ)) :
    let ν := Measure.pi (fun _ : Fin (N + 1) => μ)
    let C := ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3)
    let W q i := hardySpectatorWeight ε (hardySpectators U (p ∘ q) i).card
    ((∫⁻ q, (∑ i ∈ hardyWindowTags K (p ∘ q), W q i *
      (∑ j ∈ hardySpectators U (p ∘ q) i, hardyPole x (p (q j)))) * density q ∂ν) ≤
      (8 * C) * (∫⁻ q, ∑ i, energy i q ∂ν)) ∧
    ((∫⁻ q, (∑ i ∈ hardyWindowTags K (p ∘ q), W q i *
      (∑ j ∈ hardySpectators U (p ∘ q) i, hardyPole (p (q j)) (p (q i)))) * density q ∂ν) ≤
      (8 * C) * (∫⁻ q, ∑ i, energy i q ∂ν)) := by
  classical
  dsimp only
  let ν := Measure.pi (fun _ : Fin (N + 1) => μ)
  let C := ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3)
  let tagSet (V : Set Phys) (i : Fin (N + 1)) := {q : Fin (N + 1) → α | p (q i) ∈ V}
  have htag {V : Set Phys} (hV : MeasurableSet V) (i : Fin (N + 1)) :
      MeasurableSet (tagSet V i) := hV.preimage (hp.comp (measurable_pi_apply (X := fun _ : Fin (N + 1) => α) i))
  let fixed i := (tagSet U i).indicator (fun q => hardyPole x (p (q i)) * density q)
  have hfixed i : Measurable (fixed i) :=
    ((measurable_hardyPole measurable_const (hp.comp (measurable_pi_apply (X := fun _ : Fin (N + 1) => α) i))).mul hd).indicator
      (htag hU i)
  have ht i : (∫⁻ q, fixed i q ∂ν) ≤ 8 * (∫⁻ q, energy i q ∂ν) := by
    rw [lintegral_hardy_tag i (hfixed i), lintegral_hardy_tag i (he i)]
    calc
      _ ≤ ∫⁻ r, 8 * (∫⁻ y, energy i (i.insertNth y r) ∂μ) ∂Measure.pi (fun _ : Fin N => μ) := by
        apply lintegral_mono
        intro r
        apply (le_of_eq (lintegral_congr fun y => ?_)).trans (hslice i r x)
        simp [fixed, tagSet, Set.indicator, Fin.insertNth_apply_same]
      _ = _ := lintegral_const_mul' _ _ (by norm_num)
  constructor
  · calc
      _ ≤ ∫⁻ q, C * (∑ j, fixed j q) ∂ν := by
        apply lintegral_mono
        intro q
        apply ((mul_le_mul_left (hardySpectator_fixedCenter_pointwise hKU (p ∘ q) hε
          (fun j => hardyPole x (p (q j)))) (density q))).trans_eq
        simp only [fixed, tagSet, hardyWindowTags, Finset.sum_filter, mul_assoc,
          Finset.sum_mul, Set.indicator, Set.mem_ofPred_eq, Function.comp_apply]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = C * (∑ j, ∫⁻ q, fixed j q ∂ν) := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hfixed j),
          lintegral_finsetSum _ fun j _ => hfixed j]
      _ ≤ C * (∑ j, 8 * (∫⁻ q, energy j q ∂ν)) := by
        exact mul_le_mul_right (Finset.sum_le_sum fun j _ => ht j) _
      _ = _ := by rw [← Finset.mul_sum, ← lintegral_finsetSum _ (fun j _ => he j), ← mul_assoc, mul_comm C]
  · let pair (i j : Fin (N + 1)) q := hardyPole (p (q j)) (p (q i)) * density q
    let rel (i : Fin (N + 1)) := (tagSet K i).indicator fun q =>
      hardySpectatorWeight ε (hardySpectators U (p ∘ q) i).card *
        (∑ j ∈ hardySpectators U (p ∘ q) i, pair i j q)
    have hW i : Measurable fun q : Fin (N + 1) → α =>
        hardySpectatorWeight ε (hardySpectators U (p ∘ q) i).card :=
      (Measurable.of_discrete (f := hardySpectatorWeight ε)).comp (measurable_hardySpectators_card hp hU i)
    have hj i j : Measurable (pair i j) :=
      (measurable_hardyPole (hp.comp (measurable_pi_apply (X := fun _ : Fin (N + 1) => α) j)) (hp.comp (measurable_pi_apply (X := fun _ : Fin (N + 1) => α) i))).mul hd
    have hrelexpand i q :
        rel i q = (tagSet K i).indicator (fun q =>
          hardySpectatorWeight ε (hardySpectators U (p ∘ q) i).card *
            (∑ j ∈ Finset.univ.erase i, (tagSet U j).indicator (pair i j) q)) q := by
      unfold rel
      by_cases hi : q ∈ tagSet K i
      · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
        have hfin : hardySpectators U (p ∘ q) i =
            (Finset.univ.erase i).filter fun j => q ∈ tagSet U j := by
          ext j
          simp [hardySpectators, tagSet, and_comm]
        conv_lhs => enter [2, 1]; rw [hfin]
        rw [Finset.sum_filter]
        rfl
      · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
    have hrel i : Measurable (rel i) := by
      rw [show rel i = _ from funext (hrelexpand i)]
      apply Measurable.indicator _ (htag hK i)
      exact (hW i).mul (Finset.measurable_fun_sum _ fun j _ => (hj i j).indicator (htag hU j))
    have hfreeze i : (∫⁻ q, rel i q ∂ν) ≤ (8 * C) * (∫⁻ q, energy i q ∂ν) := by
      rw [lintegral_hardy_tag i (hrel i), lintegral_hardy_tag i (he i)]
      calc
        _ ≤ ∫⁻ r, (8 * C) * (∫⁻ y, energy i (i.insertNth y r) ∂μ)
            ∂Measure.pi (fun _ : Fin N => μ) := by
          apply lintegral_mono
          intro r
          let q₀ : Fin (N + 1) → α := i.insertNth (Classical.choice (inferInstance : Nonempty α)) r
          let J := hardySpectators U (p ∘ q₀) i
          let W := hardySpectatorWeight ε J.card
          let F (j : Fin (N + 1)) := (p ⁻¹' U).indicator (fun y =>
            hardyPole (p (q₀ j)) (p y) * density (i.insertNth y r))
          let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) i).symm
          have hIns : Measurable (fun y : α => (i.insertNth y r : Fin (N + 1) → α)) :=
            e.measurable.comp (measurable_id.prodMk (measurable_const (a := r)))
          have hF j : Measurable (F j) :=
            ((measurable_hardyPole measurable_const hp).mul (hd.comp hIns)).indicator (hU.preimage hp)
          have hb (y : α) : rel i (i.insertNth y r) ≤ W * (∑ j ∈ J, F j y) := by
            have hJ := hardySpectators_insertNth i U p r y (Classical.choice (inferInstance : Nonempty α))
            by_cases hy : p y ∈ K
            · have hy' : i.insertNth y r ∈ tagSet K i := by
                simpa [tagSet, Fin.insertNth_apply_same] using hy
              unfold rel
              rw [Set.indicator_of_mem hy', hJ]
              apply mul_le_mul_right
              apply Finset.sum_le_sum
              intro j hj
              have hj' : j ≠ i := ((mem_hardySpectators U (p ∘ q₀) i j).mp hj).1
              obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj'
              simp [pair, F, Set.indicator_of_mem (show y ∈ p ⁻¹' U from hKU hy),
                q₀, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            · have hy' : i.insertNth y r ∉ tagSet K i := by
                simpa [tagSet, Fin.insertNth_apply_same] using hy
              unfold rel
              rw [Set.indicator_of_notMem hy']
              exact zero_le
          have hcount : W * (J.card : ℝ≥0∞) ≤ C := by
            rw [mul_comm]
            exact (mul_le_mul_left (le_self_add (a := (J.card : ℝ≥0∞)) (b := 1)) _).trans
              (hardySpectatorWeight_count_le hε J.card)
          calc
            _ ≤ ∫⁻ y, W * (∑ j ∈ J, F j y) ∂μ := lintegral_mono hb
            _ = W * (∑ j ∈ J, ∫⁻ y, F j y ∂μ) := by
              rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun j _ => hF j),
                lintegral_finsetSum _ fun j _ => hF j]
            _ ≤ W * ((J.card : ℝ≥0∞) * (8 * (∫⁻ y, energy i (i.insertNth y r) ∂μ))) := by
              apply mul_le_mul_right
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_le_sum fun j _ => hslice i r (p (q₀ j))
            _ = (8 * (W * (J.card : ℝ≥0∞))) * (∫⁻ y, energy i (i.insertNth y r) ∂μ) := by ac_rfl
            _ ≤ _ := mul_le_mul_left (mul_le_mul_right hcount _) _
        _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top).ne
    have hsum q :
        (∑ i ∈ hardyWindowTags K (p ∘ q),
          hardySpectatorWeight ε (hardySpectators U (p ∘ q) i).card *
            (∑ j ∈ hardySpectators U (p ∘ q) i, hardyPole (p (q j)) (p (q i)))) * density q =
          ∑ i, rel i q := by
      rw [Finset.sum_mul]
      simp only [rel, tagSet, hardyWindowTags, Finset.sum_filter, Set.indicator, Set.mem_ofPred_eq,
        Function.comp_apply]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp [pair, mul_assoc, Finset.sum_mul]
    simp_rw [hsum]
    rw [lintegral_finsetSum _ (fun i _ => hrel i), lintegral_finsetSum _ (fun i _ => he i),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hfreeze i


private def hardyChartCube (b : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {θ | ∀ k, θ k ∈ Set.Ioc (b k) (b k + 1)}

private theorem measurableSet_hardyChartCube (b : Fin 3 → ℝ) : MeasurableSet (hardyChartCube b) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

/-- A fundamental physical chart from a translated unit cube in reduced coordinates. -/
def hardyChartRegion (S : Lattice) (b : Fin 3 → ℝ) : Set Phys :=
  fromCoord S '' hardyChartCube b

/-- The physical representative of a cell point in the chosen chart. -/
def hardyChartPosition (S : Lattice) (b : Fin 3 → ℝ) (θ : Cell) : Phys :=
  fromCoord S (UnitAddTorus.measurableEquivPiIoc b θ).val

theorem hardyChartPosition_mem (S : Lattice) (b : Fin 3 → ℝ) (θ : Cell) :
    hardyChartPosition S b θ ∈ hardyChartRegion S b :=
  ⟨_, (UnitAddTorus.measurableEquivPiIoc b θ).property, rfl⟩

private theorem measurableSet_hardyChartRegion (S : Lattice) (b : Fin 3 → ℝ) :
    MeasurableSet (hardyChartRegion S b) :=
  (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr (measurableSet_hardyChartCube b)

private theorem hardyChartPosition_lift (S : Lattice) (b : Fin 3 → ℝ) {y : Phys}
    (hy : y ∈ hardyChartRegion S b) :
    hardyChartPosition S b (S.lift id y) = y := by
  obtain ⟨θ, hθ, rfl⟩ := hy
  let e := UnitAddTorus.measurableEquivPiIoc b
  have he : S.lift id (fromCoord S θ) = e.symm ⟨θ, hθ⟩ := by
    change toCell (toCoord S (fromCoord S θ)) = toCell θ
    rw [toCoord_fromCoord]
  rw [he]
  exact congrArg (fun z : hardyChartCube b => fromCoord S z.val) (e.apply_symm_apply ⟨θ, hθ⟩)

theorem lift_hardyChartPosition (S : Lattice) (b : Fin 3 → ℝ) (θ : Cell) :
    S.lift id (hardyChartPosition S b θ) = θ := by
  let e := UnitAddTorus.measurableEquivPiIoc b
  have h : S.lift id (hardyChartPosition S b θ) = e.symm (e θ) := by
    change toCell (toCoord S (fromCoord S (e θ).val)) = toCell (e θ).val
    rw [toCoord_fromCoord]
  exact h.trans (e.symm_apply_apply θ)

theorem measurePreserving_hardyChartPosition (S : Lattice) (b : Fin 3 → ℝ) :
    MeasurePreserving (hardyChartPosition S b) (cellMeasure S)
      ((volume : Measure Phys).restrict (hardyChartRegion S b)) := by
  let e := UnitAddTorus.measurableEquivPiIoc b
  let k := coordMeasurableEquiv S
  let m : Measure (Fin 3 → ℝ) := volume
  have hsub : MeasurePreserving (Subtype.val : hardyChartCube b → Fin 3 → ℝ)
      (m.comap Subtype.val) (m.restrict (hardyChartCube b)) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe (measurableSet_hardyChartCube b) _⟩
  have her : MeasurePreserving (fun θ : Cell => (e θ).val) μcell (m.restrict (hardyChartCube b)) :=
    hsub.comp (UnitAddTorus.measurePreserving_equivPiIoc b)
  have hk : Measure.map k (m.restrict (hardyChartCube b)) =
      (ENNReal.ofReal S.vol⁻¹) • (volume : Measure Phys).restrict (hardyChartRegion S b) := by
    ext t ht
    have hpre : k ⁻¹' t ∩ hardyChartCube b = k ⁻¹' (t ∩ hardyChartRegion S b) := by
      ext x
      change (k x ∈ t ∧ x ∈ hardyChartCube b) ↔ (k x ∈ t ∧ k x ∈ k '' hardyChartCube b)
      constructor
      · rintro ⟨htx, hcx⟩
        exact ⟨htx, x, hcx, rfl⟩
      · rintro ⟨htx, z, hcz, hx⟩
        exact ⟨htx, (k.injective hx) ▸ hcz⟩
    rw [Measure.map_apply k.measurable ht, Measure.restrict_apply (k.measurable ht), hpre,
      ← Measure.map_apply k.measurable (ht.inter (measurableSet_hardyChartRegion S b))]
    change (Measure.map (fromCoord S) volume) (t ∩ hardyChartRegion S b) = _
    rw [map_fromCoord_volume, smul_apply, smul_apply, Measure.restrict_apply ht]
    rfl
  have hscale : ENNReal.ofReal S.vol * ENNReal.ofReal S.vol⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (vol_pos S).le, mul_inv_cancel₀ (vol_pos S).ne', ENNReal.ofReal_one]
  refine ⟨k.measurable.comp her.measurable, ?_⟩
  have hcomp : hardyChartPosition S b = k ∘ (fun θ : Cell => (e θ).val) := rfl
  rw [hcomp, cellMeasure, Measure.map_smul,
    ← Measure.map_map k.measurable her.measurable, her.map_eq, hk, smul_smul, hscale, one_smul]
  exact (k.measurable.comp her.measurable).aemeasurable


private def hardyPhysicalSlice {N : ℕ} (S : Lattice) (i : Fin (N + 1))
    (r : Fin N → Cell × Fin 2) (s : Fin 2) (y : Phys) : SectorConfig (N + 1) :=
  i.insertNth (S.lift id y, s) r

private theorem hardyPhysicalSlice_shift {N : ℕ} (S : Lattice) (i : Fin (N + 1))
    (r : Fin N → Cell × Fin 2) (s : Fin 2) (y : Phys) (j : Fin 3) (t : ℝ) :
    hardyPhysicalSlice S i r s (y + t • EuclideanSpace.single j 1) =
      sectorDisplace S (sectorAxis i j t) (hardyPhysicalSlice S i r s y) := by
  classical
  have hadd (a c : Phys) : toCoord S (a + c) = toCoord S a + toCoord S c := by
    unfold toCoord
    exact Matrix.mulVec_add _ _ _
  have hz : toCell (toCoord S (0 : Phys)) = 0 := by
    ext k
    simp [toCell, toCoord, Matrix.mulVec, dotProduct]
  have hcell (a c : Phys) :
      toCell (toCoord S (a + c)) = toCell (toCoord S a) + toCell (toCoord S c) := by
    rw [hadd]
    ext k
    exact AddCircle.coe_add _ _ _
  funext k
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
  · simp only [hardyPhysicalSlice, sectorDisplace, Fin.insertNth_apply_same,
      sectorAxis, Pi.single_eq_same]
    change (toCell (toCoord S (y + t • EuclideanSpace.single j 1)), s) =
      (toCell (toCoord S (t • EuclideanSpace.single j 1)) + toCell (toCoord S y), s)
    rw [hcell, add_comm]
  · simp [hardyPhysicalSlice, sectorDisplace, sectorAxis, hz]

private theorem hardyPhysicalSlice_gradSq {N : ℕ} (S : Lattice)
    {u : C(SectorConfig (N + 1), ℂ)} {d : Fin (N + 1) → Fin 3 → C(SectorConfig (N + 1), ℂ)}
    (hd : HasSectorPhysicalGradient S u d) (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2)
    (s : Fin 2) (y : Phys) (hf : ContDiff ℝ ∞ fun z => u (hardyPhysicalSlice S i r s z)) :
    let f := fun z => u (hardyPhysicalSlice S i r s z)
    ‖gradient (Complex.re ∘ f) y‖ ^ 2 + ‖gradient (Complex.im ∘ f) y‖ ^ 2 =
      ∑ j, ‖d i j (hardyPhysicalSlice S i r s y)‖ ^ 2 := by
  let f := fun z => u (hardyPhysicalSlice S i r s z)
  dsimp only
  have ha (j : Fin 3) : HasDerivAt (fun t : ℝ => f (y + t • EuclideanSpace.single j 1))
      (d i j (hardyPhysicalSlice S i r s y)) 0 := by
    simp_rw [f, hardyPhysicalSlice_shift]
    have hz : sectorDisplace S (sectorAxis i j 0) (hardyPhysicalSlice S i r s y) =
        hardyPhysicalSlice S i r s y := by
      rw [← hardyPhysicalSlice_shift]
      simp
    simpa only [hz] using hd i j (hardyPhysicalSlice S i r s y) 0
  have hcoord (L : ℂ →L[ℝ] ℝ) (j : Fin 3) :
      gradient (L ∘ f) y j = L (d i j (hardyPhysicalSlice S i r s y)) := by
    let v := EuclideanSpace.single j (1 : ℝ)
    have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 :=
      by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hf' := ((L.contDiff.comp hf).differentiable (by simp) y).hasFDerivAt
    have hf'' : HasFDerivAt (L ∘ f) (fderiv ℝ (L ∘ f) y) (y + (0 : ℝ) • v) := by
      simpa using hf'
    have hh := hf''.comp_hasDerivAt 0 hline
    have hdir := hh.unique (L.hasFDerivAt.comp_hasDerivAt 0 (ha j))
    have hinner := inner_gradient_left (f := L ∘ f) (x := y) (y := v)
    rw [← hinner, EuclideanSpace.inner_single_right] at hdir
    simpa [v] using hdir
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (gradient (Complex.reCLM ∘ f) y j) ^ 2 + (gradient (Complex.imCLM ∘ f) y j) ^ 2 = _
  rw [hcoord Complex.reCLM, hcoord Complex.imCLM, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  ring

private theorem hardyPole_mul_norm_sq (a y : Phys) (z : ℂ) :
    hardyPole a y * ENNReal.ofReal (‖z‖ ^ 2) = ENNReal.ofReal (‖z‖ ^ 2 / ‖y - a‖ ^ 2) := by
  rw [hardyPole, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_comm]

private def hardyLocalEnergy {N : ℕ} (χ : Phys → ℝ) (U : Set Phys)
    (pos : SectorConfig N → Fin N → Phys) (u : SectorConfig N → ℂ)
    (d : Fin N → Fin 3 → SectorConfig N → ℂ) (i : Fin N) (q : SectorConfig N) : ℝ≥0∞ :=
  ENNReal.ofReal (χ (pos q i) ^ 2 * (∑ j, ‖d i j q‖ ^ 2) +
    (‖gradient χ (pos q i)‖ ^ 2 + U.indicator (fun _ => (1 : ℝ)) (pos q i)) * ‖u q‖ ^ 2)

private theorem measurable_hardyLocalEnergy {N : ℕ} {χ : Phys → ℝ} {U : Set Phys}
    (hχ : ContDiff ℝ ∞ χ) (hU : MeasurableSet U)
    {pos : SectorConfig N → Fin N → Phys} (hp : ∀ i, Measurable fun q => pos q i)
    {u : SectorConfig N → ℂ} (hu : Measurable u)
    {d : Fin N → Fin 3 → SectorConfig N → ℂ} (hd : ∀ i j, Measurable (d i j)) (i : Fin N) :
    Measurable (hardyLocalEnergy χ U pos u d i) := by
  have hg : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  apply Measurable.ennreal_ofReal
  exact (((hχ.continuous.measurable.comp (hp i)).pow_const 2).mul
    (Finset.measurable_fun_sum _ fun j _ => (hd i j).norm.pow_const 2)).add
    (((((hg.measurable.comp (hp i)).norm.pow_const 2).add
      ((measurable_const.indicator hU).comp (hp i)))).mul (hu.norm.pow_const 2))


private theorem hardy_sector_slice {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    {U : Set Phys} (hU : MeasurableSet U) (hUD : U ⊆ hardyChartRegion S b)
    {χ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    {u : C(SectorConfig (N + 1), ℂ)} {d : Fin (N + 1) → Fin 3 → C(SectorConfig (N + 1), ℂ)}
    (hd : HasSectorPhysicalGradient S u d) (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2)
    (hsmooth : ∀ s : Fin 2, ContDiff ℝ ∞ fun z => u (hardyPhysicalSlice S i r s z)) (a : Phys) :
    let p := hardyChartPosition S b ∘ (Prod.fst : Cell × Fin 2 → Cell)
    let E := hardyLocalEnergy χ U (fun q j => p (q j)) u (fun j k => d j k) i
    (∫⁻ y, (p ⁻¹' U).indicator (fun t =>
      hardyPole a (p t) * ENNReal.ofReal (‖u (i.insertNth t r)‖ ^ 2)) y ∂spaceSpinMeasure S) ≤
      8 * (∫⁻ y, E (i.insertNth y r) ∂spaceSpinMeasure S) := by
  dsimp only
  let P := hardyChartPosition S b
  let D := hardyChartRegion S b
  let p := P ∘ (Prod.fst : Cell × Fin 2 → Cell)
  let E := hardyLocalEnergy χ U (fun q j => p (q j)) u (fun j k => d j k) i
  let L := (p ⁻¹' U).indicator (fun t =>
    hardyPole a (p t) * ENNReal.ofReal (‖u (i.insertNth t r)‖ ^ 2))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Cell × Fin 2) i).symm
  have hI : Measurable (fun t : Cell × Fin 2 =>
      (i.insertNth t r : SectorConfig (N + 1))) :=
    e.measurable.comp (measurable_id.prodMk (measurable_const (a := r)))
  have hP := measurePreserving_hardyChartPosition S b
  have hp : Measurable p := hP.measurable.comp measurable_fst
  have hL : Measurable L :=
    ((measurable_hardyPole measurable_const hp).mul
      (((u.continuous.measurable.comp hI).norm.pow_const 2).ennreal_ofReal)).indicator (hU.preimage hp)
  have hE : Measurable E :=
    measurable_hardyLocalEnergy hχ hU
      (fun j => hp.comp (measurable_pi_apply (X := fun _ : Fin (N + 1) => Cell × Fin 2) j))
      u.continuous.measurable (fun j k => (d j k).continuous.measurable) i
  change (∫⁻ y, L y ∂(cellMeasure S).prod Measure.count) ≤
    8 * (∫⁻ y, E (i.insertNth y r) ∂(cellMeasure S).prod Measure.count)
  have hEI : Measurable (fun t : Cell × Fin 2 => E (i.insertNth t r)) :=
    hE.comp hI
  rw [lintegral_prod_symm' _ hL, lintegral_prod_symm' _ hEI,
    ← lintegral_const_mul' 8 _ (by norm_num)]
  apply lintegral_mono
  intro s
  let f := fun y => u (hardyPhysicalSlice S i r s y)
  let A : Phys → ℝ≥0∞ := fun y => ENNReal.ofReal (‖f y‖ ^ 2 / ‖y - a‖ ^ 2)
  let Q : Phys → ℝ≥0∞ := fun y => ENNReal.ofReal
    (χ y ^ 2 * (‖gradient (Complex.re ∘ f) y‖ ^ 2 + ‖gradient (Complex.im ∘ f) y‖ ^ 2) +
      ‖gradient χ y‖ ^ 2 * ‖f y‖ ^ 2)
  have hleft (θ : Cell) : L (θ, s) = U.indicator A (P θ) := by
    have hi : hardyPhysicalSlice S i r s (P θ) = i.insertNth (θ, s) r := by
      unfold hardyPhysicalSlice
      rw [lift_hardyChartPosition]
    by_cases hθ : P θ ∈ U
    · unfold L
      rw [Set.indicator_of_mem (show (θ, s) ∈ p ⁻¹' U from hθ),
        Set.indicator_of_mem hθ]
      simp only [p, Function.comp_apply]
      rw [hardyPole_mul_norm_sq]
      simp [A, f, hi]
    · unfold L
      rw [Set.indicator_of_notMem (show (θ, s) ∉ p ⁻¹' U from hθ), Set.indicator_of_notMem hθ]
  have hright (θ : Cell) : Q (P θ) ≤ E (i.insertNth (θ, s) r) := by
    have hi : hardyPhysicalSlice S i r s (P θ) = i.insertNth (θ, s) r := by
      unfold hardyPhysicalSlice
      rw [lift_hardyChartPosition]
    have hgrad := hardyPhysicalSlice_gradSq S hd i r s (P θ) (hsmooth s)
    dsimp only at hgrad
    unfold Q
    rw [hgrad, hi]
    unfold E hardyLocalEnergy
    simp only [Fin.insertNth_apply_same, p, Function.comp_apply, f, hi]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hzero (y : Phys) (hy : y ∉ D) : Q y = 0 := by
    have hχz : χ y = 0 := Function.notMem_support.mp fun h => hy (hχD (subset_tsupport _ h))
    have hgz : gradient χ y = 0 := by
      have hz : fderiv ℝ χ y = 0 := fderiv_of_notMem_tsupport ℝ fun h => hy (hχD h)
      simp [gradient, hz]
    simp [Q, hχz, hgz]
  have hAm : Measurable A := ((hsmooth s).continuous.measurable.norm.pow_const 2 |>.div
    ((continuous_id.sub continuous_const).norm.measurable.pow_const 2)).ennreal_ofReal
  have hQm : Measurable Q := by
    have hg {g : Phys → ℝ} (h : ContDiff ℝ ∞ g) : Continuous (gradient g) :=
      (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (h.continuous_fderiv (by simp))
    have hre : ContDiff ℝ ∞ (Complex.re ∘ f) := Complex.reCLM.contDiff.comp (hsmooth s)
    have him : ContDiff ℝ ∞ (Complex.im ∘ f) := Complex.imCLM.contDiff.comp (hsmooth s)
    exact (((hχ.continuous.measurable.pow_const 2).mul
      (((hg hre).norm.measurable.pow_const 2).add ((hg him).norm.measurable.pow_const 2))).add
      (((hg hχ).norm.measurable.pow_const 2).mul
        ((hsmooth s).continuous.norm.measurable.pow_const 2))).ennreal_ofReal
  calc
    _ = ∫⁻ y in U, A y := by
      simp_rw [hleft]
      rw [hP.lintegral_comp (hAm.indicator hU), lintegral_indicator hU,
        Measure.restrict_restrict hU, Set.inter_eq_left.mpr hUD]
    _ ≤ 8 * (∫⁻ y, Q y) := hardy_inverseSquare_cutoff_complex hU hχ (hsmooth s) hχc hone a
    _ = 8 * (∫⁻ θ, Q (P θ) ∂cellMeasure S) := by
      rw [hP.lintegral_comp hQm, ← lintegral_indicator (measurableSet_hardyChartRegion S b)]
      congr 1
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ D
      · exact (Set.indicator_of_mem hy _).symm
      · rw [Set.indicator_of_notMem hy, hzero y hy]
    _ ≤ _ := mul_le_mul_right (lintegral_mono hright) _


/-- The two-tag observable with either an inserted center or the distinguished
tag as center. The position-law density is applied when the observable is integrated. -/
def hardyPairObservable {ι : Type*} [Fintype ι] (ε : ℝ) (K U : Set Phys)
    (pos : ι → Phys) (center : ι → Phys) : ℝ≥0∞ :=
  ∑ i ∈ hardyWindowTags K pos, hardySpectatorWeight ε (hardySpectators U pos i).card *
    (∑ j ∈ hardySpectators U pos i, hardyPole (center i) (pos j))

private theorem hardyPairObservable_relative {ι : Type*} [Fintype ι] (ε : ℝ) (K U : Set Phys)
    (pos : ι → Phys) :
    hardyPairObservable ε K U pos pos =
      ∑ i ∈ hardyWindowTags K pos, hardySpectatorWeight ε (hardySpectators U pos i).card *
        (∑ j ∈ hardySpectators U pos i, hardyPole (pos j) (pos i)) := by
  unfold hardyPairObservable
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun t : ℝ => ENNReal.ofReal (t ^ 2)⁻¹) (norm_sub_rev (pos j) (pos i))

/-- The localized kinetic and mass budget on the ordered space–spin sector. -/
def hardySectorBudget {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (χ : Phys → ℝ) (U : Set Phys)
    (u : SectorConfig N → ℂ) (d : Fin N → Fin 3 → SectorConfig N → ℂ) : ℝ≥0∞ :=
  ∫⁻ q, ∑ i, hardyLocalEnergy χ U (fun q i => hardyChartPosition S b (q i).1) u d i q
    ∂fermionConfigMeasure S N

/-- Both spectator bounds on a smooth periodic sector, using physical volume
and Cartesian derivatives. The bounds hold at every inserted point. -/
theorem spectator_two_hardy_bounds_core {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U) (hKU : K ⊆ U)
    (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    {u : C(SectorConfig (N + 1), ℂ)} {d : Fin (N + 1) → Fin 3 → C(SectorConfig (N + 1), ℂ)}
    (hd : HasSectorPhysicalGradient S u d)
    (hsmooth : ∀ (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2) (s : Fin 2),
      ContDiff ℝ ∞ fun z => u (hardyPhysicalSlice S i r s z))
    {ε : ℝ} (hε : 0 < ε) (x : Phys) :
    let C := 8 * ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3)
    let pos (q : SectorConfig (N + 1)) (i : Fin (N + 1)) := hardyChartPosition S b (q i).1
    let Q := hardySectorBudget S b χ U u (fun i j => d i j)
    ((∫⁻ q, hardyPairObservable ε K U (pos q) (fun _ => x) * ENNReal.ofReal (‖u q‖ ^ 2)
      ∂fermionConfigMeasure S (N + 1)) ≤ C * Q) ∧
    ((∫⁻ q, hardyPairObservable ε K U (pos q) (pos q) * ENNReal.ofReal (‖u q‖ ^ 2)
      ∂fermionConfigMeasure S (N + 1)) ≤ C * Q) := by
  let p := hardyChartPosition S b ∘ (Prod.fst : Cell × Fin 2 → Cell)
  have hp : Measurable p := (measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst
  let E : Fin (N + 1) → SectorConfig (N + 1) → ℝ≥0∞ :=
    hardyLocalEnergy χ U (fun q i => p (q i)) (fun q => u q) (fun j k q => d j k q)
  let ρ : SectorConfig (N + 1) → ℝ≥0∞ := fun q => ENNReal.ofReal (‖u q‖ ^ 2)
  have hρ : Measurable ρ := (u.continuous.norm.measurable.pow_const 2).ennreal_ofReal
  have hm : ∀ i, Measurable (E i) :=
    measurable_hardyLocalEnergy hχ hU
      (fun i => hp.comp (measurable_pi_apply (X := fun _ : Fin (N + 1) => Cell × Fin 2) i))
      u.continuous.measurable (fun i j => (d i j).continuous.measurable)
  have hslice (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2) (a : Phys) :
      (∫⁻ y, (p ⁻¹' U).indicator (fun t => hardyPole a (p t) * ρ (i.insertNth t r)) y
        ∂spaceSpinMeasure S) ≤ 8 * (∫⁻ y, E i (i.insertNth y r) ∂spaceSpinMeasure S) :=
    hardy_sector_slice S b hU hUD hχ hχc hχD hone hd i r (hsmooth i r) a
  have h := sector_hardy_from_tag_slices (μ := spaceSpinMeasure S) (N := N)
    (density := ρ) (energy := E) hp hK hU hKU hε x hρ hm hslice
  dsimp only at h ⊢
  constructor
  · exact h.1
  · simp_rw [hardyPairObservable_relative]
    exact h.2


private def hardyMomentumFactor {N : ℕ} (S : Lattice) (i : Fin N) (j : Fin 3)
    (n : SectorFreq N) : ℂ :=
  Complex.I * (S.momentum 0 (n i) j : ℂ)

private def hardyTruncateC {N : ℕ} (S : Lattice) (M : ℕ) (f : SpaceSpinL2 S N) :
    C(SectorConfig N, ℂ) :=
  ∑ s : SectorSpin N, ∑ n ∈ sectorCutoff N M, sectorCoeff S f s n • sectorModeContinuous S s n

private def hardyTruncateGradC {N : ℕ} (S : Lattice) (M : ℕ) (f : SpaceSpinL2 S N)
    (i : Fin N) (j : Fin 3) : C(SectorConfig N, ℂ) :=
  ∑ s : SectorSpin N, ∑ n ∈ sectorCutoff N M,
    (hardyMomentumFactor S i j n * sectorCoeff S f s n) • sectorModeContinuous S s n

private theorem hardyTruncate_hasGradient {N : ℕ} (S : Lattice) (M : ℕ)
    (f : SpaceSpinL2 S N) :
    HasSectorPhysicalGradient S (hardyTruncateC S M f) (hardyTruncateGradC S M f) := by
  intro i j q t
  simp only [hardyTruncateC, hardyTruncateGradC, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  apply HasDerivAt.fun_sum
  intro s _
  apply HasDerivAt.fun_sum
  intro n _
  simpa [hardyMomentumFactor, mul_assoc, mul_left_comm] using
    (sectorMode_classicalGradient S s n i j q t).const_mul (sectorCoeff S f s n)

private theorem hardyModeValue_expansion {N : ℕ} (S : Lattice) (s : SectorSpin N)
    (n : SectorFreq N) (q : SectorConfig N) :
    sectorModeValue S s n q =
      ∏ i, ((constantOrbitalValue S * UnitAddTorus.mFourier (n i) (q i).1) *
        (if (q i).2 = s i then (1 : ℂ) else 0)) := rfl

private theorem hardyTruncate_smoothSlice {N : ℕ} (S : Lattice) (M : ℕ)
    (f : SpaceSpinL2 S (N + 1)) (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2) (s : Fin 2) :
    ContDiff ℝ ∞ (fun y => hardyTruncateC S M f (hardyPhysicalSlice S i r s y)) := by
  simp only [hardyTruncateC, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  apply ContDiff.sum
  intro t _
  apply ContDiff.sum
  intro n _
  apply ContDiff.const_smul
  change ContDiff ℝ ∞ (fun y => sectorModeValue S t n (hardyPhysicalSlice S i r s y))
  simp_rw [hardyModeValue_expansion]
  apply contDiff_prod
  intro k _
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
  · simp only [hardyPhysicalSlice, Fin.insertNth_apply_same]
    exact (contDiff_const.mul (Uniqueness.contDiff_lift_mFourier S (n k))).mul contDiff_const
  · simp only [hardyPhysicalSlice, Fin.insertNth_apply_succAbove]
    exact contDiff_const

private theorem hardyMode_toLp {N : ℕ} (S : Lattice) (s : SectorSpin N) (n : SectorFreq N) :
    continuousSectorLp S (sectorModeContinuous S s n) = sectorMode S s n := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N)
    (sectorModeContinuous S s n)).trans (sectorMode_apply_ae S s n).symm

private theorem hardyTruncate_toLp {N : ℕ} (S : Lattice) (M : ℕ) (f : SpaceSpinL2 S N) :
    continuousSectorLp S (hardyTruncateC S M f) = sectorTruncate S M f := by
  simp only [hardyTruncateC, sectorTruncate, map_sum, map_smul, hardyMode_toLp]

private theorem hardyCutoff_tendsto (N : ℕ) : Filter.Tendsto (sectorCutoff N) Filter.atTop Filter.atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b hab n hn
    exact mem_sectorCutoff.mpr fun i j => (mem_sectorCutoff.mp hn i j).trans (by exact_mod_cast hab)
  · intro n
    let M := ∑ i, ∑ j, (n i j).natAbs
    refine ⟨M, mem_sectorCutoff.mpr fun i j => ?_⟩
    have h : (n i j).natAbs ≤ M :=
      (Finset.single_le_sum (f := fun j => (n i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, (n i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [← Int.natCast_natAbs]
    exact_mod_cast h

/-- The physical Cartesian gradient of an H¹ state, defined by the Fourier
series with the (i p) multiplier. -/
def hardySectorGradient {N : ℕ} (S : Lattice) (f : SpaceSpinL2 S N)
    (i : Fin N) (j : Fin 3) : SpaceSpinL2 S N :=
  ∑ s : SectorSpin N, ∑' n : SectorFreq N,
    (hardyMomentumFactor S i j n * sectorCoeff S f s n) • sectorMode S s n

private theorem hardyMomentumFactor_norm_sq_le {N : ℕ} (S : Lattice) (i : Fin N) (j : Fin 3)
    (n : SectorFreq N) : ‖hardyMomentumFactor S i j n‖ ^ 2 ≤ 1 + 2 * sectorSymbol S n := by
  have h1 : (S.momentum 0 (n i) j) ^ 2 ≤ ∑ k, (S.momentum 0 (n i) k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (S.momentum 0 (n i) k)) (Finset.mem_univ j)
  have h2 : (∑ k, (S.momentum 0 (n i) k) ^ 2) ≤ ∑ l, ∑ k, (S.momentum 0 (n l) k) ^ 2 :=
    Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg (S.momentum 0 (n l) k))
      (Finset.mem_univ i)
  simp only [hardyMomentumFactor, norm_mul, Complex.norm_I, Complex.norm_real, one_mul, Real.norm_eq_abs, sq_abs,
    sectorSymbol, Lattice.kin, Finset.mul_sum]
  have he (a : ℝ) : 2 * (1 / 2 * a ^ 2) = a ^ 2 := by ring
  simp_rw [he]
  linarith [h1.trans h2]

private theorem hardyTruncateGrad_tendsto {N : ℕ} (S : Lattice)
    (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f) (i : Fin N) (j : Fin 3) :
    Filter.Tendsto (fun M => continuousSectorLp S (hardyTruncateGradC S M f i j))
      Filter.atTop (nhds (hardySectorGradient S f i j)) := by
  classical
  have hn (s : SectorSpin N) : Orthonormal ℂ (sectorMode S s) := by
    rw [orthonormal_iff_ite]
    intro n m
    change sectorCoeff S (sectorMode S s m) s n = _
    simp [sectorCoeff_mode]
  let V s n := LinearIsometry.toSpanSingleton ℂ (SpaceSpinL2 S N) ((hn s).norm_eq_one n)
  have hV (s : SectorSpin N) : OrthogonalFamily ℂ (fun _ : SectorFreq N => ℂ) (V s) := by
    intro n m hnm c c'
    simp [V, LinearIsometry.toSpanSingleton_apply, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp (hn s), hnm]
  let c s n := hardyMomentumFactor S i j n * sectorCoeff S f s n
  have hsum (s : SectorSpin N) : Summable fun n => V s n (c s n) := by
    rw [(hV s).summable_iff_norm_sq_summable (c s)]
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hf s)
    intro n
    simp only [c, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hardyMomentumFactor_norm_sq_le S i j n) (sq_nonneg _)
  have h := tendsto_finsetSum (Finset.univ : Finset (SectorSpin N))
    (fun s _ => (hsum s).hasSum.comp (hardyCutoff_tendsto N))
  simpa only [hardyTruncateGradC, map_sum, map_smul,
    hardyMode_toLp, V, LinearIsometry.toSpanSingleton_apply, c, hardySectorGradient,
    Function.comp_apply] using h

private theorem hardy_lintegral_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) :
    (∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp f).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
    (ae_of_all _ fun _ => by positivity)]
  congr 1
  let : InnerProductSpace ℝ ℂ := InnerProductSpace.complexToReal
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private theorem hardy_continuous_weighted_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {a : α → ℝ} (ha : Measurable a) {B : ℝ} (hB : ∀ q, ‖a q‖ ≤ B) :
    (Continuous fun f : Lp ℂ 2 μ =>
      ∫⁻ q, ENNReal.ofReal (a q ^ 2 * ‖f q‖ ^ 2) ∂μ) ∧
    (∀ f : Lp ℂ 2 μ, (∫⁻ q, ENNReal.ofReal (a q ^ 2 * ‖f q‖ ^ 2) ∂μ) < ⊤) := by
  have hm : MemLp a ∞ μ := MemLp.of_bound ha.aestronglyMeasurable B (ae_of_all _ hB)
  let A := hm.toLp a
  let T : Lp ℂ 2 μ → Lp ℂ 2 μ := fun f => A • f
  have hT : Continuous T := by
    apply (show LipschitzWith ‖A‖₊ T from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm]
    change ‖A • f - A • g‖ ≤ ‖A‖ * ‖f - g‖
    have hsub : (A • (f - g) : Lp ℂ 2 μ) = A • f - A • g := by
      rw [sub_eq_add_neg, Lp.add_smul, Lp.smul_neg, sub_eq_add_neg]
    rw [← hsub]
    exact Lp.norm_smul_le A (f - g)
  have heq (f : Lp ℂ 2 μ) :
      (∫⁻ q, ENNReal.ofReal (a q ^ 2 * ‖f q‖ ^ 2) ∂μ) = ENNReal.ofReal (‖T f‖ ^ 2) := by
    rw [← hardy_lintegral_norm_sq (T f)]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_lpSMul (r := 2) A f, hm.coeFn_toLp] with q hq hqa
    rw [show (T f) q = a q • f q from hq.trans (congrArg (· • f q) hqa)]
    simp [mul_pow, Real.norm_eq_abs]
  simp_rw [heq]
  exact ⟨ENNReal.continuous_ofReal.comp (hT.norm.pow 2), fun _ => ENNReal.ofReal_lt_top⟩


private theorem hardy_budget_tendsto {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {U : Set Phys} (hU : MeasurableSet U)
    {uM : ℕ → SpaceSpinL2 S N} {dM : ℕ → Fin N → Fin 3 → SpaceSpinL2 S N}
    {u : SpaceSpinL2 S N} {d : Fin N → Fin 3 → SpaceSpinL2 S N}
    (hu : Tendsto uM atTop (𝓝 u)) (hd : ∀ i j, Tendsto (fun M => dM M i j) atTop (𝓝 (d i j))) :
    Tendsto (fun M => hardySectorBudget S b χ U (uM M) (fun i j => dM M i j))
      atTop (𝓝 (hardySectorBudget S b χ U u (fun i j => d i j))) ∧
    hardySectorBudget S b χ U u (fun i j => d i j) < ⊤ := by
  let pos (i : Fin N) (q : SectorConfig N) := hardyChartPosition S b (q i).1
  have hp (i : Fin N) : Measurable (pos i) :=
    ((measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst).comp
      (measurable_pi_apply (X := fun _ : Fin N => Cell × Fin 2) i)
  let A (i : Fin N) (q : SectorConfig N) := χ (pos i q)
  let B (i : Fin N) (q : SectorConfig N) :=
    Real.sqrt (‖gradient χ (pos i q)‖ ^ 2 + U.indicator (fun _ => (1 : ℝ)) (pos i q))
  have hgrad : Continuous (gradient χ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hχ.continuous_fderiv (by simp))
  have hgc : HasCompactSupport (gradient χ) :=
    hχc.fderiv ℝ |>.comp_left (map_zero (InnerProductSpace.toDual ℝ Phys).symm)
  obtain ⟨a, ha⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨c, hc⟩ := hgc.exists_bound_of_continuous hgrad
  have hb (y : Phys) : 0 ≤ U.indicator (fun _ => (1 : ℝ)) y ∧
      U.indicator (fun _ => (1 : ℝ)) y ≤ 1 := by
    by_cases hy : y ∈ U <;> simp [Set.indicator, hy]
  have hBm (i : Fin N) : Measurable (B i) :=
    (((hgrad.measurable.comp (hp i)).norm.pow_const 2).add
      ((measurable_const.indicator hU).comp (hp i))).sqrt
  have hBd (i : Fin N) (q : SectorConfig N) : ‖B i q‖ ≤ Real.sqrt (c ^ 2 + 1) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hc _) 2) (hb _).2
  let μ := fermionConfigMeasure S N
  let I (w : SectorConfig N → ℝ) (g : SpaceSpinL2 S N) :=
    ∫⁻ q, ENNReal.ofReal (w q ^ 2 * ‖g q‖ ^ 2) ∂μ
  have hAcont (i : Fin N) : Continuous (I (A i)) ∧ ∀ g, I (A i) g < ⊤ :=
    hardy_continuous_weighted_sq (hχ.continuous.measurable.comp (hp i)) (fun q => ha (pos i q))
  have hBcont (i : Fin N) : Continuous (I (B i)) ∧ ∀ g, I (B i) g < ⊤ :=
    hardy_continuous_weighted_sq (hBm i) (hBd i)
  have hexpand (g : SpaceSpinL2 S N) (G : Fin N → Fin 3 → SpaceSpinL2 S N) :
      hardySectorBudget S b χ U g (fun i j => G i j) =
        ∑ i, ((∑ j, I (A i) (G i j)) + I (B i) g) := by
    have hm (i : Fin N) : AEMeasurable
        (hardyLocalEnergy χ U (fun q i => pos i q) g (fun j k => G j k) i) μ := by
      apply (measurable_hardyLocalEnergy hχ hU hp (Lp.stronglyMeasurable g).measurable
        (fun j k => (Lp.stronglyMeasurable (G j k)).measurable) i).aemeasurable
    have hsplit (i : Fin N) (q : SectorConfig N) :
        hardyLocalEnergy χ U (fun q i => pos i q) g (fun j k => G j k) i q =
          (∑ j, ENNReal.ofReal (A i q ^ 2 * ‖G i j q‖ ^ 2)) +
            ENNReal.ofReal (B i q ^ 2 * ‖g q‖ ^ 2) := by
      unfold hardyLocalEnergy B
      rw [Real.sq_sqrt (by have := (hb (pos i q)).1; positivity),
        ENNReal.ofReal_add (by positivity) (by have := (hb (pos i q)).1; positivity)]
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    have hAm (i : Fin N) (j : Fin 3) :
        Measurable fun q => ENNReal.ofReal (A i q ^ 2 * ‖G i j q‖ ^ 2) :=
      (((hχ.continuous.measurable.comp (hp i)).pow_const 2).mul
        ((Lp.stronglyMeasurable (G i j)).measurable.norm.pow_const 2)).ennreal_ofReal
    unfold hardySectorBudget
    rw [lintegral_finsetSum _ (fun i _ => (measurable_hardyLocalEnergy hχ hU hp
      (Lp.stronglyMeasurable g).measurable (fun j k => (Lp.stronglyMeasurable (G j k)).measurable) i))]
    apply Finset.sum_congr rfl
    intro i _
    change (∫⁻ q, hardyLocalEnergy χ U (fun q i => pos i q) g (fun j k => G j k) i q ∂μ) = _
    simp_rw [hsplit]
    rw [lintegral_add_left (Finset.measurable_fun_sum _ fun j _ => hAm i j),
      lintegral_finsetSum _ (fun j _ => hAm i j)]
  simp_rw [hexpand]
  constructor
  · exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
      (hAcont i).1.continuousAt.tendsto.comp (hd i j)).add
        ((hBcont i).1.continuousAt.tendsto.comp hu)
  · exact ENNReal.sum_lt_top.mpr fun i _ =>
      ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun j _ => (hAcont i).2 _, (hBcont i).2 _⟩


private theorem measurable_hardyPairObservable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {ε : ℝ} {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U)
    {pos center : α → ι → Phys} (hp : ∀ i, Measurable fun q => pos q i)
    (hc : ∀ i, Measurable fun q => center q i) :
    Measurable fun q => hardyPairObservable ε K U (pos q) (center q) := by
  classical
  let wk (q : α) (i : ι) := hardySpectatorWeight ε (hardySpectators U (pos q) i).card
  let tag (V : Set Phys) (j : ι) := {q : α | pos q j ∈ V}
  have ht (V : Set Phys) (hV : MeasurableSet V) (i : ι) : MeasurableSet (tag V i) :=
    hV.preimage (hp i)
  let P (i j : ι) := fun q => hardyPole (center q i) (pos q j)
  have hP i j : Measurable (P i j) := measurable_hardyPole (hc i) (hp j)
  have hq : Measurable pos := measurable_pi_iff.mpr hp
  have hw i : Measurable fun q => wk q i :=
    ((Measurable.of_discrete (f := hardySpectatorWeight ε)).comp
      (measurable_hardySpectators_card (measurable_id : Measurable (id : Phys → Phys)) hU i)).comp hq
  have form (q : α) :
      hardyPairObservable ε K U (pos q) (center q) =
      ∑ i, (tag K i).indicator (fun q => wk q i *
        (∑ j ∈ Finset.univ.erase i, (tag U j).indicator (P i j) q)) q := by
    unfold hardyPairObservable hardyWindowTags
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hJ : hardySpectators U (pos q) i =
        (Finset.univ.erase i).filter (fun j => q ∈ tag U j) := by
      ext j
      simp [tag, mem_hardySpectators, and_comm]
    have hpoles : (∑ j ∈ hardySpectators U (pos q) i, P i j q) =
        ∑ j ∈ Finset.univ.erase i, (tag U j).indicator (P i j) q := by
      rw [hJ, Finset.sum_filter]
      rfl
    by_cases hi : pos q i ∈ K
    · rw [Set.indicator_of_mem (show q ∈ tag K i from hi), ite_eq_left hi]
      exact congrArg (wk q i * ·) hpoles
    · rw [Set.indicator_of_notMem (show q ∉ tag K i from hi), ite_eq_right hi]
  simp_rw [form]
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((hw i).mul (Finset.measurable_fun_sum _ fun j _ => (hP i j).indicator (ht U hU j))).indicator
      (ht K hK i)

private theorem hardyPairObservable_ne_top {N : ℕ} (ε : ℝ) (K U : Set Phys)
    (pos center : Fin N → Phys) : hardyPairObservable ε K U pos center ≠ ⊤ := by
  unfold hardyPairObservable hardySpectatorWeight hardyPole
  apply (ENNReal.sum_lt_top.mpr fun i _ => ?_).ne
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.ofReal_lt_top)

private theorem hardy_limit_of_observable_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {uM : ℕ → Lp ℂ 2 μ} {u : Lp ℂ 2 μ} (hu : Tendsto uM atTop (𝓝 u))
    {O : α → ℝ≥0∞} (hO : Measurable O) (hOfin : ∀ q, O q ≠ ⊤)
    {E : ℕ → ℝ≥0∞} {Q C : ℝ≥0∞} (hE : Tendsto E atTop (𝓝 Q)) (hC : C ≠ ⊤)
    (h : ∀ M, (∫⁻ q, O q * ENNReal.ofReal (‖uM M q‖ ^ 2) ∂μ) ≤ C * E M) :
    (∫⁻ q, O q * ENNReal.ofReal (‖u q‖ ^ 2) ∂μ) ≤ C * Q := by
  obtain ⟨φ, hφ, hpt⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let F (M : ℕ) (q : α) := O q * ENNReal.ofReal (‖uM (φ M) q‖ ^ 2)
  have hFm (M : ℕ) : Measurable (F M) := hO.mul
    (((Lp.stronglyMeasurable (uM (φ M))).measurable.norm.pow_const 2).ennreal_ofReal)
  have hq : (fun q => O q * ENNReal.ofReal (‖u q‖ ^ 2)) =ᵐ[μ]
      fun q => liminf (fun M => F M q) atTop := by
    filter_upwards [hpt] with q hptq
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hptq.norm.pow 2)
    exact (ENNReal.Tendsto.const_mul ht (Or.inr (hOfin q))).liminf_eq.symm
  calc
    _ = ∫⁻ q, liminf (fun M => F M q) atTop ∂μ := lintegral_congr_ae hq
    _ ≤ liminf (fun M => ∫⁻ q, F M q ∂μ) atTop := lintegral_liminf_le hFm
    _ ≤ liminf (fun M => C * E (φ M)) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun M => h (φ M))
    _ = C * Q :=
      (ENNReal.Tendsto.const_mul (hE.comp hφ.tendsto_atTop) (Or.inr hC)).liminf_eq


private theorem hardySectorBudget_congr {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (U : Set Phys) {u v : SectorConfig N → ℂ}
    {d e : Fin N → Fin 3 → SectorConfig N → ℂ}
    (hu : u =ᵐ[fermionConfigMeasure S N] v)
    (hd : ∀ i j, d i j =ᵐ[fermionConfigMeasure S N] e i j) :
    hardySectorBudget S b χ U u d = hardySectorBudget S b χ U v e := by
  have h : ∀ᵐ q ∂fermionConfigMeasure S N, ∀ i j, d i j q = e i j q :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hd i j
  apply lintegral_congr_ae
  filter_upwards [hu, h] with q hq hg
  simp [hardyLocalEnergy, hq, hg]

/-- The fixed-center and relative-pole bounds for a single vector in the
physical many-electron H¹ sector. -/
theorem spectator_two_hardy_bounds_state {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U) (hKU : K ⊆ U)
    (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f)
    {ε : ℝ} (hε : 0 < ε) (x : Phys) :
    let C := 8 * ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3)
    let pos (q : SectorConfig N) (i : Fin N) := hardyChartPosition S b (q i).1
    let Q := hardySectorBudget S b χ U f (fun i j => hardySectorGradient S f i j)
    ((∫⁻ q, hardyPairObservable ε K U (pos q) (fun _ => x) * ENNReal.ofReal (‖f q‖ ^ 2)
      ∂fermionConfigMeasure S N) ≤ C * Q) ∧
    ((∫⁻ q, hardyPairObservable ε K U (pos q) (pos q) * ENNReal.ofReal (‖f q‖ ^ 2)
      ∂fermionConfigMeasure S N) ≤ C * Q) := by
  cases N with
  | zero => simp [hardyPairObservable, hardyWindowTags, Finset.univ_eq_empty]
  | succ n =>
    let N := n + 1
    let μ := fermionConfigMeasure S N
    let pos (q : SectorConfig N) (i : Fin N) := hardyChartPosition S b (q i).1
    let C := 8 * ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3)
    let u M := hardyTruncateC S M f
    let d M := hardyTruncateGradC S M f
    let fM M := continuousSectorLp S (u M)
    let DM M (i : Fin N) (j : Fin 3) := continuousSectorLp S (d M i j)
    let Q := hardySectorBudget S b χ U f (fun i j => hardySectorGradient S f i j)
    let EM M := hardySectorBudget S b χ U (fM M) (fun i j => DM M i j)
    have hC : C ≠ ⊤ := (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top).ne
    have hM (M : ℕ) : fM M = sectorTruncate S M f := hardyTruncate_toLp S M f
    have hL2 : Tendsto fM atTop (𝓝 f) :=
      (show fM = _ from funext hM) ▸ sectorTruncate_tendsto_L2 S f
    have hE : Tendsto EM atTop (𝓝 Q) :=
      (hardy_budget_tendsto S b hχ hχc hU hL2 (hardyTruncateGrad_tendsto S f hf)).1
    have hEeq (M : ℕ) : EM M = hardySectorBudget S b χ U (u M) (fun i j => d M i j) :=
      hardySectorBudget_congr S b χ U
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (u M))
        (fun i j => ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (d M i j))
    have haeq (M : ℕ) (O : SectorConfig N → ℝ≥0∞) :
        (∫⁻ q, O q * ENNReal.ofReal (‖fM M q‖ ^ 2) ∂μ) =
          ∫⁻ q, O q * ENNReal.ofReal (‖u M q‖ ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (u M)] with q hq
      exact congrArg (fun z : ℂ => O q * ENNReal.ofReal (‖z‖ ^ 2)) hq
    have hp i : Measurable fun q => pos q i :=
      ((measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst).comp
        (measurable_pi_apply (X := fun _ : Fin N => Cell × Fin 2) i)
    have hSmooth (M : ℕ) := spectator_two_hardy_bounds_core S b hK hU hKU hUD
      hχ hχc hχD hone (hardyTruncate_hasGradient S M f) (hardyTruncate_smoothSlice S M f) hε x
    constructor
    · apply hardy_limit_of_observable_bounds hL2
        (measurable_hardyPairObservable hK hU hp (fun _ => measurable_const))
        (fun q => hardyPairObservable_ne_top ε K U (pos q) _) hE hC
      intro M
      rw [haeq, hEeq]
      exact (hSmooth M).1
    · apply hardy_limit_of_observable_bounds hL2 (measurable_hardyPairObservable hK hU hp hp)
        (fun q => hardyPairObservable_ne_top ε K U (pos q) _) hE hC
      intro M
      rw [haeq, hEeq]
      exact (hSmooth M).2

/-- The two inverse-square estimates for a mixture of H¹ states in the same
sector. The mixture weights occur once, after the position-law integral and
after the configuration integral defining the local kinetic and mass budget. -/
theorem spectator_two_hardy_bounds {N : ℕ} {ι : Type*} [Countable ι] (S : Lattice)
    (b : Fin 3 → ℝ) {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U)
    (hKU : K ⊆ U) (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    (w : ι → ℝ≥0∞) (f : ι → SpaceSpinL2 S N) (hf : ∀ r, sectorMemH1 S (f r))
    (hQ : (∑' r, w r * hardySectorBudget S b χ U (f r)
      (fun i j => hardySectorGradient S (f r) i j)) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    let C := 8 * ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3)
    let pos (q : SectorConfig N) (i : Fin N) := hardyChartPosition S b (q i).1
    let Q := ∑' r, w r * hardySectorBudget S b χ U (f r)
      (fun i j => hardySectorGradient S (f r) i j)
    ∀ x ∈ K,
      (∑' r, w r * (∫⁻ q, hardyPairObservable ε K U (pos q) (fun _ => x) *
          ENNReal.ofReal (‖f r q‖ ^ 2) ∂fermionConfigMeasure S N)) ≤ C * Q ∧
      (∑' r, w r * (∫⁻ q, hardyPairObservable ε K U (pos q) (pos q) *
          ENNReal.ofReal (‖f r q‖ ^ 2) ∂fermionConfigMeasure S N)) ≤ C * Q ∧
      C * Q < ⊤ := by
  dsimp only
  intro x _
  have h (r : ι) := spectator_two_hardy_bounds_state S b hK hU hKU hUD hχ hχc hχD hone (f r) (hf r) hε x
  obtain ⟨hfix, hrel⟩ := hardy_spectator_countable_mixture w _ _ _ (fun r => (h r).1) (fun r => (h r).2)
  exact ⟨hfix, hrel, ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) hQ⟩



/-- Expansion of the local budget with each integral, sum, and product explicit. -/
theorem hardySectorBudget_expansion {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (U : Set Phys) (u : SectorConfig N → ℂ)
    (d : Fin N → Fin 3 → SectorConfig N → ℂ) :
    hardySectorBudget S b χ U u d =
      (∫⁻ q, (∑ i, ENNReal.ofReal
        (χ (hardyChartPosition S b (q i).1) ^ 2 * (∑ j, ‖d i j q‖ ^ 2) +
        (‖gradient χ (hardyChartPosition S b (q i).1)‖ ^ 2 +
          U.indicator (fun _ => (1 : ℝ)) (hardyChartPosition S b (q i).1)) * ‖u q‖ ^ 2))
        ∂fermionConfigMeasure S N) := rfl

/-- In a finite normalized mixture the local budget is finite for every H¹
sector vector. This yields the two bounds without a separate budget premise. -/
theorem spectator_two_hardy_bounds_finite {N : ℕ} {ι : Type*} [Fintype ι] (S : Lattice)
    (b : Fin 3 → ℝ) {K U : Set Phys} (hK : MeasurableSet K) (hU : MeasurableSet U)
    (hKU : K ⊆ U) (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    (w : ι → ℝ≥0∞) (hw : (∑ r, w r) = 1) (f : ι → SpaceSpinL2 S N)
    (hf : ∀ r, sectorMemH1 S (f r)) {ε : ℝ} (hε : 0 < ε) :
    let C := 8 * ENNReal.ofReal (1 + 48 / (2 * ε) ^ 3)
    let pos (q : SectorConfig N) (i : Fin N) := hardyChartPosition S b (q i).1
    let Q := ∑ r, w r * hardySectorBudget S b χ U (f r)
      (fun i j => hardySectorGradient S (f r) i j)
    ∀ x ∈ K,
      (∑ r, w r * (∫⁻ q, hardyPairObservable ε K U (pos q) (fun _ => x) *
          ENNReal.ofReal (‖f r q‖ ^ 2) ∂fermionConfigMeasure S N)) ≤ C * Q ∧
      (∑ r, w r * (∫⁻ q, hardyPairObservable ε K U (pos q) (pos q) *
          ENNReal.ofReal (‖f r q‖ ^ 2) ∂fermionConfigMeasure S N)) ≤ C * Q ∧
      C * Q < ⊤ := by
  classical
  have hQ (r : ι) : hardySectorBudget S b χ U (f r) (fun i j => hardySectorGradient S (f r) i j) < ⊤ :=
    (hardy_budget_tendsto S b hχ hχc hU (tendsto_const_nhds (x := f r))
      (fun i j => tendsto_const_nhds (x := hardySectorGradient S (f r) i j))).2
  have hwfin : ∀ r, w r < ⊤ := by
    have hh : (∑ r, w r) < ⊤ := by rw [hw]; exact ENNReal.one_lt_top
    exact fun r => ENNReal.sum_lt_top.mp hh r (Finset.mem_univ r)
  have hfin : (∑' r, w r * hardySectorBudget S b χ U (f r)
      (fun i j => hardySectorGradient S (f r) i j)) < ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun r _ => ENNReal.mul_lt_top (hwfin r) (hQ r)
  simpa only [tsum_fintype] using
    spectator_two_hardy_bounds S b hK hU hKU hUD hχ hχc hχD hone w f hf hfin hε


end ThermalCrystals
