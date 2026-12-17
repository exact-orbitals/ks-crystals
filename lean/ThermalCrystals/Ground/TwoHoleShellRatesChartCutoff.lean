import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.SobolevTraceBase
import ThermalCrystals.Ground.DyadicAssembly
import ThermalCrystals.Ground.SobolevTraceEmbedding
import ThermalCrystals.Ground.HilbertSobolevCutoff

/-!
# Chart cutoffs of local Sobolev jets

A smooth compactly supported cutoff `χ` with `tsupport χ ⊆ U` turns a local jet on `U` into a
global jet (`shellRates_global_cutoff_jet`). Its ordered seminorms are bounded by the local norm with
constants fixed before the Hilbert space, the domain and the jet
(`shellRates_global_cutoff_energy_level_uniform`). As a consequence the continuous representative at the
centre of a ball is bounded by the local norm (`shellRates_local_rep_bound`).
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground

open private splits splits_length term sum_memLp sum_weak mul_memLp dir_eq_sum
  chartCutoffJet_cons from ThermalCrystals.Ground.HilbertSobolevCutoff

/-! ## Local seminorms -/

private theorem localJetIntegral_nonneg' {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n))) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ∀ q w, 0 ≤ localJetIntegral U J q w
  | 0, w => by
      simp only [localJetIntegral]
      exact integral_nonneg fun _ => sq_nonneg _
  | q + 1, w => by
      simp only [localJetIntegral]
      exact Finset.sum_nonneg fun _ _ => localJetIntegral_nonneg' U J q _

theorem shellRates_localJetNormSq_nonneg {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n))) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    0 ≤ localJetNormSq U J p :=
  Finset.sum_nonneg fun _ _ => localJetIntegral_nonneg' U J _ []

private theorem localJetIntegral_word_le {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n))) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H)
    (v w : List (Fin n)) :
    localJetIntegral U J 0 (v ++ w) ≤ localJetIntegral U J v.length w := by
  induction v using List.reverseRecOn generalizing w with
  | nil => simp
  | append_singleton v j ih =>
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
    simp only [localJetIntegral]
    exact (ih (j :: w)).trans (Finset.single_le_sum
      (fun i _ => localJetIntegral_nonneg' U J v.length (i :: w)) (Finset.mem_univ j))

private theorem localJetIntegral_le_normSq {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n))) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H)
    {w : List (Fin n)} (hw : w.length ≤ p) :
    localJetIntegral U J 0 w ≤ localJetNormSq U J p := by
  have h := localJetIntegral_word_le U J w []
  rw [List.append_nil] at h
  exact h.trans (Finset.single_le_sum (f := fun q => localJetIntegral U J q [])
    (fun q _ => localJetIntegral_nonneg' U J q []) (Finset.mem_range.mpr (by omega)))

private theorem integral_indicator_norm_sq {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    (f : EuclideanSpace ℝ (Fin n) → H) :
    ∫ x, ‖U.indicator f x‖ ^ 2 = ∫ x in U, ‖f x‖ ^ 2 := by
  have h : (fun x => ‖U.indicator f x‖ ^ 2) = U.indicator (fun x => ‖f x‖ ^ 2) := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
      norm_num
  rw [h, integral_indicator hU]

/-! ## Square-integrable list sums -/

private theorem integral_norm_add_sq_le {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {F G : EuclideanSpace ℝ (Fin n) → H}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    ∫ x, ‖F x + G x‖ ^ 2 ≤ 2 * (∫ x, ‖F x‖ ^ 2) + 2 * ∫ x, ‖G x‖ ^ 2 := by
  have hFi : Integrable (fun x => ‖F x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hGi : Integrable (fun x => ‖G x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hFG : MemLp (fun x => F x + G x) 2 volume := hF.add hG
  have hFGi : Integrable (fun x => ‖F x + G x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFG.aestronglyMeasurable).mp hFG
  have h2F : Integrable (fun x => 2 * ‖F x‖ ^ 2) volume := hFi.const_mul 2
  have h2G : Integrable (fun x => 2 * ‖G x‖ ^ 2) volume := hGi.const_mul 2
  have hI : ∫ x, (2 * ‖F x‖ ^ 2 + 2 * ‖G x‖ ^ 2) =
      2 * (∫ x, ‖F x‖ ^ 2) + 2 * ∫ x, ‖G x‖ ^ 2 := by
    rw [integral_add h2F h2G, integral_const_mul, integral_const_mul]
  rw [← hI]
  refine integral_mono hFGi (h2F.add h2G) (fun x => ?_)
  have h := norm_add_le (F x) (G x)
  have h0 := norm_nonneg (F x + G x)
  have ha := norm_nonneg (F x)
  have hb := norm_nonneg (G x)
  show ‖F x + G x‖ ^ 2 ≤ 2 * ‖F x‖ ^ 2 + 2 * ‖G x‖ ^ 2
  nlinarith [sq_nonneg (‖F x‖ - ‖G x‖)]

private theorem integral_list_sum_sq_le {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    {α : Type*} (ts : List α) (f : α → EuclideanSpace ℝ (Fin n) → H) (a : α → ℝ)
    (hm : ∀ t ∈ ts, MemLp (f t) 2 volume) (ha : ∀ t ∈ ts, 0 ≤ a t)
    (hb : ∀ t ∈ ts, ∫ x, ‖f t x‖ ^ 2 ≤ a t) :
    ∫ x, ‖(ts.map fun t => f t x).sum‖ ^ 2 ≤ 2 ^ ts.length * (ts.map a).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hmt : ∀ s ∈ ts, MemLp (f s) 2 volume := fun s hs => hm s (.tail _ hs)
    have hS : MemLp (fun x => (ts.map fun s => f s x).sum) 2 volume := sum_memLp ts f hmt
    have hih := ih hmt (fun s hs => ha s (.tail _ hs)) (fun s hs => hb s (.tail _ hs))
    have hat := ha t (.head _)
    have hbt := hb t (.head _)
    have hadd := integral_norm_add_sq_le (hm t (.head _)) hS
    have hI : ∫ x, ‖((t :: ts).map fun s => f s x).sum‖ ^ 2 =
        ∫ x, ‖f t x + (ts.map fun s => f s x).sum‖ ^ 2 := by
      simp only [List.map_cons, List.sum_cons]
    rw [hI, List.map_cons, List.sum_cons, List.length_cons, pow_succ (2 : ℝ) ts.length]
    have h1 : (1 : ℝ) ≤ 2 ^ ts.length := one_le_pow₀ (by norm_num)
    have h2 : 2 * a t ≤ 2 ^ ts.length * 2 * a t := by nlinarith
    nlinarith

/-! ## The cutoff of a local jet is a global jet -/

private theorem weak_smul_of_local {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → H} {g : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (hg : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ v : EuclideanSpace ℝ (Fin n),
        ∫ x, (fderiv ℝ φ x v) • f x = -∫ x, φ x • ∑ j, v j • g j x)
    (hf : LocallyIntegrable f volume) (hgi : ∀ j, LocallyIntegrable (g j) volume)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ U) :
    HasHilbertWeakGradientN (fun x => χ x • f x) (fun j x =>
      (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ))) • f x + χ x • g j x) := by
  intro φ hφ hc v
  let d := fun (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) =>
    fderiv ℝ a x v
  have hd (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ ∞ a) : Continuous (d a) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have htest := hg (fun x => φ x * χ x) (hφ.mul hχ) hc.mul_right
    (tsupport_mul_subset_right.trans hχs) v
  let A := fun x => (d φ x * χ x) • f x
  let B := fun x => (φ x * d χ x) • f x
  let C := fun x => (φ x * χ x) • ∑ j, v j • g j x
  have hiA : Integrable A := hf.integrable_smul_left_of_hasCompactSupport
    ((hd φ hφ).mul hχ.continuous) (hc.fderiv_apply ℝ v).mul_right
  have hiB : Integrable B := hf.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul (hd χ hχ)) hc.mul_right
  have ht : ∫ x, A x + B x = -∫ x, C x := by
    convert htest using 1
    congr 1
    funext x
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
    simp [A, B, d, add_smul, add_comm, mul_comm]
  rw [integral_add hiA hiB] at ht
  have hs (x : EuclideanSpace ℝ (Fin n)) :
      φ x • ∑ j, v j • (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ)) • f x + χ x • g j x) =
        B x + C x := by
    simp only [B, C, d, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [dir_eq_sum]
    simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hl : (fun x => fderiv ℝ φ x v • χ x • f x) = A := by
    funext x
    exact smul_smul _ _ _
  simp_rw [hs]
  rw [hl]
  have hsum : LocallyIntegrable (fun x => ∑ j, v j • g j x) volume := by
    apply locallyIntegrable_finsetSum
    exact fun j _ => (hgi j).smul _
  have hiC : Integrable C := hsum.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul hχ.continuous) hc.mul_right
  rw [integral_add hiB hiC]
  rw [← add_eq_zero_iff_eq_neg] at ht ⊢
  rwa [← add_assoc]

private theorem tsupport_hardyCartesianDerivative_subset {n : ℕ}
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∀ w : List (Fin n), tsupport (hardyCartesianDerivative χ w) ⊆ tsupport χ
  | [] => subset_rfl
  | _ :: w => (tsupport_fderiv_apply_subset ℝ _).trans
      (tsupport_hardyCartesianDerivative_subset χ w)

private theorem weak_indicator {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set (EuclideanSpace ℝ (Fin n))}
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : IsHilbertSobolevJetOn U p J) {w : List (Fin n)} (hw : w.length < p)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x, (fderiv ℝ φ x v) • U.indicator (J w) x =
      -∫ x, φ x • ∑ i, v i • U.indicator (J (i :: w)) x := by
  have h1 : (fun x => (fderiv ℝ φ x v) • U.indicator (J w) x) =
      fun x => (fderiv ℝ φ x v) • J w x := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · have hz : fderiv ℝ φ x v = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun y => fderiv ℝ φ y v)
        (fun h => hx (hs ((tsupport_fderiv_apply_subset ℝ v) h)))
      rw [hz, zero_smul, zero_smul]
  have h2 : (fun x => φ x • ∑ i, v i • U.indicator (J (i :: w)) x) =
      fun x => φ x • ∑ i, v i • J (i :: w) x := by
    funext x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
      rw [hz, zero_smul, zero_smul]
  rw [h1, h2]
  exact hJ.weak w hw φ hφ hc hs v

private theorem cutoff_jet_of_local {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set (EuclideanSpace ℝ (Fin n))}
    {J₀ : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hm : ∀ w, w.length ≤ p → MemLp (J₀ w) 2 volume)
    (hloc : ∀ w : List (Fin n), w.length < p → ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∀ v : EuclideanSpace ℝ (Fin n),
        ∫ x, (fderiv ℝ φ x v) • J₀ w x = -∫ x, φ x • ∑ i, v i • J₀ (i :: w) x)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hχs : tsupport χ ⊆ U) :
    IsHilbertSobolevJet p (chartCutoffJet χ J₀) := by
  have htm (t : List (Fin n) × List (Fin n)) (ht : t.2.length ≤ p) :
      MemLp (term χ J₀ t) 2 volume :=
    mul_memLp (hardyCartesianDerivative_smooth hχ t.1).continuous
      (hardyCartesianDerivative_compact hc t.1) (hm t.2 ht)
  constructor
  · intro w hw
    apply sum_memLp
    intro t ht
    exact htm t (by have := splits_length ht; omega)
  · intro w hw
    let G := fun (t : List (Fin n) × List (Fin n)) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) =>
      term χ J₀ (j :: t.1, t.2) x + term χ J₀ (t.1, j :: t.2) x
    have hb (t : List (Fin n) × List (Fin n)) (ht : t ∈ splits w) : t.2.length < p := by
      have := splits_length ht; omega
    have hgrad (t : List (Fin n) × List (Fin n)) (ht : t ∈ splits w) :
        HasHilbertWeakGradientN (term χ J₀ t) (G t) := by
      have hl := hb t ht
      exact weak_smul_of_local (hloc t.2 hl)
        ((hm _ (hb t ht).le).locallyIntegrable (by norm_num))
        (fun j => (hm (j :: t.2) (by simp only [List.length_cons]; omega)).locallyIntegrable
          (by norm_num))
        (hardyCartesianDerivative_smooth hχ t.1)
        ((tsupport_hardyCartesianDerivative_subset χ t.1).trans hχs)
    have hG (t : List (Fin n) × List (Fin n)) (ht : t ∈ splits w) (j : Fin n) :
        MemLp (G t j) 2 volume :=
      (htm (j :: t.1, t.2) (hb t ht).le).add
        (htm (t.1, j :: t.2) (by change t.2.length + 1 ≤ p; exact hb t ht))
    have heq : (fun j => chartCutoffJet χ J₀ (j :: w)) =
        (fun j x => ((splits w).map fun t => G t j x).sum) := by
      funext j x
      exact chartCutoffJet_cons χ J₀ w j x
    rw [heq]
    exact sum_weak (splits w) (term χ J₀) G (fun t ht => htm t (hb t ht).le) hG hgrad

theorem shellRates_global_cutoff_jet {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : IsHilbertSobolevJetOn U p J)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hχs : tsupport χ ⊆ U) :
    IsHilbertSobolevJet p (chartCutoffJet χ (fun v => U.indicator (J v))) :=
  cutoff_jet_of_local
    (fun w hw => (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (hJ.memLp w hw))
    (fun _w hw φ hφ hcφ hs v => weak_indicator hJ hw φ hφ hcφ hs v) hχ hc hχs

/-! ## Energy bounds with constants fixed by the cutoff -/

private theorem cutoff_level_zero_le {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (A : List (Fin n) → ℝ)
    (hA : ∀ u x, ‖hardyCartesianDerivative χ u x‖ ≤ A u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : ∀ w, w.length ≤ p → MemLp (J w) 2 (volume.restrict U))
    {w : List (Fin n)} (hw : w.length ≤ p) :
    hardyJetIntegral (chartCutoffJet χ (fun v => U.indicator (J v))) 0 w ≤
      (2 ^ (splits w).length * ((splits w).map fun t => A t.1 ^ 2).sum) *
        localJetNormSq U J p := by
  set N := localJetNormSq U J p with hN
  have hN0 : 0 ≤ N := shellRates_localJetNormSq_nonneg U J
  have hm (t : List (Fin n) × List (Fin n)) (ht : t ∈ splits w) :
      MemLp (U.indicator (J t.2)) 2 volume :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
      (hJ t.2 (by have := splits_length ht; omega))
  have htm (t : List (Fin n) × List (Fin n)) (ht : t ∈ splits w) :
      MemLp (term χ (fun v => U.indicator (J v)) t) 2 volume :=
    mul_memLp (hardyCartesianDerivative_smooth hχ t.1).continuous
      (hardyCartesianDerivative_compact hc t.1) (hm t ht)
  have hbound (t : List (Fin n) × List (Fin n)) (ht : t ∈ splits w) :
      ∫ x, ‖term χ (fun v => U.indicator (J v)) t x‖ ^ 2 ≤ A t.1 ^ 2 * N := by
    have hmi : Integrable (fun x => ‖U.indicator (J t.2) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (hm t ht).aestronglyMeasurable).mp (hm t ht)
    have hti : Integrable (fun x => ‖term χ (fun v => U.indicator (J v)) t x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (htm t ht).aestronglyMeasurable).mp (htm t ht)
    have hpt (x : EuclideanSpace ℝ (Fin n)) :
        ‖term χ (fun v => U.indicator (J v)) t x‖ ^ 2 ≤
          A t.1 ^ 2 * ‖U.indicator (J t.2) x‖ ^ 2 := by
      show ‖hardyCartesianDerivative χ t.1 x • U.indicator (J t.2) x‖ ^ 2 ≤ _
      rw [norm_smul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hA t.1 x) 2) (sq_nonneg _)
    have hle := integral_mono hti (hmi.const_mul (A t.1 ^ 2)) hpt
    rw [integral_const_mul, integral_indicator_norm_sq hU] at hle
    have hloc : ∫ x in U, ‖J t.2 x‖ ^ 2 ≤ N := by
      have h := localJetIntegral_le_normSq (p := p) U J
        (w := t.2) (by have := splits_length ht; omega)
      simpa only [localJetIntegral] using h
    exact hle.trans (mul_le_mul_of_nonneg_left hloc (sq_nonneg _))
  have hmain := integral_list_sum_sq_le (splits w) (term χ (fun v => U.indicator (J v)))
    (fun t => A t.1 ^ 2 * N) htm (fun t _ => mul_nonneg (sq_nonneg _) hN0) hbound
  rw [List.sum_map_mul_right] at hmain
  rw [mul_assoc]
  exact hmain

theorem shellRates_global_cutoff_energy_level_uniform {n p : ℕ}
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∀ (q : ℕ) (w : List (Fin n)), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (U : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet U →
        ∀ (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H),
        IsHilbertSobolevJetOn U p J → q + w.length ≤ p →
        hardyJetIntegral (chartCutoffJet χ (fun v => U.indicator (J v))) q w ≤
          C * localJetNormSq U J p := by
  have hAex (u : List (Fin n)) : ∃ A : ℝ, ∀ x, ‖hardyCartesianDerivative χ u x‖ ≤ A :=
    (hardyCartesianDerivative_compact hc u).exists_bound_of_continuous
      (hardyCartesianDerivative_smooth hχ u).continuous
  choose A hA using hAex
  intro q
  induction q with
  | zero =>
    intro w
    refine ⟨2 ^ (splits w).length * ((splits w).map fun t => A t.1 ^ 2).sum,
      mul_nonneg (pow_nonneg (by norm_num) _) (List.sum_nonneg ?_), ?_⟩
    · intro a ha
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      exact sq_nonneg _
    · intro H _ _ U hU J hJ hw
      exact cutoff_level_zero_le hχ hc A hA hU hJ.memLp (by omega)
  | succ q ih =>
    intro w
    choose C hC hb using fun j : Fin n => ih (j :: w)
    refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, ?_⟩
    intro H _ _ U hU J hJ hw
    have hj (j : Fin n) := hb j H U hU J hJ (by simp only [List.length_cons]; omega)
    simp only [hardyJetIntegral, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hj j

/-! ## The representative at the centre of a ball -/

theorem shellRates_local_rep_bound (n p : ℕ) (hnp : n < 2 * p) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
      (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H),
      IsHilbertSobolevJetOn (ball 0 r) p J →
      ‖hilbertRep (J []) 0‖ ^ 2 ≤ C * localJetNormSq (ball 0 r) J p := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ (⇑b) := b.contDiff
  have hc : HasCompactSupport (⇑b) := b.hasCompactSupport
  have hχs : tsupport (⇑b) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r / 2 < r by linarith)
  obtain ⟨Ce, hCe, Hemb⟩ := jet_embedding n p hnp
  obtain ⟨C0, hC0, h0⟩ := shellRates_global_cutoff_energy_level_uniform (p := p) hχ hc 0 []
  obtain ⟨Cp, hCp, hp⟩ := shellRates_global_cutoff_energy_level_uniform (p := p) hχ hc p []
  refine ⟨Ce * (C0 + Cp), mul_nonneg hCe (add_nonneg hC0 hCp), ?_⟩
  intro H _ _ _ _ _ J hJ
  have hK : IsHilbertSobolevJet p (chartCutoffJet (⇑b) fun v => (ball 0 r).indicator (J v)) :=
    shellRates_global_cutoff_jet measurableSet_ball hJ hχ hc hχs
  obtain ⟨hcont, hae, hbound⟩ := Hemb H _ hK
  have hpoint (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r / 4)) :
      chartCutoffJet (⇑b) (fun v => (ball 0 r).indicator (J v)) [] x = J [] x := by
    have hx1 : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) b.rIn := ball_subset_closedBall hx
    have hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r :=
      ball_subset_ball (show r / 4 ≤ r by linarith) hx
    simp only [chartCutoffJet_nil]
    rw [b.one_of_mem_closedBall hx1, one_smul, indicator_of_mem hxr]
  have hrep : hilbertRep (J []) 0 =
      hilbertRep (chartCutoffJet (⇑b) (fun v => (ball 0 r).indicator (J v)) []) 0 := by
    refine hilbertRep_eqOn_of_continuousOn isOpen_ball hcont.continuousOn ?_
      (mem_ball_self (show 0 < r / 4 by linarith))
    filter_upwards [hae] with y hy
    intro hyb
    exact (hpoint y hyb).symm.trans hy.symm
  rw [hrep]
  have he := hbound 1 one_pos 0
  rw [one_pow, one_pow, one_mul, div_one] at he
  have h0' := h0 H (ball 0 r) measurableSet_ball J hJ (by simp)
  have hp' := hp H (ball 0 r) measurableSet_ball J hJ (by simp)
  calc
    _ ≤ _ := he
    _ ≤ Ce * ((C0 + Cp) * localJetNormSq (ball 0 r) J p) :=
      mul_le_mul_of_nonneg_left ((add_le_add h0' hp').trans_eq (add_mul _ _ _).symm) hCe
    _ = _ := (mul_assoc _ _ _).symm

end ThermalCrystals.Ground
