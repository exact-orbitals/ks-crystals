import Common.Analysis.MulticentreHardy
import Common.Analysis.IMS
import Common.Analysis.NaturalFormDomain.ScalarTruncation

/-!
# Bounded-overlap absorption of the short nuclear attraction

The inequality
`∫ ∑ Zⱼ w(x − Rⱼ) |u|² ≤ ε ∫ |∇u|² + C ‖u‖²`, with `C` independent of the number of sites.

**Setting.** The finite-site and countable-cover estimates concern real functions in the
Euclidean `H¹` space `RealAnalysis.H1`. The countable cover includes embedded periodic sites
in `ℝ³`. Each bound also has a smooth compactly supported core version.

**Proof.** One reference cutoff `cut a` (a `ContDiffBump` equal to one on the closed `2a`-ball
and supported in the open `3a`-ball, hence in the `4a`-ball) is translated to every site. At
each site the translated Hardy bound `CoulombSystems.MulticentreHardy.hardy_eps` (from
`CoulombSystems.ProbeHydrogen.hardy_coulomb`, the ground-state form of `1/r ≤ δ/r² + 1/(4δ)` plus
Hardy) is applied to `χⱼ u`; the product rule error `|∇(χⱼu)|² ≤ 2χⱼ²|∇u|² + 2u²|∇χⱼ|²` is
summed with the overlap multiplicity `B`. Strong `H¹` approximation and Fatou's lemma
extend the two smooth estimates and establish integrability of their limiting energies.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace ThermalCrystals.ShortPoleHardy

open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems

/-! ## Input bundles -/

/-- Finitely many sites in `ℝ³` whose `4a`-balls have overlap multiplicity at most `B`, with
charges in `[0, Zmax]`. -/
structure Sites (a Zmax : ℝ) (B : ℕ) where
  N : ℕ
  R : Fin N → R3
  Z : Fin N → ℝ
  Z_nonneg : ∀ j, 0 ≤ Z j
  Z_le : ∀ j, Z j ≤ Zmax
  overlap : ∀ x : R3, (Finset.univ.filter fun j => dist x (R j) < 4 * a).card ≤ B

/-- A short-range pole profile: measurable, `0 ≤ w ≤ 1/|x|` almost everywhere, and `w = 0`
almost everywhere outside the `2a`-ball. -/
structure Profile (a : ℝ) (w : R3 → ℝ) : Prop where
  meas : AEStronglyMeasurable w vol3
  bound : ∀ᵐ x ∂vol3, 0 ≤ w x ∧ w x ≤ 1 / ‖x‖ ∧ (2 * a ≤ ‖x‖ → w x = 0)

/-- The short nuclear attraction `∑ⱼ Zⱼ w(x − Rⱼ)`. -/
def shortPotential {a Zmax : ℝ} {B : ℕ} (S : Sites a Zmax B) (w : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j, S.Z j * w (x - S.R j)

/-- The short attraction energy `∫ (∑ⱼ Zⱼ w(x − Rⱼ)) u²`. -/
def shortEnergy {a Zmax : ℝ} {B : ℕ} (S : Sites a Zmax B) (w : R3 → ℝ) (u : R3 → ℝ) : ℝ :=
  ∫ x, shortPotential S w x * u x ^ 2

/-! ## The reference cutoff -/

/-- The bump behind the reference cutoff: equal to one on `closedBall 0 (2a)`, with support
`ball 0 (3a)`. -/
def bump {a : ℝ} (ha : 0 < a) : ContDiffBump (0 : R3) :=
  ⟨2 * a, 3 * a, by positivity, by linarith⟩

/-- The reference cutoff. -/
def cut {a : ℝ} (ha : 0 < a) (x : R3) : ℝ := bump ha x

lemma cut_contDiff {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (cut ha) := (bump ha).contDiff

lemma cut_hcs {a : ℝ} (ha : 0 < a) : HasCompactSupport (cut ha) := (bump ha).hasCompactSupport

lemma cut_nonneg {a : ℝ} (ha : 0 < a) (x : R3) : 0 ≤ cut ha x := (bump ha).nonneg

lemma cut_le_one {a : ℝ} (ha : 0 < a) (x : R3) : cut ha x ≤ 1 := (bump ha).le_one

lemma cut_eq_one {a : ℝ} (ha : 0 < a) {x : R3} (hx : ‖x‖ ≤ 2 * a) : cut ha x = 1 :=
  (bump ha).one_of_mem_closedBall (by simpa [bump] using hx)

lemma cut_eq_zero {a : ℝ} (ha : 0 < a) {x : R3} (hx : 3 * a ≤ ‖x‖) : cut ha x = 0 := by
  have h : x ∉ Function.support (bump ha) := by
    rw [(bump ha).support_eq]; simpa [bump] using hx
  simpa [cut] using h

lemma gradient_cut_eq_zero {a : ℝ} (ha : 0 < a) {x : R3} (hx : 3 * a < ‖x‖) :
    gradient (cut ha) x = 0 := by
  have h : x ∉ tsupport (cut ha) := by
    change x ∉ tsupport (bump ha)
    rw [(bump ha).tsupport_eq]; simpa [bump] using hx
  have h2 : fderiv ℝ (cut ha) x = 0 := by
    by_contra hne
    exact h (support_fderiv_subset ℝ hne)
  simp [gradient, h2]

lemma exists_gradient_bound {a : ℝ} (ha : 0 < a) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x, ‖gradient (cut ha) x‖ ≤ G := by
  have hζ := cut_contDiff ha
  have hgc : Continuous (gradient (cut ha)) :=
    (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hζ.continuous_fderiv (by simp))
  have hgcs : HasCompactSupport (gradient (cut ha)) :=
    ((cut_hcs ha).fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)
  obtain ⟨C, hC⟩ := hgc.bounded_above_of_compact_support hgcs
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-! ## One site -/

/-- The cutoff translated to the site `R`. -/
def cutAt {a : ℝ} (ha : 0 < a) (R : R3) (x : R3) : ℝ := cut ha (x - R)

lemma cutAt_eq {a : ℝ} (ha : 0 < a) (R : R3) :
    cutAt ha R = fun y => cut ha (y + -R) := by
  funext y; simp [cutAt, sub_eq_add_neg]

lemma cutAt_contDiff {a : ℝ} (ha : 0 < a) (R : R3) : ContDiff ℝ ∞ (cutAt ha R) := by
  rw [cutAt_eq]; exact MulticentreHardy.contDiff_translate (cut_contDiff ha) _

lemma cutAt_hcs {a : ℝ} (ha : 0 < a) (R : R3) : HasCompactSupport (cutAt ha R) := by
  rw [cutAt_eq]; exact MulticentreHardy.hasCompactSupport_translate (cut_hcs ha) _

lemma gradient_cutAt {a : ℝ} (ha : 0 < a) (R x : R3) :
    gradient (cutAt ha R) x = gradient (cut ha) (x - R) := by
  rw [cutAt_eq, MulticentreHardy.gradient_translate (cut_contDiff ha), sub_eq_add_neg]

lemma integrable_of_cs {f : R3 → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    Integrable f vol3 := hf.integrable_of_hasCompactSupport hcs

lemma continuous_gradient {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ R3).symm.continuous.comp (hf.continuous_fderiv (by simp))

lemma hcs_gradient {f : R3 → ℝ} (hcs : HasCompactSupport f) : HasCompactSupport (gradient f) :=
  (hcs.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ R3).symm) (map_zero _)

/-- Pointwise product-rule error: `|∇(χu)|² ≤ 2χ²|∇u|² + 2u²|∇χ|²`. -/
lemma norm_gradient_mul_sq_le {χ u : R3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (x : R3) :
    ‖gradient (fun y => χ y * u y) x‖ ^ 2 ≤
      2 * (χ x ^ 2 * ‖gradient u x‖ ^ 2) + 2 * (u x ^ 2 * ‖gradient χ x‖ ^ 2) := by
  rw [gradient_mul hχ hu]
  have h1 := norm_add_le (χ x • gradient u x) (u x • gradient χ x)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h0 : 0 ≤ ‖χ x • gradient u x + u x • gradient χ x‖ := norm_nonneg _
  have hsq : ‖χ x • gradient u x + u x • gradient χ x‖ ^ 2 ≤
      (|χ x| * ‖gradient u x‖ + |u x| * ‖gradient χ x‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have e1 : χ x ^ 2 = |χ x| ^ 2 := (sq_abs _).symm
  have e2 : u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
  rw [e1, e2]
  nlinarith [sq_nonneg (|χ x| * ‖gradient u x‖ - |u x| * ‖gradient χ x‖)]

/-- The per-site bound: Hardy on `χ u` with `χ` the cutoff at `R`. -/
theorem site_bound {a : ℝ} (ha : 0 < a) {w : R3 → ℝ} (hw : Profile a w) (R : R3)
    {Z δ : ℝ} (hZ : 0 ≤ Z) (hδ : 0 < δ) {u : R3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hcs : HasCompactSupport u) :
    Integrable (fun x => w (x - R) * u x ^ 2) vol3 ∧
    Z * (∫ x, w (x - R) * u x ^ 2) ≤
      δ * ((2 * (∫ x, cutAt ha R x ^ 2 * ‖gradient u x‖ ^ 2)) +
          2 * (∫ x, u x ^ 2 * ‖gradient (cutAt ha R) x‖ ^ 2)) +
        (Z ^ 2 / (4 * δ)) * (∫ x, cutAt ha R x ^ 2 * u x ^ 2) := by
  set χ := cutAt ha R with hχdef
  have hχ : ContDiff ℝ ∞ χ := cutAt_contDiff ha R
  have hχcs : HasCompactSupport χ := cutAt_hcs ha R
  set ζ : R3 → ℝ := fun y => χ y * u y with hζdef
  have hζ : ContDiff ℝ ∞ ζ := hχ.mul hu
  have hζcs : HasCompactSupport ζ := hcs.mul_left
  have hH := MulticentreHardy.hardy_eps hδ hZ R hζ hζcs
  -- translated a.e. bounds on `w`
  have hqmp : QuasiMeasurePreserving (fun x : R3 => x - R) vol3 vol3 :=
    (measurePreserving_sub_right vol3 R).quasiMeasurePreserving
  have hwR : ∀ᵐ x ∂vol3, 0 ≤ w (x - R) ∧ w (x - R) ≤ 1 / ‖x - R‖ ∧
      (2 * a ≤ ‖x - R‖ → w (x - R) = 0) := hqmp.ae hw.bound
  have hwmeas : AEStronglyMeasurable (fun x => w (x - R)) vol3 :=
    hw.meas.comp_quasiMeasurePreserving hqmp
  have hI2 : Integrable (fun x => ζ x ^ 2 / ‖x - R‖) vol3 :=
    MulticentreHardy.integrable_sq_div_norm_at hζ hζcs R
  have hpt : ∀ᵐ x ∂vol3, w (x - R) * u x ^ 2 ≤ ζ x ^ 2 / ‖x - R‖ := by
    filter_upwards [hwR] with x ⟨h0, h1, h2⟩
    by_cases hx : ‖x - R‖ < 2 * a
    · have hc : χ x = 1 := cut_eq_one ha hx.le
      have : ζ x = u x := by simp [hζdef, hc]
      rw [this, div_eq_mul_one_div, mul_comm (w (x - R))]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    · rw [h2 (not_lt.mp hx), zero_mul]
      positivity
  have hI1 : Integrable (fun x => w (x - R) * u x ^ 2) vol3 := by
    refine Integrable.mono' (MulticentreHardy.integrable_sq_div_norm_at hu hcs R) ?_ ?_
    · exact hwmeas.mul (hu.continuous.pow 2).aestronglyMeasurable
    · filter_upwards [hwR] with x ⟨h0, h1, h2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _)), div_eq_mul_one_div,
        mul_comm (w (x - R))]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  refine ⟨hI1, ?_⟩
  have hstep1 : (∫ x, w (x - R) * u x ^ 2) ≤ ∫ x, ζ x ^ 2 / ‖x - R‖ :=
    integral_mono_ae hI1 hI2 hpt
  -- gradient bound
  have hgu := ProbeHydrogen.integrable_norm_gradient_sq hu hcs
  have hgχ := ProbeHydrogen.integrable_norm_gradient_sq hχ hχcs
  have hA : Integrable (fun x => χ x ^ 2 * ‖gradient u x‖ ^ 2) vol3 := by
    refine integrable_of_cs ((hχ.continuous.pow 2).mul ((continuous_gradient hu).norm.pow 2)) ?_
    exact ((hcs_gradient hcs).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left
  have hB : Integrable (fun x => u x ^ 2 * ‖gradient χ x‖ ^ 2) vol3 := by
    refine integrable_of_cs ((hu.continuous.pow 2).mul ((continuous_gradient hχ).norm.pow 2)) ?_
    exact ((hcs_gradient hχcs).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left
  have hstep2 : (∫ x, ‖gradient ζ x‖ ^ 2) ≤
      (2 * (∫ x, χ x ^ 2 * ‖gradient u x‖ ^ 2)) +
        2 * (∫ x, u x ^ 2 * ‖gradient χ x‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul _)
      (hB.const_mul _)]
    exact integral_mono (ProbeHydrogen.integrable_norm_gradient_sq hζ hζcs)
      ((hA.const_mul _).add (hB.const_mul _)) fun x => norm_gradient_mul_sq_le hχ hu x
  have hstep3 : (∫ x, ζ x ^ 2) = ∫ x, χ x ^ 2 * u x ^ 2 := by
    congr 1; funext x; simp [hζdef, mul_pow]
  rw [hstep3] at hH
  calc Z * (∫ x, w (x - R) * u x ^ 2) ≤ Z * (∫ x, ζ x ^ 2 / ‖x - R‖) :=
        mul_le_mul_of_nonneg_left hstep1 hZ
    _ ≤ _ := hH
    _ ≤ _ := by gcongr

/-! ## Summation with bounded overlap -/

/-- Pointwise overlap count: a family supported in the `4a`-balls and bounded by `c` sums to at
most `B c`. -/
lemma sum_le_overlap {a Zmax : ℝ} {B : ℕ} (S : Sites a Zmax B) (x : R3) (f : Fin S.N → ℝ)
    {c : ℝ} (hc0 : 0 ≤ c) (hfc : ∀ j, f j ≤ c)
    (hsupp : ∀ j, f j ≠ 0 → dist x (S.R j) < 4 * a) :
    (∑ j, f j) ≤ (B : ℝ) * c := by
  set s := Finset.univ.filter fun j => dist x (S.R j) < 4 * a
  have h1 : (∑ j ∈ s, f j) = ∑ j, f j :=
    Finset.sum_filter_of_ne fun j _ hj => hsupp j hj
  rw [← h1]
  calc (∑ j ∈ s, f j) ≤ s.card • c := Finset.sum_le_card_nsmul _ _ _ fun j _ => hfc j
    _ = (s.card : ℝ) * c := nsmul_eq_mul _ _
    _ ≤ (B : ℝ) * c := mul_le_mul_of_nonneg_right (by exact_mod_cast S.overlap x) hc0

/-- Integrated overlap count. -/
lemma sum_integral_le_overlap {a Zmax : ℝ} {B : ℕ} (S : Sites a Zmax B) (F : Fin S.N → R3 → ℝ)
    (g : R3 → ℝ) {c : ℝ} (hc : 0 ≤ c) (hg : Integrable g vol3) (hg0 : ∀ x, 0 ≤ g x)
    (hF : ∀ j, Integrable (fun x => F j x * g x) vol3)
    (hFc : ∀ j x, F j x ≤ c) (hsupp : ∀ j x, F j x ≠ 0 → dist x (S.R j) < 4 * a) :
    (∑ j, ∫ x, F j x * g x) ≤ ((B : ℝ) * c) * (∫ x, g x) := by
  rw [← integral_finsetSum _ fun j _ => hF j, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun j _ => hF j) (hg.const_mul _) fun x => ?_
  simp only
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
  exact sum_le_overlap S x (fun j => F j x) hc (fun j => hFc j x)
    (fun j => hsupp j x)

/-! ## The absorption bound -/

/-- Pointwise facts about the translated cutoffs used in the summation. -/
lemma cutAt_sq_supp {a : ℝ} (ha : 0 < a) (R x : R3) (h : cutAt ha R x ^ 2 ≠ 0) :
    dist x R < 4 * a := by
  rw [dist_eq_norm]
  by_contra hx
  exact h (by rw [cutAt, cut_eq_zero ha (by linarith [not_lt.mp hx])]; simp)

lemma gradient_cutAt_sq_supp {a : ℝ} (ha : 0 < a) (R x : R3)
    (h : ‖gradient (cutAt ha R) x‖ ^ 2 ≠ 0) : dist x R < 4 * a := by
  rw [dist_eq_norm]
  by_contra hx
  exact h (by rw [gradient_cutAt, gradient_cut_eq_zero ha (by linarith [not_lt.mp hx])]; simp)

/-- **Bounded-overlap absorption of the short nuclear attraction**, on `ℝ³` for smooth compactly supported real `u`.

For `a > 0`, `Zmax`, the overlap multiplicity `B` and `ε > 0` there is one constant `C`
(chosen before the sites, so it depends only on `a`, `Zmax`, `B`, `ε`) such that for every
finite family of sites with `4a`-ball overlap at most `B` and charges in `[0, Zmax]`, every
profile `w` with `0 ≤ w ≤ 1/|x|` a.e. and `w = 0` a.e. outside the `2a`-ball, and every test
function `u`, the energy integrand is integrable and
`∫ (∑ⱼ Zⱼ w(x − Rⱼ)) u² ≤ ε ∫ |∇u|² + C ∫ u²`. -/
theorem local_poles_absorb_test {a : ℝ} (ha : 0 < a) (Zmax : ℝ) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (S : Sites a Zmax B) (w : R3 → ℝ), Profile a w →
      ∀ u : R3 → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
        Integrable (fun x => shortPotential S w x * u x ^ 2) vol3 ∧
        shortEnergy S w u ≤ ε * (∫ x, ‖gradient u x‖ ^ 2) + C * (∫ x, u x ^ 2) := by
  obtain ⟨G, hG0, hG⟩ := exists_gradient_bound ha
  set δ : ℝ := ε / (2 * (B : ℝ) + 2) with hδdef
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδB : 2 * δ * B ≤ ε := by
    rw [hδdef, div_eq_mul_inv]
    have h2 : 0 < 2 * (B : ℝ) + 2 := by positivity
    have : 2 * (ε * (2 * (B : ℝ) + 2)⁻¹) * B = ε * ((2 * B) / (2 * B + 2)) := by ring
    rw [this]
    have : (2 * (B : ℝ)) / (2 * B + 2) ≤ 1 := by rw [div_le_one h2]; linarith
    nlinarith
  refine ⟨δ * (2 * ((B : ℝ) * G ^ 2)) + (Zmax ^ 2 / (4 * δ)) * B, ?_⟩
  intro S w hw u hu hcs
  have hs := fun j => site_bound ha hw (S.R j) (S.Z_nonneg j) hδ hu hcs
  have hfun : (fun x => shortPotential S w x * u x ^ 2) =
      fun x => ∑ j, S.Z j * (w (x - S.R j) * u x ^ 2) := by
    funext x; simp [shortPotential, Finset.sum_mul, mul_assoc]
  have hint : ∀ j, Integrable (fun x => S.Z j * (w (x - S.R j) * u x ^ 2)) vol3 :=
    fun j => (hs j).1.const_mul _
  refine ⟨by rw [hfun]; exact integrable_finsetSum _ fun j _ => hint j, ?_⟩
  have hE : shortEnergy S w u = ∑ j, S.Z j * (∫ x, w (x - S.R j) * u x ^ 2) := by
    rw [shortEnergy, hfun, integral_finsetSum _ fun j _ => hint j]
    simp only [integral_const_mul]
  -- abbreviations
  set A : Fin S.N → ℝ := fun j => ∫ x, cutAt ha (S.R j) x ^ 2 * ‖gradient u x‖ ^ 2
  set Bj : Fin S.N → ℝ := fun j => ∫ x, u x ^ 2 * ‖gradient (cutAt ha (S.R j)) x‖ ^ 2
  set Cj : Fin S.N → ℝ := fun j => ∫ x, cutAt ha (S.R j) x ^ 2 * u x ^ 2
  have hC0 : ∀ j, 0 ≤ Cj j := fun j => integral_nonneg fun x => by positivity
  have hsum : shortEnergy S w u ≤
      δ * ((2 * (∑ j, A j)) + 2 * (∑ j, Bj j)) + (Zmax ^ 2 / (4 * δ)) * (∑ j, Cj j) := by
    rw [hE]
    calc (∑ j, S.Z j * (∫ x, w (x - S.R j) * u x ^ 2))
        ≤ ∑ j, (δ * ((2 * A j) + 2 * Bj j) + (Zmax ^ 2 / (4 * δ)) * Cj j) := by
          refine Finset.sum_le_sum fun j _ => (hs j).2.trans ?_
          gcongr
          all_goals first | exact S.Z_nonneg j | exact S.Z_le j
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
  -- the three overlap sums
  have hgu := ProbeHydrogen.integrable_norm_gradient_sq hu hcs
  have hu2 : Integrable (fun x => u x ^ 2) vol3 :=
    integrable_of_cs (hu.continuous.pow 2) (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
  have hcj := fun j => cutAt_contDiff ha (S.R j)
  have hcjcs := fun j => cutAt_hcs ha (S.R j)
  have hsq1 : ∀ j x, cutAt ha (S.R j) x ^ 2 ≤ 1 := fun j x =>
    pow_le_one₀ (cut_nonneg ha _) (cut_le_one ha _)
  have hSA : (∑ j, A j) ≤ ((B : ℝ) * 1) * (∫ x, ‖gradient u x‖ ^ 2) := by
    refine sum_integral_le_overlap S (fun j x => cutAt ha (S.R j) x ^ 2) _ zero_le_one hgu
      (fun x => by positivity) (fun j => ?_) hsq1 (fun j x h => cutAt_sq_supp ha _ x h)
    refine integrable_of_cs (((hcj j).continuous.pow 2).mul
      ((continuous_gradient hu).norm.pow 2)) ?_
    exact ((hcs_gradient hcs).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left
  have hSB : (∑ j, Bj j) ≤ ((B : ℝ) * G ^ 2) * (∫ x, u x ^ 2) := by
    have heq : ∀ j, Bj j = ∫ x, ‖gradient (cutAt ha (S.R j)) x‖ ^ 2 * u x ^ 2 := fun j => by
      simp only [Bj]; congr 1; funext x; ring
    simp only [heq]
    refine sum_integral_le_overlap S (fun j x => ‖gradient (cutAt ha (S.R j)) x‖ ^ 2) _
      (sq_nonneg G) hu2 (fun x => by positivity) (fun j => ?_)
      (fun j x => pow_le_pow_left₀ (norm_nonneg _) (by rw [gradient_cutAt]; exact hG _) 2)
      (fun j x h => gradient_cutAt_sq_supp ha _ x h)
    refine integrable_of_cs (((continuous_gradient (hcj j)).norm.pow 2).mul
      (hu.continuous.pow 2)) ?_
    exact (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left
  have hSC : (∑ j, Cj j) ≤ ((B : ℝ) * 1) * (∫ x, u x ^ 2) := by
    refine sum_integral_le_overlap S (fun j x => cutAt ha (S.R j) x ^ 2) _ zero_le_one hu2
      (fun x => by positivity) (fun j => ?_) hsq1 (fun j x h => cutAt_sq_supp ha _ x h)
    refine integrable_of_cs (((hcj j).continuous.pow 2).mul (hu.continuous.pow 2)) ?_
    exact (hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left
  have hgrad0 : 0 ≤ ∫ x, ‖gradient u x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hu0 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun x => by positivity
  have hK : 0 ≤ Zmax ^ 2 / (4 * δ) := by positivity
  refine hsum.trans ?_
  have e1 := mul_le_mul_of_nonneg_left hSC hK
  have e2 : δ * ((2 * (∑ j, A j)) + 2 * (∑ j, Bj j)) ≤
      δ * ((2 * ((B : ℝ) * 1 * (∫ x, ‖gradient u x‖ ^ 2))) +
        2 * ((B : ℝ) * G ^ 2 * (∫ x, u x ^ 2))) := by gcongr
  have e3 : 2 * δ * B * (∫ x, ‖gradient u x‖ ^ 2) ≤ ε * (∫ x, ‖gradient u x‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hδB hgrad0
  nlinarith

/-! ## Transfer to a countable (periodic) cover of sites in `ℝ³`

An embedded periodic crystal has infinitely many sites, e.g. `ι = (Fin 3 → ℤ) × Fin K` with
`R (n, k) = A n + X_k`. A test function meets only finitely many of them, so the finite bound
applies with the same constant. -/

/-- Countably many sites in `ℝ³` whose `4a`-balls have overlap multiplicity at most `B`: every
finite set of sites whose `4a`-balls contain a common point has at most `B` elements. -/
structure CoverSites (a Zmax : ℝ) (B : ℕ) (ι : Type*) where
  R : ι → R3
  Z : ι → ℝ
  Z_nonneg : ∀ i, 0 ≤ Z i
  Z_le : ∀ i, Z i ≤ Zmax
  overlap : ∀ (x : R3) (s : Finset ι), (∀ i ∈ s, dist x (R i) < 4 * a) → s.card ≤ B

end ThermalCrystals.ShortPoleHardy
