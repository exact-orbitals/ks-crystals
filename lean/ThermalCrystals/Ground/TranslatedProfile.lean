module

public import ThermalCrystals.Ground.NuclearCutoffDefs
public import ThermalCrystals.TaggedHessianShellKinematics
public import ThermalCrystals.ForceBalancePeriodicProfile

/-! # Cutoffs with derivative bounds uniform in the cell and the centre

A smooth function of compact support is placed at any point of any cell in which its support
fits. The derivatives of the periodic function are bounded by one constant and vanish outside
the projected ball. The count profile and the nuclear cutoff are of this form.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open Interacting TaggedHessian Spectator RadialCountCutoff Transport

variable {S : Lattice}

/-- The derivatives of a profile are determined by its values. -/
theorem profile_derivatives_unique (P Q : WeightedDerivatives.Profile S) (hv : P.val = Q.val) :
    P.d = Q.d ∧ P.dd = Q.dd := by
  have at_zero (j : Fin 3) (x : Cell) :
      toCell (toCoord S ((0 : ℝ) • EuclideanSpace.single j 1)) + x = x := by
    rw [zero_smul]
    simp only [toCoord, WithLp.ofLp_zero, Matrix.mulVec_zero]
    exact zero_add x
  have hd : P.d = Q.d := by
    funext j
    ext x
    have h := P.deriv j x 0
    rw [hv] at h
    have e := h.unique (Q.deriv j x 0)
    rwa [at_zero] at e
  refine ⟨hd, ?_⟩
  funext j
  ext x
  have h := P.deriv₂ j x 0
  rw [hd] at h
  have e := h.unique (Q.deriv₂ j x 0)
  rwa [at_zero] at e

/-- A profile vanishes with its derivatives outside a set and the derivatives are bounded. -/
structure ProfileJetBound (P : WeightedDerivatives.Profile S) (U : Set Cell) (B : ℝ) : Prop where
  d_le : ∀ j θ, |P.d j θ| ≤ B
  dd_le : ∀ j θ, |P.dd j θ| ≤ B
  val_zero : ∀ θ ∉ U, P.val θ = 0
  d_zero : ∀ j, ∀ θ ∉ U, P.d j θ = 0
  dd_zero : ∀ j, ∀ θ ∉ U, P.dd j θ = 0

theorem ProfileJetBound.mono {U' : Set Cell} {B' : ℝ}
    (h : ProfileJetBound P U B) (hU : U ⊆ U') (hB : B ≤ B') : ProfileJetBound P U' B' where
  d_le j θ := (h.d_le j θ).trans hB
  dd_le j θ := (h.dd_le j θ).trans hB
  val_zero θ hθ := h.val_zero θ fun h' => hθ (hU h')
  d_zero j θ hθ := h.d_zero j θ fun h' => hθ (hU h')
  dd_zero j θ hθ := h.dd_zero j θ fun h' => hθ (hU h')

/-- One bound for the derivatives of all translates of a smooth function of compact support. -/
theorem exists_translated_jet_bound {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (supp : tsupport f ⊆ closedBall 0 R) :
    ∃ B ≥ (1 : ℝ), ∀ (S : Lattice) (y : Phys), ChartFits S R → ∀ P : WeightedDerivatives.Profile S,
      (∀ θ, P.val θ = (torusBall S y R).indicator (fun t => f (chartPoint S y t - y)) θ) →
        ProfileJetBound P (torusBall S y R) B := by
  have cs : HasCompactSupport f :=
    (isCompact_closedBall (0 : Phys) R).of_isClosed_subset (isClosed_tsupport _) supp
  have bnd (g : Phys → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      ∃ C, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
    obtain ⟨C, hC⟩ := hg.continuous.norm.bounded_above_of_compact_support hc.norm
    exact ⟨|C|, abs_nonneg C, fun x =>
      (by simpa [Real.norm_eq_abs] using hC x : |g x| ≤ C).trans (le_abs_self C)⟩
  choose C₁ p₁ hC₁ using fun j =>
    bnd (axisDeriv f j) (axisDeriv_smooth hf j) (axisDeriv_compact cs j)
  choose C₂ p₂ hC₂ using fun j => bnd (axisDeriv (axisDeriv f j) j)
    (axisDeriv_smooth (axisDeriv_smooth hf j) j) (axisDeriv_compact (axisDeriv_compact cs j) j)
  let B := 1 + ∑ j, (C₁ j + C₂ j)
  have one (j : Fin 3) : C₁ j + C₂ j ≤ ∑ j, (C₁ j + C₂ j) :=
    Finset.single_le_sum (f := fun j => C₁ j + C₂ j) (fun j _ => add_nonneg (p₁ j) (p₂ j))
      (Finset.mem_univ j)
  have hB : 1 ≤ B :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => add_nonneg (p₁ j) (p₂ j))
  refine ⟨B, hB, fun S y fit P hP => ?_⟩
  let φ (x : Phys) := f (x - y)
  have hφ : ContDiff ℝ ∞ φ := hf.comp (contDiff_id.sub contDiff_const)
  have ht : tsupport φ ⊆ closedBall y R := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have := supp (subset_tsupport f (show x - y ∈ Function.support f from hx))
    rwa [mem_closedBall, dist_zero_right] at this
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall y R).of_isClosed_subset (isClosed_tsupport _) ht
  have chart (θ : Cell) (j : Fin 3) := compactProfile_chart S hφ hc (chartPoint S y)
    (D := closedBall y R) (fun x hx => chartPoint_reducePosition S y R fit x
      (mem_closedBall_iff_norm.mp hx)) ht θ j
  obtain ⟨hd, hdd⟩ := profile_derivatives_unique P (compactProfilePeriodization S hφ hc)
    (ContinuousMap.ext fun θ => (hP θ).trans (chart θ 0).1.symm)
  have value (j : Fin 3) (θ : Cell) :
      P.d j θ = (torusBall S y R).indicator
          (fun t => axisDeriv f j (chartPoint S y t - y)) θ ∧
        P.dd j θ = (torusBall S y R).indicator
          (fun t => axisDeriv (axisDeriv f j) j (chartPoint S y t - y)) θ := by
    rw [hd, hdd, (chart θ j).2.1, (chart θ j).2.2]
    simp only [φ, axisDeriv_translate]
    exact ⟨rfl, rfl⟩
  have small {g : Phys → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) (hC : C ≤ B) (θ : Cell) :
      |(torusBall S y R).indicator (fun t => g (chartPoint S y t - y)) θ| ≤ B := by
    by_cases hθ : θ ∈ torusBall S y R
    · rw [indicator_of_mem hθ]
      exact (hg _).trans hC
    · rw [indicator_of_notMem hθ, abs_zero]
      exact zero_le_one.trans hB
  exact ⟨fun j θ => by
      rw [(value j θ).1]
      exact small (hC₁ j) (by linarith [one j, p₂ j]) θ,
    fun j θ => by
      rw [(value j θ).2]
      exact small (hC₂ j) (by linarith [one j, p₁ j]) θ,
    fun θ hθ => by rw [hP, indicator_of_notMem hθ],
    fun j θ hθ => by rw [(value j θ).1, indicator_of_notMem hθ],
    fun j θ hθ => by rw [(value j θ).2, indicator_of_notMem hθ]⟩

/-- The derivatives of the count profile are bounded uniformly in the cell and the centre. -/
theorem countProfile_jetBound {a : ℝ} (ha : 0 < a) :
    ∃ B ≥ (1 : ℝ), ∀ (S : Lattice) (y : Phys), ChartFits S (2 * a) →
      ProfileJetBound (countProfile_cartesian S y ha) (torusBall S y (2 * a)) B := by
  obtain ⟨B, hB, bound⟩ :=
    exists_translated_jet_bound (ballCount_smooth 0 a) (ballCount_support 0 ha)
  refine ⟨B, hB, fun S y fit => bound S y fit _ fun θ => ?_⟩
  rw [(countProfile_chart S y ha (chartPoint S y) (fun x hx => chartPoint_reducePosition S y _ fit x
    (mem_closedBall_iff_norm.mp hx)) θ 0).1]
  refine congrFun (congrArg _ (funext fun t => ?_)) θ
  exact congrFun (ballCount_translate y a) _

/-- The nuclear cutoff with its derivatives. -/
def nuclearCutoffProfile (S : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) (y : Phys)
    (fit : ChartFits S (2 * r₀)) : WeightedDerivatives.Profile S :=
  ForceBalance.periodicProfile S (f := nuclearChartCutoff S hr₀ y)
    (nuclearChartCutoff_toCell_contDiff S hr₀ y fit)

/-- The derivatives of the nuclear cutoff are bounded uniformly in the cell and the centre. -/
theorem nuclearCutoffProfile_jetBound {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ B ≥ (1 : ℝ), ∀ (S : Lattice) (y : Phys) (fit : ChartFits S (2 * r₀)),
      ProfileJetBound (nuclearCutoffProfile S hr₀ y fit) (torusBall S y (2 * r₀)) B := by
  obtain ⟨B, hB, bound⟩ := exists_translated_jet_bound (nuclearChartBump hr₀).contDiff
    (nuclearChartBump hr₀).tsupport_eq.subset
  refine ⟨B, hB, fun S y fit => bound S y fit _ fun θ => ?_⟩
  by_cases hθ : θ ∈ torusBall S y (2 * r₀)
  · exact (indicator_of_mem (s := torusBall S y (2 * r₀)) hθ _).symm
  · refine Eq.trans ?_ (indicator_of_notMem (s := torusBall S y (2 * r₀)) hθ _).symm
    exact nuclearChartCutoff_eq_zero_of_notMem S hr₀ y hθ

end ThermalCrystals.Ground
