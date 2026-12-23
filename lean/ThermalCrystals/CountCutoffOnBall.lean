module

public import ThermalCrystals.CountBallProfile
public import ThermalCrystals.CountConfigurationCutoff
public import ThermalCrystals.CountBall
public import ThermalCrystals.LocalBallLift

/-! # The gradient and the mass of the cutoff on one ball

The cutoff is built from smooth radial functions of the distance to the centre of the ball. Its
squared gradient is bounded by the squared product of the lower and upper factors, plus a term
supported where the count in the outer ball is at least `b`. The same bound holds for the
expectations in every probability law of the configurations. Where fewer than `K/2` electrons are in
the ball of radius `2r`, the mass of the cutoff is exponentially small. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology Finset
open scoped ContDiff Classical
namespace ThermalCrystals.RadialCountCutoff
open Interacting
variable {N : ℕ}
/-- The smooth radial function of the count in the ball of radius `a`, with support in the ball of
radius `2a`. -/
def countProfile_cartesian (S : Lattice) (z : Phys) {a : ℝ} (ha : 0<a) : WeightedDerivatives.Profile S :=
  compactProfilePeriodization S (ballCount_smooth z a)
    ((isCompact_closedBall z (2*a)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support z ha))

/-- The smooth radial function supported in a strip around the sphere of radius `R`. -/
def collarProfile_cartesian (S : Lattice) (z : Phys) {R r : ℝ} (ℓ : ℝ) (hr : 0<r) (hR : 2*r<R) :
    WeightedDerivatives.Profile S := compactProfilePeriodization S (radialCollar_smooth (ℓ:=ℓ) z hr hR)
      ((isCompact_closedBall z (R+2*r)).of_isClosed_subset (isClosed_tsupport _) (radialCollar_support z hr))

/-- The smoothed count lies between the counts in the balls of radius `a` and `2a`. -/
theorem exists_ball_count (S : Lattice) (z : Phys) (L : Cell → Phys) {Rbig a : ℝ}
    (left : ∀ q ∈ closedBall z Rbig, L (greenProjection S q)=q)
    (ha : 0<a) (pad : 2*a≤Rbig) (x : SectorConfig N) :
    let χ := countProfile_cartesian S z ha
    electronCount (greenProjection S '' closedBall z a) x ≤ profileCount χ.val x ∧
    profileCount χ.val x ≤ electronCount (greenProjection S '' closedBall z (2*a)) x := by
  classical
  intro χ
  rw [profileCount_value,electronCount_eq_sum,electronCount_eq_sum]
  have sup := ballCount_support z ha
  let V := greenProjection S '' closedBall z (2*a)
  have lift := chart_periodized S L (D:=closedBall z (2*a))
    (fun q hq => left q (closedBall_subset_closedBall pad hq)) sup
  have per (θ : Cell) : (greenProjection S '' closedBall z a).indicator (fun _ => (1:ℝ)) θ ≤ χ.val θ ∧
      χ.val θ ≤ V.indicator (fun _ => (1:ℝ)) θ := by
    change _ ≤ periodizedSmear S (ballCount z a) θ ∧ periodizedSmear S (ballCount z a) θ ≤ _
    rw [lift]
    by_cases mem : θ∈V
    · rw [indicator_of_mem mem,indicator_of_mem mem]
      refine ⟨?_,(ballCount_range _ _ _).2⟩
      by_cases core : θ∈greenProjection S '' closedBall z a
      · obtain ⟨q,hq,rfl⟩ := core
        rw [indicator_of_mem (mem_image_of_mem _ hq),left q (closedBall_subset_closedBall (by linarith : a≤Rbig) hq),
          ballCount_plateau z ha hq]
      · rw [indicator_of_notMem core]
        exact (ballCount_range _ _ _).1
    · have core : θ∉greenProjection S '' closedBall z a :=
        fun h => mem (image_mono (closedBall_subset_closedBall (by linarith : a≤2*a)) h)
      dsimp only [V] at mem ⊢
      simp only [indicator_of_notMem core,indicator_of_notMem mem,le_refl,and_self]
  exact ⟨sum_le_sum fun i _ => (per (x i).1).1,sum_le_sum fun i _ => (per (x i).1).2⟩

private theorem profile_sum_bound {S : Lattice} (F : WeightedDerivatives.Profile S)
    {t B : ℝ} (ht : 0 < t)
    (budget : ∀ θ, (∑ j, (t * F.d j θ)^2) ≤ B * F.val θ) (x : SectorConfig N) :
    (∑ k : Fin N × Fin 3, (F.d k.2 (x k.1).1)^2) ≤ (B / t^2) * profileCount F.val x := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ B * profileCount F.val x / t^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
      calc
        _ = ∑ i, ∑ j, (t * F.d j (x i).1)^2 := by
          simp only [Finset.sum_mul, mul_pow]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro j _
          ring
        _ ≤ ∑ i, B * F.val (x i).1 := sum_le_sum fun i _ => budget _
        _ = B * profileCount F.val x := by rw [← Finset.mul_sum, profileCount_value]
    _ = _ := by ring

/-- **The squared gradient of the cutoff** on one configuration. The first term contains the
square of the product of the lower and upper factors. The second is supported where the count in
the outer ball is at least `b`. -/
theorem cutoff_gradient_bound :
    ∃ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (S : Lattice) (z : Phys) {r a t ℓ : ℝ}
      (hr : 0 < r) (ha : 0 < a) (ht : 2*r < t) (_hℓ : 0 < ℓ),
      ℓ ≤ r → 2*r ≤ a → t+2*r ≤ 2*a → 2*a < greenInjectivityRadius S →
      ∀ (K α b : ℝ), 0 ≤ K → 0 < b → ∀ {N : ℕ} (x : SectorConfig N),
      let χ := countProfile_cartesian S z hr
      let ξ := countProfile_cartesian S z ha
      let ρ := collarProfile_cartesian S z ℓ hr ht
      let J := derivatives K α b χ ξ ρ
      let w := lowerCountCutoff K α (profileCount χ.val x) * upperCountCutoff b (profileCount ξ.val x)
      (∑ i, ∑ j, (J.d i j x)^2) ≤
        3 * ((((K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2)) * w^2) +
          (Ici b).indicator (fun _ => A*(D/r^2)/b) (electronCount (torusBall S z (2*a)) x)) := by
  obtain ⟨A, hA, combined⟩ := radialCountCutoff_gradient_cost
  obtain ⟨B, hB, ball⟩ := ballCount_gradient_sq_le
  obtain ⟨C, hC, collar⟩ := radialCollar_gradient_sq_le
  let D := max B C
  have hD : 0 ≤ D := hB.trans (le_max_left _ _)
  refine ⟨A, hA, D, hD, ?_⟩
  intro S z r a t ℓ hr ha ht hℓ lr ra pad fit K α b hK hb N x χ ξ ρ J w
  obtain ⟨_, lift, _, left, _⟩ := Crowding.windowCutoff_lift S z (by linarith : 0 ≤ 2*a) fit
  have ballBound {v : ℝ} (hv : 0 < v) (low : r ≤ v) (room : 2*v ≤ 2*a) :=
    profile_sum_bound (countProfile_cartesian S z hv) hr (B := D) (fun θ => by
      have h := chart_profile_gradient S (ballCount_smooth z v)
        ((isCompact_closedBall z (2*v)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support z hv))
        lift left ((ballCount_support z hv).trans (closedBall_subset_closedBall room)) r B
        (fun y => (ballCount_range z v y).1) (ball z hr low) θ
      exact h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.1)) x
  have collarBound := profile_sum_bound ρ hℓ (B := D) (fun θ => by
    have h := chart_profile_gradient S (radialCollar_smooth (ℓ := ℓ) z hr ht)
      ((isCompact_closedBall z (t+2*r)).of_isClosed_subset (isClosed_tsupport _) (radialCollar_support z hr))
      lift left ((radialCollar_support z hr).trans (closedBall_subset_closedBall pad)) ℓ C
      (fun y => (collarWeight_range _ _ _).1) (collar z hℓ lr ht) θ
    exact h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.1)) x
  have inner := exists_ball_count S z lift left hr (by linarith : 2*r ≤ 2*a) x
  have outer := exists_ball_count S z lift left ha le_rfl x
  have covered : electronCount (greenProjection S '' closedBall z (2*r)) x ≤
      electronCount (greenProjection S '' closedBall z a) x := by
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, image_mono (closedBall_subset_closedBall ra) (mem_filter.mp hi).2⟩
  have bound := combined (ι := Fin N × Fin 3) (K := K) (α := α) (b := b)
    (fun k => χ.d k.2 (x k.1).1) (fun k => ξ.d k.2 (x k.1).1) (fun k => ρ.d k.2 (x k.1).1)
    hK hb (div_nonneg hD (sq_nonneg r)) (div_nonneg hD (sq_nonneg ℓ))
    (inner.2.trans (covered.trans outer.1)) (ballBound hr le_rfl (by linarith))
    (ballBound ha (by linarith) le_rfl) collarBound
  dsimp only at bound
  rw [Fintype.sum_prod_type] at bound
  apply bound.trans
  gcongr
  by_cases member : profileCount ξ.val x ∈ Icc b (2*b)
  · have high : electronCount (torusBall S z (2*a)) x ∈ Ici b := member.1.trans outer.2
    rw [indicator_of_mem member, indicator_of_mem high]
  · rw [indicator_of_notMem member]
    apply indicator_nonneg (fun _ _ => by positivity)

/-- The integrated form of a pointwise bound of the squared gradient. -/
theorem integral_gradient_bound {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (J : ι → κ → Ω → ℝ) (w : Ω → ℝ)
    (H : Set Ω) (C E : ℝ) (mH : MeasurableSet H) (iw : Integrable (fun x => (w x)^2) ν)
    (ij : ∀ i j, Integrable (fun x => (J i j x)^2) ν)
    (cost : ∀ x, (∑ i, ∑ j, (J i j x)^2) ≤ 3*(C*(w x)^2 + H.indicator (fun _ => E) x)) :
    (∑ i, ∑ j, ∫ x, (J i j x)^2 ∂ν) ≤ 3*(C*(∫ x, (w x)^2 ∂ν) + E*ν.real H) := by
  have iF (i) : Integrable (fun x => ∑ j, (J i j x)^2) ν :=
    integrable_finsetSum _ fun j _ => ij i j
  have iH := (integrable_const (μ := ν) E).indicator mH
  have total := integral_mono (integrable_finsetSum _ fun i _ => iF i)
    (((iw.const_mul C).add iH).const_mul 3) cost
  change (∫ x, ∑ i, ∑ j, (J i j x)^2 ∂ν) ≤
    ∫ x, 3*(C*(w x)^2 + H.indicator (fun _ => E) x) ∂ν at total
  have split (i) : (∫ x, ∑ j, (J i j x)^2 ∂ν) = ∑ j, ∫ x, (J i j x)^2 ∂ν :=
    integral_finsetSum _ fun j _ => ij i j
  rw [integral_finsetSum _ (fun i _ => iF i), integral_const_mul,
    integral_add (iw.const_mul C) iH, integral_const_mul, integral_indicator mH,
    setIntegral_const, smul_eq_mul, mul_comm (ν.real H) E] at total
  simpa only [split] using total

/-- **The expected squared gradient of the cutoff** for a probability law of the configurations. It
is bounded by the mass of the product of the lower and upper factors and by the probability of a
high count in the outer ball. -/
theorem kinetic_bound :
    ∃ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (S : Lattice) {N : ℕ} (ν : Measure (SectorConfig N))
      [IsProbabilityMeasure ν] (z : Phys) {r a t ℓ : ℝ}
      (hr : 0 < r) (ha : 0 < a) (ht : 2*r < t) (_hℓ : 0 < ℓ),
      ℓ ≤ r → 2*r ≤ a → t+2*r ≤ 2*a → 2*a < greenInjectivityRadius S →
      ∀ (K α b : ℝ), 0 ≤ K → 0 < b →
      let χ := countProfile_cartesian S z hr
      let ξ := countProfile_cartesian S z ha
      let ρ := collarProfile_cartesian S z ℓ hr ht
      let J := derivatives (N := N) K α b χ ξ ρ
      let w := fun x : SectorConfig N =>
        lowerCountCutoff K α (profileCount χ.val x) * upperCountCutoff b (profileCount ξ.val x)
      let H := {x : SectorConfig N | b ≤ electronCount (torusBall S z (2*a)) x}
      (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
        3 * (((K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2)) * (∫ x, (w x)^2 ∂ν) +
          (A*(D/r^2)/b)*ν.real H) := by
  obtain ⟨A, hA, D, hD, bound⟩ := cutoff_gradient_bound
  refine ⟨A, hA, D, hD, ?_⟩
  intro S N ν _ z r a t ℓ hr ha ht hℓ lr ra pad fit K α b hK hb χ ξ ρ J w H
  let C := (K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2)
  let E := A*(D/r^2)/b
  have contW : Continuous w := ((lowerCountCutoff_smooth K α).continuous.comp
    (profileCount χ.val).continuous).mul ((cap_smooth b).continuous.comp (profileCount ξ.val).continuous)
  have measH : MeasurableSet H := measurableSet_le measurable_const
    (measurable_electronCount (measurableSet_radialCoreBall S z (2*a)))
  have iW := (contW.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  apply integral_gradient_bound ν (fun i j x => J.d i j x) w H C E measH iW
    (fun i j => ((J.d i j).continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro x
  apply (bound S z hr ha ht hℓ lr ra pad fit K α b hK hb x).trans_eq
  by_cases mem : x ∈ H
  · have hh : electronCount (torusBall S z (2*a)) x ∈ Ici b := mem
    simp only [indicator_of_mem mem, indicator_of_mem hh]
    rfl
  · have hh : electronCount (torusBall S z (2*a)) x ∉ Ici b := mem
    simp only [indicator_of_notMem mem, indicator_of_notMem hh]
    rfl

/-- The configurations with at most `K/2` electrons in the ball of radius `2r` contribute at most
`exp(-K^{1+α}/2)` to the mass of the cutoff. -/
theorem cutoff_low_count_mass (S : Lattice) (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν]
    (z : Phys) {r : ℝ} (hr : 0 < r)
    (fit : 2*r < greenInjectivityRadius S) (K α b : ℝ) (hK : 4 ≤ K)
    (ξ ρ : WeightedDerivatives.Profile S) :
    let χ := countProfile_cartesian S z hr
    let E := {x : SectorConfig N | electronCount (torusBall S z (2*r)) x ≤ K / 2}
    (∫ x in E, (cutoff K α b χ ξ ρ x)^2 ∂ν) ≤ Real.exp (-(1/2 : ℝ) * K^(1+α)) := by
  intro χ E
  obtain ⟨_, lift, _, left, _⟩ := Crowding.windowCutoff_lift S z (by linarith : 0 ≤ 2*r) fit
  let A := Real.exp (-(1/2 : ℝ) * K^(1+α))
  have pos : 0 ≤ A := (Real.exp_pos _).le
  have mE : MeasurableSet E := measurableSet_le
    (measurable_electronCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  have cap (v d : ℝ) : (upperCountCutoff d v)^2 ≤ 1 := by
    unfold upperCountCutoff
    exact (sq_le_one_iff₀ (Real.smoothTransition.nonneg _)).mpr (Real.smoothTransition.le_one _)
  calc
    _ ≤ ∫ _ in E, A ∂ν := by
      apply setIntegral_mono_on ((cutoff K α b χ ξ ρ).continuous.pow 2 |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.integrableOn) (integrable_const A).integrableOn mE
      intro x hx
      have low := lowerCountCutoff_low_mass (α := α) hK
        ((exists_ball_count S z lift left hr le_rfl x).2.trans hx)
      change (lowerCountCutoff K α _ * upperCountCutoff b _ * upperCountCutoff (1/4) _)^2 ≤ A
      rw [mul_pow, mul_pow]
      exact ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (cap _ _)).trans
        (mul_le_of_le_one_right (sq_nonneg _) (cap _ _))).trans low
    _ ≤ ∫ _, A ∂ν := setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ => pos)
    _ = _ := by simp [A]

end ThermalCrystals.RadialCountCutoff
