import ThermalCrystals.Ground.TransportChart
import ThermalCrystals.Ground.ShortPairEuclid
import ThermalCrystals.Ground.GroundLocalBudgetCover

/-!
# Signed transport: the short kernel for transported torus pairs (P9)

The short kernel on the supercell torus is `positiveShort S η`, the nonnegative representative
of the periodized Euclidean short kernel `w_a`.

* `pairCount S U ρ q`: the number of pairs `j < i` with one member in `U` and torus separation
  at most `ρ`.
* `positiveShort_eq_zero`, `positiveShort_cellPoint` (E2): the torus kernel vanishes off the
  projected ball of radius `2a`.
* `shortPair_transport` (E4): under the time-`t` map of a local flow with distortion
  `ε ≤ 1`, the short kernel of a pair grows by at most `ε (w_a + B)`, and only for pairs that
  touch the flow ball at separation at most `4a`.
* `pairCount_le_countBudget` (E5): the number of such pairs is at most `3/(8π a³)` times the
  squared-count budget at count radius `5a`.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

section ShortKernel

variable {n : ℕ}

open Classical in
/-- Number of pairs `j < i` with one member in `U` and torus separation at most `ρ`. -/
def pairCount (S : Lattice) (U : Set Cell) (ρ : ℝ) (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i,
    if ((q i).1 ∈ U ∨ (q j).1 ∈ U) ∧ (q i).1 - (q j).1 ∈ radialCoreBall S 0 ρ then 1 else 0

/-! ### The projection and lattice vectors -/

private theorem toCoord_add'' (S : Lattice) (x y : Phys) :
    toCoord S (x + y) = toCoord S x + toCoord S y := by
  unfold toCoord
  exact Matrix.mulVec_add _ _ _

private theorem cellPoint_sub' (S : Lattice) (x y : Phys) :
    cellPoint S (x - y) = cellPoint S x - cellPoint S y := by
  have h := cellPoint_add S (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- Two physical points with the same projection differ by a lattice vector. -/
private theorem exists_lattice_of_cellPoint_eq (S : Lattice) {x y : Phys}
    (h : cellPoint S x = cellPoint S y) :
    ∃ m : Fin 3 → ℤ, (∀ i, toCoord S x i = toCoord S y i + (m i : ℝ)) ∧
      x = y + fromCoord S (fun i => (m i : ℝ)) := by
  have hcoord (i : Fin 3) : ∃ m : ℤ, (m : ℝ) = toCoord S x i - toCoord S y i := by
    have hz : ((toCoord S x i - toCoord S y i : ℝ) : UnitAddCircle) = 0 := by
      have hi : ((toCoord S x i : ℝ) : UnitAddCircle) = (toCoord S y i : UnitAddCircle) :=
        congrFun h i
      rw [AddCircle.coe_sub, hi, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  choose m hm using hcoord
  have hm' : ∀ i, toCoord S x i = toCoord S y i + (m i : ℝ) := fun i => by linarith [hm i]
  refine ⟨m, hm', ?_⟩
  have e : toCoord S x = toCoord S (y + fromCoord S (fun i => (m i : ℝ))) := by
    rw [toCoord_add'', toCoord_fromCoord]
    funext i
    exact hm' i
  rw [← fromCoord_toCoord S x, e, fromCoord_toCoord]

/-! ### The lattice translates of a torus point -/

/-- The representative of a torus point in the unit cube of reduced coordinates with integer
corner `j`. The periodization `greenPeriodize` sums a kernel over these representatives. -/
private def tileRep (S : Lattice) (j : Fin 3 → ℤ) (θ : Cell) : Phys :=
  fromCoord S ((UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ)) θ).val)

private theorem greenPeriodize_eq_tsum (S : Lattice) (f : Phys → ℝ) (θ : Cell) :
    greenPeriodize S f θ = ∑' j : Fin 3 → ℤ, f (tileRep S j θ) := rfl

private theorem cellPoint_tileRep (S : Lattice) (j : Fin 3 → ℤ) (θ : Cell) :
    cellPoint S (tileRep S j θ) = θ := by
  unfold cellPoint tileRep
  rw [toCoord_fromCoord]
  exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm.trans
    ((UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))).symm_apply_apply θ)

private theorem toCoord_tileRep_mem (S : Lattice) (j : Fin 3 → ℤ) (θ : Cell) (i : Fin 3) :
    toCoord S (tileRep S j θ) i ∈ Ioc (j i : ℝ) ((j i : ℝ) + 1) := by
  unfold tileRep
  rw [toCoord_fromCoord]
  exact (UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ)) θ).property i

private theorem tileRep_cellPoint (S : Lattice) (j : Fin 3 → ℤ) {x : Phys}
    (hx : ∀ i, toCoord S x i ∈ Ioc (j i : ℝ) ((j i : ℝ) + 1)) :
    tileRep S j (cellPoint S x) = x := by
  have he : cellPoint S x =
      (UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))).symm ⟨toCoord S x, hx⟩ := by
    rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
    rfl
  unfold tileRep
  rw [he, MeasurableEquiv.apply_symm_apply]
  exact fromCoord_toCoord S x

/-! ### (E2) The short kernel on a fitting ball -/

/-- Off the projected ball of radius `2a` the periodized short kernel vanishes. No size
condition is needed. -/
theorem positiveShort_eq_zero {a : ℝ} {η : NeutralSmear} (hη : GreenSmear a η.profile)
    (S : Lattice) {θ : Cell} (hθ : θ ∉ radialCoreBall S 0 (2 * a)) : positiveShort S η θ = 0 := by
  have hz : greenPeriodize S (shortKernel η.profile) θ = 0 := by
    rw [greenPeriodize_eq_tsum]
    refine (tsum_congr fun j => ?_).trans tsum_zero
    refine shortKernel_zero_outside newtonEnclosedMassLaw hη (le_of_lt ?_)
    by_contra hcon
    exact hθ ⟨tileRep S j θ, mem_closedBall_zero_iff.mpr (not_lt.mp hcon),
      cellPoint_tileRep S j θ⟩
  unfold positiveShort
  rw [hz, max_self]

/-- Below twice a fitting radius `ρ ≥ 2a` the periodized short kernel is the Euclidean kernel:
every other lattice translate of the displacement is longer than `2ρ ≥ 2a`. -/
theorem positiveShort_cellPoint {a : ℝ} {η : NeutralSmear} (hη : GreenSmear a η.profile)
    {S : Lattice} {ρ : ℝ} (hρ : 2 * a ≤ ρ) (hfit : ChartFits S ρ) {x : Phys} (hx0 : x ≠ 0)
    (hx : ‖x‖ ≤ 2 * ρ) : positiveShort S η (cellPoint S x) = shortKernel η.profile x := by
  have ha := hη.radius_pos
  let j₀ : Fin 3 → ℤ := fun i => ⌈toCoord S x i⌉ - 1
  have hj₀ : ∀ i, toCoord S x i ∈ Ioc ((j₀ i : ℤ) : ℝ) ((j₀ i : ℝ) + 1) := by
    intro i
    simp only [j₀, Int.cast_sub, Int.cast_one, mem_Ioc]
    exact ⟨by linarith [Int.ceil_lt_add_one (toCoord S x i)],
      by linarith [Int.le_ceil (toCoord S x i)]⟩
  have h0 : tileRep S j₀ (cellPoint S x) = x := tileRep_cellPoint S j₀ hj₀
  have hother : ∀ j : Fin 3 → ℤ, j ≠ j₀ →
      shortKernel η.profile (tileRep S j (cellPoint S x)) = 0 := by
    intro j hj
    obtain ⟨m, hmc, hm⟩ :=
      exists_lattice_of_cellPoint_eq S (cellPoint_tileRep S j (cellPoint S x))
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hj
      funext i
      have h1 := toCoord_tileRep_mem S j (cellPoint S x) i
      have h2 := hj₀ i
      have h3 := hmc i
      simp only [Pi.zero_apply, Int.cast_zero, add_zero] at h3
      rw [h3] at h1
      have b1 : (j i : ℝ) < (j₀ i : ℝ) + 1 := by linarith [h1.1, h2.2]
      have b2 : (j₀ i : ℝ) < (j i : ℝ) + 1 := by linarith [h1.2, h2.1]
      have c1 : j i < j₀ i + 1 := by exact_mod_cast b1
      have c2 : j₀ i < j i + 1 := by exact_mod_cast b2
      omega
    have hgap := chartFits_gap S ρ hfit m hm0
    have e : fromCoord S (fun i => (m i : ℝ)) = tileRep S j (cellPoint S x) - x :=
      eq_sub_of_add_eq' hm.symm
    have hn : ‖fromCoord S (fun i => (m i : ℝ))‖ ≤ ‖tileRep S j (cellPoint S x)‖ + ‖x‖ := by
      rw [e]
      exact norm_sub_le _ _
    exact shortKernel_zero_outside newtonEnclosedMassLaw hη (by linarith)
  have hz : greenPeriodize S (shortKernel η.profile) (cellPoint S x) =
      shortKernel η.profile x := by
    rw [greenPeriodize_eq_tsum, tsum_eq_single j₀ hother, h0]
  unfold positiveShort
  rw [hz]
  exact max_eq_left (shortKernel_bounds newtonEnclosedMassLaw hη hx0).1

/-! ### (E4) Transported torus pairs -/

/-- Two points of the chart region centred at `c`, one of them within `R` of `c`, whose
projections are at torus separation at most `r`, are at Euclidean distance at most `r`, when
the radius `R + r` fits. -/
private theorem chart_sub_norm_le {S : Lattice} {c : Phys} {R r : ℝ}
    (hfit : ChartFits S (R + r)) {x₁ x₂ : Phys}
    (h₁ : x₁ ∈ hardyChartRegion S (centredChart S c))
    (h₂ : x₂ ∈ hardyChartRegion S (centredChart S c)) (hU : ‖x₁ - c‖ ≤ R ∨ ‖x₂ - c‖ ≤ R)
    (hclose : cellPoint S x₁ - cellPoint S x₂ ∈ radialCoreBall S 0 r) : ‖x₁ - x₂‖ ≤ r := by
  obtain ⟨d, hd, hdθ⟩ := hclose
  have hd' : ‖d‖ ≤ r := mem_closedBall_zero_iff.mp hd
  have hdθ' : cellPoint S d = cellPoint S x₁ - cellPoint S x₂ := hdθ
  rcases hU with h | h
  · have hy : ‖(x₁ - d) - c‖ ≤ R + r := by
      have e : (x₁ - d) - c = (x₁ - c) - d := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add h hd')
    have e : cellPoint S (x₁ - d) = cellPoint S x₂ := by
      rw [cellPoint_sub', hdθ', sub_sub_cancel]
    have e1 := chartPoint_cellPoint S c (R + r) hfit (x₁ - d) hy
    rw [e, chartPoint_cellPoint_of_mem S c h₂] at e1
    rw [e1, sub_sub_cancel]
    exact hd'
  · have hy : ‖(x₂ + d) - c‖ ≤ R + r := by
      have e : (x₂ + d) - c = (x₂ - c) + d := by abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add h hd')
    have e : cellPoint S (x₂ + d) = cellPoint S x₁ := by
      rw [cellPoint_add, hdθ', add_sub_cancel]
    have e1 := chartPoint_cellPoint S c (R + r) hfit (x₂ + d) hy
    rw [e, chartPoint_cellPoint_of_mem S c h₁] at e1
    rw [e1, add_sub_cancel_left]
    exact hd'

open Classical in
/-- **(E4) (P9) for transported torus pairs.** Under the time-`t` map of a local flow with
distortion `ε ≤ 1`, the short kernel of a pair grows by at most `ε (w_a + B)`, and only pairs
touching the flow ball at separation at most `4a` can gain. -/
theorem shortPair_transport (a : ℝ) (η : NeutralSmear) (B : ℝ) (hη : GreenSmear a η.profile)
    (hB : SmearKernelFacts a η.profile B) (S : Lattice) (c : Phys) (R V K K₂ : ℝ)
    (v : Phys → Phys) (φ : ℝ → Phys → Phys) (h : LocalFlow c R V K K₂ v φ) (hR : 0 ≤ R)
    (hfit : ChartFits S (R + 4 * a)) (t : ℝ) (hε : distortion K t ≤ 1) (θ₁ θ₂ : Cell) :
    positiveShort S η (cellPush S c (φ t) θ₁ - cellPush S c (φ t) θ₂) -
        positiveShort S η (θ₁ - θ₂) ≤
      if (θ₁ ∈ radialCoreBall S c R ∨ θ₂ ∈ radialCoreBall S c R) ∧
          θ₁ - θ₂ ∈ radialCoreBall S 0 (4 * a)
      then distortion K t * (positiveShort S η (θ₁ - θ₂) + B) else 0 := by
  have hv := h.isField
  have hφ := h.isFlow
  have ha := hη.radius_pos
  have hexp : Real.exp (K * |t|) = 1 + distortion K t := by
    unfold distortion
    ring
  have hε0 : 0 ≤ distortion K t := by
    unfold distortion
    linarith [Real.one_le_exp (mul_nonneg hv.nonneg (abs_nonneg t))]
  have hid : ∀ x, R ≤ ‖x - c‖ → φ t x = x := fun x hx =>
    hφ.apply_of_eq_zero hv (h.support x hx) t
  have hinj : Function.Injective (φ t) := (hφ.bijective hv t).injective
  have hw0 : ∀ θ, 0 ≤ positiveShort S η θ := fun θ => le_max_right _ _
  have e₁ : cellPoint S (chartPoint S c θ₁) = θ₁ := cellPoint_chartPoint S c θ₁
  have e₂ : cellPoint S (chartPoint S c θ₂) = θ₂ := cellPoint_chartPoint S c θ₂
  have hpush : cellPush S c (φ t) θ₁ - cellPush S c (φ t) θ₂ =
      cellPoint S (φ t (chartPoint S c θ₁) - φ t (chartPoint S c θ₂)) := by
    rw [cellPoint_sub']
    rfl
  have hdiff : θ₁ - θ₂ = cellPoint S (chartPoint S c θ₁ - chartPoint S c θ₂) := by
    rw [cellPoint_sub', e₁, e₂]
  have hrev : ‖chartPoint S c θ₁ - chartPoint S c θ₂‖ ≤
      (1 + distortion K t) * ‖φ t (chartPoint S c θ₁) - φ t (chartPoint S c θ₂)‖ := by
    have h1 := hφ.norm_sub_le hv (-t) (φ t (chartPoint S c θ₁)) (φ t (chartPoint S c θ₂))
    rwa [hφ.neg_apply hv, hφ.neg_apply hv, abs_neg, hexp] at h1
  by_cases hU : θ₁ ∈ radialCoreBall S c R ∨ θ₂ ∈ radialCoreBall S c R
  swap
  · have hU' := not_or.mp hU
    rw [cellPush_eq_self S c (fun x hx => hid x hx.le) hU'.1,
      cellPush_eq_self S c (fun x hx => hid x hx.le) hU'.2, sub_self,
      ite_eq_right fun hc => hU hc.1]
  · have hfitR : ChartFits S R := chartFits_mono hfit (by linarith)
    have hU' : ‖chartPoint S c θ₁ - c‖ ≤ R ∨ ‖chartPoint S c θ₂ - c‖ ≤ R :=
      hU.imp (mem_radialCoreBall_iff_chartPoint hfit (by linarith) c θ₁).mp
        (mem_radialCoreBall_iff_chartPoint hfit (by linarith) c θ₂).mp
    have hreg₁ := chartPoint_mem_chartRegion S c θ₁
    have hreg₂ := chartPoint_mem_chartRegion S c θ₂
    by_cases hclose : θ₁ - θ₂ ∈ radialCoreBall S 0 (4 * a)
    · rw [ite_eq_left ⟨hU, hclose⟩]
      by_cases heq : θ₁ = θ₂
      · rw [heq, sub_self, sub_self, sub_self]
        exact mul_nonneg hε0 (add_nonneg (hw0 0) hB.bound_nonneg)
      · have hx12 : chartPoint S c θ₁ ≠ chartPoint S c θ₂ := fun hh =>
          heq (by rw [← e₁, ← e₂, hh])
        have hd : ‖chartPoint S c θ₁ - chartPoint S c θ₂‖ ≤ 4 * a :=
          chart_sub_norm_le hfit hreg₁ hreg₂ hU' (by rwa [e₁, e₂])
        have hd' : ‖φ t (chartPoint S c θ₁) - φ t (chartPoint S c θ₂)‖ ≤
            (1 + distortion K t) * ‖chartPoint S c θ₁ - chartPoint S c θ₂‖ := by
          rw [← hexp]
          exact hφ.norm_sub_le hv t _ _
        have hne' : φ t (chartPoint S c θ₁) ≠ φ t (chartPoint S c θ₂) := fun hh =>
          hx12 (hinj hh)
        have hnew : ‖φ t (chartPoint S c θ₁) - φ t (chartPoint S c θ₂)‖ ≤
            2 * (R + 4 * a) := by
          nlinarith [norm_nonneg (chartPoint S c θ₁ - chartPoint S c θ₂)]
        rw [hpush, hdiff,
          positiveShort_cellPoint hη (by linarith) hfit (sub_ne_zero.mpr hne') hnew,
          positiveShort_cellPoint hη (by linarith) hfit (sub_ne_zero.mpr hx12) (by linarith)]
        have key := shortKernel_transport hB hε0 hx12 hrev
        have hwn := hB.nonneg _ (sub_ne_zero.mpr hx12)
        split_ifs at key with hlt
        · exact key
        · exact key.trans (mul_nonneg hε0 (add_nonneg hwn hB.bound_nonneg))
    · rw [ite_eq_right fun hc => hclose hc.2]
      have hzero : positiveShort S η (cellPush S c (φ t) θ₁ - cellPush S c (φ t) θ₂) = 0 := by
        apply positiveShort_eq_zero hη
        intro hmem
        apply hclose
        have hball : ∀ x : Phys, ‖x - c‖ ≤ R → ‖φ t x - c‖ ≤ R := fun x hx =>
          mem_closedBall_iff_norm.mp (hφ.mapsTo_closedBall hv (c := c) (R := R)
            (fun y hy => h.support y (le_of_lt (lt_of_not_ge fun hle =>
              hy (mem_closedBall_iff_norm.mpr hle)))) t (mem_closedBall_iff_norm.mpr hx))
        have hnew : ‖φ t (chartPoint S c θ₁) - φ t (chartPoint S c θ₂)‖ ≤ 2 * a :=
          chart_sub_norm_le (R := R) (r := 2 * a) (chartFits_mono hfit (by linarith))
            ((apply_mem_chartRegion_iff S c R (φ t) hfitR hinj hid _).mpr hreg₁)
            ((apply_mem_chartRegion_iff S c R (φ t) hfitR hinj hid _).mpr hreg₂)
            (hU'.imp (hball _) (hball _)) hmem
        have hd : ‖chartPoint S c θ₁ - chartPoint S c θ₂‖ ≤ 4 * a := by
          nlinarith [norm_nonneg (φ t (chartPoint S c θ₁) - φ t (chartPoint S c θ₂))]
        rw [hdiff]
        exact ⟨_, mem_closedBall_zero_iff.mpr hd, rfl⟩
      rw [hzero]
      linarith [hw0 (θ₁ - θ₂)]

/-! ### (E5) Close pairs and the squared-count budget -/

/-- For nonnegative weights the sum over unordered pairs is at most half the squared total. -/
private theorem pairSum_le_sq (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, ∑ j ∈ Finset.Iio i, x i * x j ≤ (∑ i, x i) ^ 2 / 2 := by
  have tri (i : Fin n) :
      (∑ j ∈ Finset.Iio i, x i * x j) = ∑ j, if j < i then x i * x j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have A : (∑ i, ∑ j ∈ Finset.Iio i, x i * x j) =
      ∑ i, ∑ j, if j < i then x i * x j else 0 :=
    Finset.sum_congr rfl fun i _ => tri i
  have A' : (∑ i, ∑ j ∈ Finset.Iio i, x i * x j) =
      ∑ i, ∑ j, if i < j then x i * x j else 0 := by
    rw [A, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  have total : (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by
    rw [sq, Finset.sum_mul_sum]
  have key : (∑ i, ∑ j, if j < i then x i * x j else 0) +
      (∑ i, ∑ j, if i < j then x i * x j else 0) ≤ ∑ i, ∑ j, x i * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hp := mul_nonneg (hx i) (hx j)
    rcases lt_trichotomy j i with hji | hji | hji
    · rw [ite_eq_left hji, ite_eq_right hji.not_gt, add_zero]
    · rw [ite_eq_right (hji ▸ lt_irrefl _), ite_eq_right (hji ▸ lt_irrefl _), add_zero]
      exact hp
    · rw [ite_eq_right hji.not_gt, ite_eq_left hji, zero_add]
  linarith [key, A, A', total]

/-- The set of centre displacements `v` whose projected ball about `c + v` contains a given
torus point is measurable. -/
private theorem measurableSet_centres (S : Lattice) (c : Phys) (r : ℝ) (θ : Cell) :
    MeasurableSet {v : Phys | θ ∈ radialCoreBall S (c + v) r} := by
  have e : {v : Phys | θ ∈ radialCoreBall S (c + v) r} =
      (fun v : Phys => θ - cellPoint S (c + v)) ⁻¹' radialCoreBall S 0 r := by
    ext v
    exact LocalBudget.mem_radialCoreBall_iff_sub S (c + v) r θ
  rw [e]
  exact (measurable_const.sub ((measurable_cellPoint S).comp (measurable_const_add c)))
    (measurableSet_radialCoreBall S 0 r)

/-- **(E5) Close pairs are counted by the squared-count budget.** For a pair at torus
separation at most `4a` with one member in the projected ball of radius `R`, both members lie
in the projected ball of radius `5a` about `c + v` for every `v` in a ball of radius `a` inside
the ball of radius `R + a`. Averaging over that ball, and bounding the number of unordered
pairs in a ball by half the squared count, gives the constant `3/(8π a³)`. No injectivity
radius is needed. -/
theorem pairCount_le_countBudget (S : Lattice) (c : Phys) (R a : ℝ) (ha : 0 < a) (_hR : 0 ≤ R)
    (n : ℕ) (q : Fin n → Cell × Fin 2) :
    pairCount S (radialCoreBall S c R) (4 * a) q ≤
      3 / (8 * Real.pi * a ^ 3) * countBudget S c (closedBall 0 (R + a)) (5 * a) q := by
  classical
  let T (i : Fin n) : Set Phys := {v | (q i).1 ∈ radialCoreBall S (c + v) (5 * a)}
  have hT (i : Fin n) : MeasurableSet (T i) := measurableSet_centres S c (5 * a) (q i).1
  let χ (i : Fin n) (v : Phys) : ℝ := (T i).indicator (fun _ => (1 : ℝ)) v
  have hχ0 (i : Fin n) (v : Phys) : 0 ≤ χ i v := indicator_nonneg (fun _ _ => zero_le_one) v
  have hprod (i j : Fin n) (v : Phys) :
      χ i v * χ j v = (T i ∩ T j).indicator (fun _ => (1 : ℝ)) v := by
    by_cases hi : v ∈ T i <;> by_cases hj : v ∈ T j <;> simp [χ, hi, hj]
  have hint (i j : Fin n) :
      IntegrableOn (fun v => χ i v * χ j v) (closedBall (0 : Phys) (R + a)) := by
    simp only [hprod]
    exact (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).indicator
      ((hT i).inter (hT j))
  have hcount (v : Phys) :
      taggedCount (radialCoreBall S (c + v) (5 * a)) q = ∑ i, χ i v := by
    rw [LocalBudget.taggedCount_eq_sum]
    rfl
  have hcb : countBudget S c (closedBall 0 (R + a)) (5 * a) q =
      ∫ v in closedBall (0 : Phys) (R + a), (∑ i, χ i v) ^ 2 := by
    unfold countBudget
    simp only [hcount]
  -- a good pair forces a whole ball of centres
  have hpair (i j : Fin n)
      (hgood : ((q i).1 ∈ radialCoreBall S c R ∨ (q j).1 ∈ radialCoreBall S c R) ∧
        (q i).1 - (q j).1 ∈ radialCoreBall S 0 (4 * a)) :
      Real.pi * 4 / 3 * a ^ 3 ≤ ∫ v in closedBall (0 : Phys) (R + a), χ i v * χ j v := by
    obtain ⟨y, hyO, hyi, hyj⟩ : ∃ y : Phys, closedBall y a ⊆ closedBall (0 : Phys) (R + a) ∧
        closedBall y a ⊆ T i ∧ closedBall y a ⊆ T j := by
      obtain ⟨hU, d, hd, hdθ⟩ := hgood
      have hd' : ‖d‖ ≤ 4 * a := mem_closedBall_zero_iff.mp hd
      have hdθ' : cellPoint S d = (q i).1 - (q j).1 := hdθ
      have near : ∀ x : Phys, ‖x - c‖ ≤ R → ∀ v ∈ closedBall (x - c) a,
          v ∈ closedBall (0 : Phys) (R + a) ∧ ‖x - (c + v)‖ ≤ a := by
        intro x hx v hv
        have hv' : ‖v - (x - c)‖ ≤ a := mem_closedBall_iff_norm.mp hv
        refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
        · calc ‖v‖ = ‖(v - (x - c)) + (x - c)‖ := by rw [sub_add_cancel]
            _ ≤ ‖v - (x - c)‖ + ‖x - c‖ := norm_add_le _ _
            _ ≤ R + a := by linarith
        · have e : x - (c + v) = -(v - (x - c)) := by abel
          rw [e, norm_neg]
          exact hv'
      rcases hU with ⟨x, hx, hxθ⟩ | ⟨x, hx, hxθ⟩
      · have hx' : ‖x - c‖ ≤ R := mem_closedBall_iff_norm.mp hx
        have hxθ' : cellPoint S x = (q i).1 := hxθ
        refine ⟨x - c, fun v hv => (near x hx' v hv).1, fun v hv => ?_, fun v hv => ?_⟩
        · exact ⟨x, mem_closedBall_iff_norm.mpr (by linarith [(near x hx' v hv).2]), hxθ⟩
        · refine ⟨x - d, mem_closedBall_iff_norm.mpr ?_, ?_⟩
          · have e : x - d - (c + v) = (x - (c + v)) - d := by abel
            rw [e]
            exact (norm_sub_le _ _).trans (by linarith [(near x hx' v hv).2])
          · change cellPoint S (x - d) = (q j).1
            rw [cellPoint_sub', hxθ', hdθ', sub_sub_cancel]
      · have hx' : ‖x - c‖ ≤ R := mem_closedBall_iff_norm.mp hx
        have hxθ' : cellPoint S x = (q j).1 := hxθ
        refine ⟨x - c, fun v hv => (near x hx' v hv).1, fun v hv => ?_, fun v hv => ?_⟩
        · refine ⟨x + d, mem_closedBall_iff_norm.mpr ?_, ?_⟩
          · have e : x + d - (c + v) = (x - (c + v)) + d := by abel
            rw [e]
            exact (norm_add_le _ _).trans (by linarith [(near x hx' v hv).2])
          · change cellPoint S (x + d) = (q i).1
            rw [cellPoint_add, hxθ', hdθ', add_sub_cancel]
        · exact ⟨x, mem_closedBall_iff_norm.mpr (by linarith [(near x hx' v hv).2]), hxθ⟩
    have hone : ∫ v in closedBall y a, χ i v * χ j v = Real.pi * 4 / 3 * a ^ 3 := by
      rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (1 : ℝ))
        (fun v hv => by
          change χ i v * χ j v = 1
          rw [hprod, indicator_of_mem (show v ∈ T i ∩ T j from ⟨hyi hv, hyj hv⟩)]),
        setIntegral_const, Measure.real, EuclideanSpace.volume_closedBall_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
      ring
    rw [← hone]
    exact setIntegral_mono_set (hint i j)
      (ae_of_all _ fun v => mul_nonneg (hχ0 i v) (hχ0 j v)) (Filter.Eventually.of_forall hyO)
  have hsum : Real.pi * 4 / 3 * a ^ 3 * pairCount S (radialCoreBall S c R) (4 * a) q ≤
      ∑ i, ∑ j ∈ Finset.Iio i, ∫ v in closedBall (0 : Phys) (R + a), χ i v * χ j v := by
    unfold pairCount
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hgood
    · rw [mul_one]
      exact hpair i j hgood
    · rw [mul_zero]
      exact integral_nonneg fun v => mul_nonneg (hχ0 i v) (hχ0 j v)
  have hpairs : IntegrableOn (fun v => ∑ i, ∑ j ∈ Finset.Iio i, χ i v * χ j v)
      (closedBall (0 : Phys) (R + a)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  have hint2 : (∑ i, ∑ j ∈ Finset.Iio i,
      ∫ v in closedBall (0 : Phys) (R + a), χ i v * χ j v) =
      ∫ v in closedBall (0 : Phys) (R + a), ∑ i, ∑ j ∈ Finset.Iio i, χ i v * χ j v := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
  have hsq : IntegrableOn (fun v => (∑ i, χ i v) ^ 2 / 2)
      (closedBall (0 : Phys) (R + a)) := by
    have e : (fun v => (∑ i, χ i v) ^ 2 / 2) = fun v => (∑ i, ∑ j, χ i v * χ j v) / 2 := by
      funext v
      rw [sq, Finset.sum_mul_sum]
    rw [e]
    exact (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint i j).div_const 2
  have hle : (∫ v in closedBall (0 : Phys) (R + a),
      ∑ i, ∑ j ∈ Finset.Iio i, χ i v * χ j v) ≤
      ∫ v in closedBall (0 : Phys) (R + a), (∑ i, χ i v) ^ 2 / 2 :=
    integral_mono hpairs hsq fun v => pairSum_le_sq (fun i => χ i v) (fun i => hχ0 i v)
  have hhalf : (∫ v in closedBall (0 : Phys) (R + a), (∑ i, χ i v) ^ 2 / 2) =
      countBudget S c (closedBall 0 (R + a)) (5 * a) q / 2 := by
    rw [hcb, integral_div]
  have hpos : 0 < Real.pi * 4 / 3 * a ^ 3 := by positivity
  have hfin : Real.pi * 4 / 3 * a ^ 3 * pairCount S (radialCoreBall S c R) (4 * a) q ≤
      countBudget S c (closedBall 0 (R + a)) (5 * a) q / 2 := by
    linarith [hsum, hint2, hle, hhalf]
  have e : 3 / (8 * Real.pi * a ^ 3) * countBudget S c (closedBall 0 (R + a)) (5 * a) q =
      (countBudget S c (closedBall 0 (R + a)) (5 * a) q / 2) / (Real.pi * 4 / 3 * a ^ 3) := by
    field_simp
    ring
  rw [e, le_div_iff₀ hpos]
  linarith [hfin]

end ShortKernel

end Transport

end ThermalCrystals.Ground
