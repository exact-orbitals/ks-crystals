import ThermalCrystals.Ground.TheoremJGainLeavesStatements
import ThermalCrystals.Ground.TheoremJReceiverHolder
import ThermalCrystals.Ground.TheoremJStatements

/-!
# Theorem J (I-A′)(iii): generic parts of the centred gain

* `MixedSobolev.tagFlip`, `MixedSobolev.reflect`: the reflection `(X, y) ↦ (−X, y)` of the mixed
  chart and of mixed rows; `representative_reflect`: `rep (reflect g) z = rep g (−X, y)`.
* `MixedSobolev.tagProfile_even`: a row whose representative is even in `X` has an even tag
  profile.
* `mixedPointValue_clm`: the point value commutes with continuous linear maps.
* `centredGain_of_row`: if `a = G · rep w` on a chart ball, with `G` continuous, `G(0, y) ≠ 0`,
  `G(X, y) − G(X, 0) = O(‖y‖^{1/2})`, the tag profile of `w` even, and `a` zero on the axis, then
  `a` has the centred gain. The tag-profile remainder (`even_tagProfile_remainder`) gives
  `o(‖X‖^{3/2})`, and (L2) `receiverValue_holder` gives the `y`-modulus.
* `exists_even_row`: if `a = G · rep w` on a chart ball where `a` and `G` are tag-radial and
  `G ≠ 0`, the even part of `w` has an even tag profile and represents `a` there too.
-/

noncomputable section
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground

namespace MixedSobolev

/-- The reflection `(X, y) ↦ (−X, y)` of the mixed chart. -/
def tagFlip (d : ℕ) : Chart d ≃ₜ Chart d :=
  (Homeomorph.neg (Tag d)).prodCongr (Homeomorph.refl Receiver)

@[simp] theorem tagFlip_apply {d : ℕ} (z : Chart d) : tagFlip d z = (-z.1, z.2) := rfl

theorem tagFlip_tagFlip {d : ℕ} (z : Chart d) : tagFlip d (tagFlip d z) = z := by
  simp

theorem tagFlip_measurePreserving (d : ℕ) :
    MeasurePreserving (tagFlip d) (volume : Measure (Chart d)) volume := by
  have h := (LinearIsometryEquiv.neg ℝ (E := Tag d)).measurePreserving.prod
    (MeasurePreserving.id (volume : Measure Receiver))
  exact h

/-- The reflected row `g(−X, y)`. -/
def reflect {d : ℕ} (g : Row d) : Row d :=
  Lp.compMeasurePreserving (tagFlip d) (tagFlip_measurePreserving d) g

theorem norm_reflect {d : ℕ} (g : Row d) : ‖reflect g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g _

theorem kernelFun_tagFlip {d : ℕ} (z p : Chart d) :
    kernelFun z (tagFlip d p) = kernelFun (tagFlip d z) p := by
  simp only [kernelFun, tagFlip_apply, inner_neg_left, inner_neg_right, mixedWeight,
    CriticalFourier.weight, norm_neg]

theorem representative_reflect {d : ℕ} (g : Row d) (z : Chart d) :
    representative (reflect g) z = representative g (tagFlip d z) := by
  rw [representative_eq_integral, representative_eq_integral]
  have h1 : (∫ p, (starRingEnd ℂ) (kernelFun z p) * reflect g p) =
      ∫ p, (starRingEnd ℂ) (kernelFun z p) * g (tagFlip d p) := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving g (tagFlip_measurePreserving d)] with p hp
    rw [show reflect g p = _ from hp]
    rfl
  rw [h1]
  have h2 := (tagFlip_measurePreserving d).integral_comp (tagFlip d).measurableEmbedding
    (fun q => (starRingEnd ℂ) (kernelFun z (tagFlip d q)) * g q)
  simp only [tagFlip_tagFlip] at h2
  rw [h2]
  simp only [kernelFun_tagFlip]

/-- The even part of a row. -/
def evenPart {d : ℕ} (g : Row d) : Row d := (1 / 2 : ℂ) • (g + reflect g)

theorem norm_evenPart_le {d : ℕ} (g : Row d) : ‖evenPart g‖ ≤ ‖g‖ := by
  unfold evenPart
  rw [norm_smul]
  have h := norm_add_le g (reflect g)
  rw [norm_reflect] at h
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this]
  linarith

theorem representative_evenPart {d : ℕ} (g : Row d) (z : Chart d) :
    representative (evenPart g) z =
      (1 / 2 : ℂ) * (representative g z + representative g (tagFlip d z)) := by
  simp only [evenPart, representative, inner_smul_right, inner_add_right]
  rw [← representative, ← representative, ← representative, representative_reflect]

/-- A row whose representative is even in `X` has an even tag profile. -/
theorem tagProfile_even {d : ℕ} (g : Row d)
    (h : ∀ (X : Tag d) (y : Receiver), representative g (-X, y) = representative g (X, y)) :
    Function.Even (tagProfile g) := by
  intro X
  apply receiverValue_injective
  funext y
  rw [← representative_eq_receiverValue, ← representative_eq_receiverValue]
  exact h X y

theorem receiverValue_sub (u v : ReceiverRow) (y : Receiver) :
    receiverValue (u - v) y = receiverValue u y - receiverValue v y := by
  simp only [receiverValue, inner_sub_right]

end MixedSobolev

/-- The mixed point value commutes with continuous linear maps. -/
theorem mixedPointValue_clm {n m a b : ℕ} (hna : n < 2 * a) (hmb : m < 2 * b)
    {K K' : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [InnerProductSpace ℝ K']
    [IsScalarTower ℝ ℂ K'] [CompleteSpace K']
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}
    (hJ : IsMixedSobolevJet a b J) (T : K →L[ℝ] K') (X : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    mixedPointValue (fun w v z => T (J w v z)) X y = T (mixedPointValue J X y) := by
  obtain ⟨_, _, hD⟩ := mixed_pointValue.{0} n m a b hna hmb
  have h1 := hD K J hJ
  have h2 := hD K' _ (hJ.map_clm T)
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      T (mixedPointValue J z.1 z.2) := T.continuous.comp h1.1
  have hae : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      mixedPointValue (fun w v z => T (J w v z)) z.1 z.2) =ᵐ[volume]
      fun z => T (mixedPointValue J z.1 z.2) := by
    filter_upwards [h1.2.1, h2.2.1] with z hz1 hz2
    rw [hz2, hz1]
  have := (Continuous.ae_eq_iff_eq volume h2.1 hc).1 hae
  exact congrFun this (X, y)

open AxisBootstrap in
/-- **Centred gain from a row with even tag profile.** -/
theorem centredGain_of_row {d : ℕ} {L : ℝ} (hL : 0 < L) {a G : Chart d → ℂ}
    (hG : Continuous G)
    (hGy : (fun z : Chart d => G z - G (z.1, 0)) =O[𝓝 0] fun z => ‖z.2‖ ^ (1 / 2 : ℝ))
    (hGne : ∀ y : Dim 1, G (0, y) ≠ 0) (w : MixedSobolev.Row d)
    (heven : Function.Even (MixedSobolev.tagProfile w))
    (heq : ∀ z ∈ ball (0 : Chart d) L, a z = G z * MixedSobolev.representative w z)
    (h0 : ∀ y : Dim 1, ‖y‖ < L → a (0, y) = 0) : CentredGain a := by
  obtain ⟨C₂, hC₂, hRV⟩ := receiverValue_holder
  obtain ⟨-, hsmall⟩ := MixedSobolev.even_tagProfile_remainder w heven
  let tp := MixedSobolev.tagProfile w
  let v : Chart d → MixedSobolev.ReceiverRow := fun z => tp z.1 - tp 0
  -- the axis profile vanishes on the receiver ball
  have hax : ∀ y : Dim 1, ‖y‖ < L → MixedSobolev.receiverValue (tp 0) y = 0 := by
    intro y hy
    have hy0 : ((0 : Dim (2*d+1)), y) ∈ ball (0 : Chart d) L := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact hy
    have h := heq _ hy0
    rw [h0 y hy] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (hGne y)
    rw [MixedSobolev.representative_eq_receiverValue] at h'
    exact h'
  -- `a` on the ball through `v`
  have hrep : ∀ z ∈ ball (0 : Chart d) L, a z = G z * MixedSobolev.receiverValue (v z) z.2 := by
    intro z hz
    rw [heq z hz, MixedSobolev.representative_eq_receiverValue, MixedSobolev.receiverValue_sub,
      hax z.2 ((norm_snd_le z).trans_lt (mem_ball_zero_iff.1 hz)), sub_zero]
  have hv : (fun z : Chart d => v z) =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) :=
    hsmall.comp_tendsto (continuous_fst.tendsto' (0 : Chart d) 0 rfl)
  have hball : ∀ᶠ z in 𝓝 (0 : Chart d), z ∈ ball (0 : Chart d) L := ball_mem_nhds 0 hL
  have hGb : ∀ᶠ z in 𝓝 (0 : Chart d), ‖G z‖ ≤ ‖G 0‖ + 1 :=
    (hG.norm.tendsto 0).eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨?_, ?_⟩
  · -- smallness
    have hO : a =O[𝓝 0] fun z => v z := by
      refine IsBigO.of_bound ((‖G 0‖ + 1) * C₂) ?_
      filter_upwards [hball, hGb] with z hz hGz
      rw [hrep z hz, norm_mul]
      calc ‖G z‖ * ‖MixedSobolev.receiverValue (v z) z.2‖ ≤ (‖G 0‖ + 1) * (C₂ * ‖v z‖) :=
            mul_le_mul hGz (hRV _ _).1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact hO.trans_isLittleO hv
  · -- Hölder modulus in `y`
    obtain ⟨Cg, hCg⟩ := hGy.bound
    have hy1 : ∀ᶠ z in 𝓝 (0 : Chart d), ‖z.2‖ ≤ 1 := by
      have : Tendsto (fun z : Chart d => ‖z.2‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_snd.norm.tendsto (0 : Chart d))
      exact this.eventually (ge_mem_nhds one_pos)
    have hO : (fun z => a z - a (z.1, 0)) =O[𝓝 0]
        fun z => ‖v z‖ * ‖z.2‖ ^ (1 / 2 : ℝ) := by
      refine IsBigO.of_bound ((‖G 0‖ + 1) * C₂ + |Cg| * C₂) ?_
      filter_upwards [hball, hGb, hCg, hy1] with z hz hGz hCz hz1
      have hz0 : (z.1, (0 : Dim 1)) ∈ ball (0 : Chart d) L := by
        rw [mem_ball_zero_iff] at hz ⊢
        exact lt_of_le_of_lt (by
          rw [Prod.norm_def, Prod.norm_def, norm_zero]
          exact max_le_max le_rfl (norm_nonneg _)) hz
      rw [hrep z hz, hrep _ hz0]
      have hv0 : v (z.1, 0) = v z := rfl
      rw [hv0]
      set r := MixedSobolev.receiverValue (v z)
      have e : G z * r z.2 - G (z.1, 0) * r 0 =
          G z * (r z.2 - r 0) + (G z - G (z.1, 0)) * r 0 := by ring
      rw [e]
      have hs0 : 0 ≤ ‖z.2‖ ^ (1 / 2 : ℝ) := by positivity
      have hs1 : ‖z.2‖ ≤ ‖z.2‖ ^ (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le (norm_nonneg z.2) with h | h
        · rw [← h, Real.zero_rpow (by norm_num)]
        · calc ‖z.2‖ = ‖z.2‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ‖z.2‖ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h hz1 (by norm_num)
      have hCz' : ‖G z - G (z.1, 0)‖ ≤ |Cg| * ‖z.2‖ ^ (1 / 2 : ℝ) := by
        refine hCz.trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg hs0]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hs0
      have hvn := norm_nonneg (v z)
      calc ‖G z * (r z.2 - r 0) + (G z - G (z.1, 0)) * r 0‖
          ≤ ‖G z‖ * ‖r z.2 - r 0‖ + ‖G z - G (z.1, 0)‖ * ‖r 0‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ (‖G 0‖ + 1) * (C₂ * ‖v z‖ * ‖z.2‖ ^ (1 / 2 : ℝ)) +
            (|Cg| * ‖z.2‖ ^ (1 / 2 : ℝ)) * (C₂ * ‖v z‖) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hGz (hRV _ _).2 (norm_nonneg _) (by positivity)
            · exact mul_le_mul hCz' (hRV _ _).1 (norm_nonneg _) (by positivity)
        _ = ((‖G 0‖ + 1) * C₂ + |Cg| * C₂) * ‖‖v z‖ * ‖z.2‖ ^ (1 / 2 : ℝ)‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hvn hs0)]
            ring
    refine hO.trans_isLittleO ?_
    have h1 : (fun z : Chart d => ‖v z‖) =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) := hv.norm_left
    have h2 := h1.mul_isBigO (isBigO_refl (fun z : Chart d => ‖z.2‖ ^ (1 / 2 : ℝ)) (𝓝 0))
    exact h2

open AxisBootstrap in
/-- **The even part of a representing row.** -/
theorem exists_even_row {d : ℕ} {L : ℝ} {a G : Chart d → ℂ}
    (ha : TagRadialOn a (ball 0 L)) (hGr : ∀ (x : Dim (2*d+1)) (y : Dim 1), G (-x, y) = G (x, y))
    (hGne : ∀ z, G z ≠ 0) (w : MixedSobolev.Row d)
    (heq : ∀ z ∈ ball (0 : Chart d) L, a z = G z * MixedSobolev.representative w z) :
    ∃ w' : MixedSobolev.Row d, ‖w'‖ ≤ ‖w‖ ∧ Function.Even (MixedSobolev.tagProfile w') ∧
      ∀ z ∈ ball (0 : Chart d) L, a z = G z * MixedSobolev.representative w' z := by
  refine ⟨MixedSobolev.evenPart w, MixedSobolev.norm_evenPart_le w, ?_, ?_⟩
  · apply MixedSobolev.tagProfile_even
    intro X y
    rw [MixedSobolev.representative_evenPart, MixedSobolev.representative_evenPart]
    simp only [MixedSobolev.tagFlip_apply, neg_neg]
    ring
  · intro z hz
    have hflip : (-z.1, z.2) ∈ ball (0 : Chart d) L := by
      rw [mem_ball_zero_iff] at hz ⊢
      rwa [Prod.norm_def, norm_neg, ← Prod.norm_def]
    have hrad : a (-z.1, z.2) = a z := ha (-z.1) z.1 z.2 hflip (norm_neg _)
    have h1 := heq z hz
    have h2 := heq _ hflip
    rw [hrad, hGr] at h2
    have hr : MixedSobolev.representative w (-z.1, z.2) = MixedSobolev.representative w z :=
      mul_left_cancel₀ (hGne z) (h2.symm.trans h1)
    rw [MixedSobolev.representative_evenPart, MixedSobolev.tagFlip_apply, hr, h1]
    ring

end ThermalCrystals.Ground
