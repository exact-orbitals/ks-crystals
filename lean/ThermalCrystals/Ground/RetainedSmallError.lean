module

public import ThermalCrystals.Ground.FirstTagSourceLimit

/-! # Errors of order four with a small odd part

`SmallError T R` collects the two bounds of the error `R` in the limit equations: near the
origin `R` is `O(|z| ^ 4)` and its odd part in the second tag is `o(|z| ^ 4)`. Finite sums have
these bounds again, and so has a product of `‖X‖ ^ p`, a continuous function and a function of
order `s` in `X`, if `p + s ≥ 4`.
-/

@[expose] public noncomputable section
open Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground
open Interacting Transport AxisBootstrap

/-- An error of order four whose odd part in the second tag is of smaller order. -/
def SmallError {d : ℕ} (T : ℝ) (R : Chart d → ℂ) : Prop :=
  ContinuousOn R (ball 0 T) ∧
    (∃ B : ℝ, ∀ z ∈ ball (0 : Chart d) T, ‖R z‖ ≤ B * radius z ^ (4 : ℝ)) ∧
    ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ z ∈ ball (0 : Chart d) r,
      ‖R z - R (z.1, -z.2)‖ ≤ δ * radius z ^ (4 : ℝ)

namespace SmallError

variable {d : ℕ} {T : ℝ} {R S : Chart d → ℂ}

theorem neg_mem {r : ℝ} {z : Chart d} (hz : z ∈ ball (0 : Chart d) r) :
    ((z.1, -z.2) : Chart d) ∈ ball (0 : Chart d) r := by
  rw [mem_ball_zero_iff] at hz ⊢
  refine (max_lt ?_ ?_ : max ‖z.1‖ ‖-z.2‖ < r)
  · exact (norm_fst_le z).trans_lt hz
  · rw [norm_neg]
    exact (norm_snd_le z).trans_lt hz

theorem congr (hT : 0 < T) (h : SmallError T R) (eq : ∀ z ∈ ball (0 : Chart d) T, S z = R z) :
    SmallError T S := by
  obtain ⟨cont, ⟨B, bound⟩, odd⟩ := h
  refine ⟨cont.congr eq, ⟨B, fun z hz => (congrArg norm (eq z hz)).trans_le (bound z hz)⟩,
    fun δ hδ => ?_⟩
  obtain ⟨r, hr, small⟩ := odd δ hδ
  refine ⟨min r T, lt_min hr hT, fun z hz => ?_⟩
  have near := ball_subset_ball (min_le_right r T) hz
  rw [eq z near, eq _ (neg_mem near)]
  exact small z (ball_subset_ball (min_le_left r T) hz)

theorem zero : SmallError T (fun _ : Chart d => (0 : ℂ)) := by
  refine ⟨continuousOn_const, ⟨0, fun z _ => by simp⟩, fun δ hδ => ⟨1, one_pos, fun z _ => ?_⟩⟩
  rw [sub_zero, norm_zero]
  exact mul_nonneg hδ.le (Real.rpow_nonneg (radius_nonneg z) _)

theorem add (hR : SmallError T R) (hS : SmallError T S) : SmallError T (fun z => R z + S z) := by
  obtain ⟨cR, ⟨B, bR⟩, oR⟩ := hR
  obtain ⟨cS, ⟨C, bS⟩, oS⟩ := hS
  refine ⟨cR.add cS, ⟨B + C, fun z hz => ?_⟩, fun δ hδ => ?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (bR z hz) (bS z hz))
  · obtain ⟨r, hr, small⟩ := oR (δ / 2) (half_pos hδ)
    obtain ⟨s, hs, small'⟩ := oS (δ / 2) (half_pos hδ)
    refine ⟨min r s, lt_min hr hs, fun z hz => ?_⟩
    have h₁ := small z (ball_subset_ball (min_le_left r s) hz)
    have h₂ := small' z (ball_subset_ball (min_le_right r s) hz)
    calc _ = ‖(R z - R (z.1, -z.2)) + (S z - S (z.1, -z.2))‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
      _ = _ := by ring

theorem sum {ι : Type*} (s : Finset ι) {R : ι → Chart d → ℂ} (h : ∀ i ∈ s, SmallError T (R i)) :
    SmallError T (fun z => ∑ i ∈ s, R i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The product of a power of `‖X‖`, a continuous function and a function of order `s` in `X`. -/
theorem of_product {φ D : Chart d → ℂ} {s p : ℕ} {B : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hp : 4 ≤ p + s) (cφ : ContinuousOn φ (closedBall 0 T)) (cD : Continuous D) (hB : 0 ≤ B)
    (bD : ∀ z, ‖D z‖ ≤ B * ‖z.1‖ ^ s)
    (oD : ∀ z, ‖D z - D (z.1, -z.2)‖ ≤ B * ‖z.1‖ ^ s * ‖z.2 - -z.2‖ ^ (1 / 2 : ℝ)) :
    SmallError T (fun z : Chart d => ((‖z.1‖ ^ p : ℝ) : ℂ) * (φ z * D z)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Chart d) T).exists_bound_of_continuousOn cφ
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self hT.le))
  have pow {z : Chart d} (hz : z ∈ ball (0 : Chart d) T) :
      ‖z.1‖ ^ p * ‖z.1‖ ^ s ≤ radius z ^ (4 : ℝ) := by
    have small : ‖z.1‖ ≤ 1 :=
      (norm_fst_le z).trans ((mem_ball_zero_iff.mp hz).le.trans hT1)
    rw [← pow_add, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_of_le_one (norm_nonneg _) small hp).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le z).trans (norm_le_radius z)) 4)
  have scale (z : Chart d) (w : ℂ) : ‖((‖z.1‖ ^ p : ℝ) : ℂ) * w‖ = ‖z.1‖ ^ p * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨?_, ⟨C * B, fun z hz => ?_⟩, fun δ hδ => ?_⟩
  · have cr : Continuous fun z : Chart d => ((‖z.1‖ ^ p : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_fst.norm.pow p)
    exact cr.continuousOn.mul ((cφ.mono ball_subset_closedBall).mul cD.continuousOn)
  · rw [scale, norm_mul]
    calc ‖z.1‖ ^ p * (‖φ z‖ * ‖D z‖) ≤ ‖z.1‖ ^ p * (C * (B * ‖z.1‖ ^ s)) := by
          gcongr
          · exact hC z (ball_subset_closedBall hz)
          · exact bD z
      _ = C * B * (‖z.1‖ ^ p * ‖z.1‖ ^ s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow hz) (mul_nonneg C0 hB)
  · let ψ := fun z : Chart d => ‖φ z - φ (z.1, -z.2)‖ * B + C * (B * ‖z.2 - -z.2‖ ^ (1 / 2 : ℝ))
    have near : ball (0 : Chart d) T ∈ 𝓝 0 := ball_mem_nhds _ hT
    have reflect : Continuous fun z : Chart d => ((z.1, -z.2) : Chart d) :=
      continuous_fst.prodMk continuous_snd.neg
    have at0 : ContinuousAt φ 0 := cφ.continuousAt (closedBall_mem_nhds _ hT)
    have at0' : ContinuousAt (fun z : Chart d => φ (z.1, -z.2)) 0 := by
      refine ContinuousAt.comp (g := φ) (f := fun z : Chart d => ((z.1, -z.2) : Chart d)) ?_
        reflect.continuousAt
      have fixed : (((0 : Chart d).1, -(0 : Chart d).2) : Chart d) = 0 :=
        Prod.ext rfl (neg_zero (G := Dim 1))
      exact fixed.symm ▸ at0
    have lim : Tendsto ψ (𝓝 0) (𝓝 0) := by
      have h₁ := (at0.sub at0').norm.mul_const B
      have h₂ : Continuous fun z : Chart d => C * (B * ‖z.2 - -z.2‖ ^ (1 / 2 : ℝ)) :=
        continuous_const.mul (continuous_const.mul
          ((continuous_snd.sub continuous_snd.neg).norm.rpow_const fun _ => Or.inr (by norm_num)))
      have h := h₁.tendsto.add (h₂.tendsto 0)
      have zero : ψ 0 = 0 := by
        simp only [ψ, Prod.snd_zero, Prod.fst_zero, neg_zero, sub_zero, norm_zero]
        rw [Real.zero_rpow (by norm_num), show ((0, 0) : Chart d) = 0 from rfl, sub_self, norm_zero]
        ring
      exact zero ▸ h
    obtain ⟨r, hr, small⟩ := Metric.mem_nhds_iff.mp
      (inter_mem near (lim.eventually (eventually_le_nhds hδ)))
    refine ⟨r, hr, fun z hz => ?_⟩
    obtain ⟨inside, le⟩ := small hz
    have inside' := neg_mem inside
    have split : ((‖z.1‖ ^ p : ℝ) : ℂ) * (φ z * D z) -
        ((‖z.1‖ ^ p : ℝ) : ℂ) * (φ (z.1, -z.2) * D (z.1, -z.2)) =
        ((‖z.1‖ ^ p : ℝ) : ℂ) * ((φ z - φ (z.1, -z.2)) * D z +
          φ (z.1, -z.2) * (D z - D (z.1, -z.2))) := by ring
    change ‖((‖z.1‖ ^ p : ℝ) : ℂ) * (φ z * D z) -
      ((‖z.1‖ ^ p : ℝ) : ℂ) * (φ (z.1, -z.2) * D (z.1, -z.2))‖ ≤ _
    rw [split, scale]
    calc ‖z.1‖ ^ p * ‖(φ z - φ (z.1, -z.2)) * D z + φ (z.1, -z.2) * (D z - D (z.1, -z.2))‖
        ≤ ‖z.1‖ ^ p * (‖φ z - φ (z.1, -z.2)‖ * (B * ‖z.1‖ ^ s) +
            C * (B * ‖z.1‖ ^ s * ‖z.2 - -z.2‖ ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
          rw [norm_mul, norm_mul]
          gcongr
          · exact bD z
          · exact hC _ (ball_subset_closedBall inside')
          · exact oD z
      _ = ψ z * (‖z.1‖ ^ p * ‖z.1‖ ^ s) := by ring
      _ ≤ _ := mul_le_mul le (pow inside) (by positivity) hδ.le

end SmallError
end ThermalCrystals.Ground
