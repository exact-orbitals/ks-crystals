import ThermalCrystals.Ground.TwoHoleLeafStatements
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # All top X words on one receiver jet on the original open ball -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open DyadicAssembly

/-- Weak uniqueness uses only the interior tests of the two jets. In
particular, no zero extension at the outer sphere is required. -/
theorem g2_top_local_unique {n p q : ℕ} {r : ℝ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {J K : List (Fin n) → Space n → H}
    (hJ : IsHilbertSobolevJetOn (ball 0 r) p J)
    (hK : IsHilbertSobolevJetOn (ball 0 r) q K)
    (h0 : J [] =ᵐ[volume.restrict (ball 0 r)] K [])
    (w : List (Fin n)) (hp : w.length ≤ p) (hq : w.length ≤ q) :
    J w =ᵐ[volume.restrict (ball 0 r)] K w := by
  induction w with
  | nil => exact h0
  | cons i w ih =>
    have hwp : w.length < p := by simpa using hp
    have hwq : w.length < q := by simpa using hq
    have he := (ae_restrict_iff' measurableSet_ball).mp (ih hwp.le hwq.le)
    have mj := hJ.memLp (i :: w) hp
    have mk := hK.memLp (i :: w) hq
    have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict
      ((mj.sub mk).locallyIntegrable (by norm_num))
    suffices h : ∀ᵐ x ∂(volume : Measure (Space n)), x ∈ ball 0 r →
        (J (i :: w) - K (i :: w)) x = 0 by
      apply (ae_restrict_iff' measurableSet_ball).mpr
      filter_upwards [h] with x hx hxU
      exact sub_eq_zero.mp (hx hxU)
    apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro φ hd hc hs
    have hj := hJ.weak w hwp φ hd hc hs (EuclideanSpace.single i 1)
    have hk := hK.weak w hwq φ hd hc hs (EuclideanSpace.single i 1)
    simp [ite_smul] at hj hk
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (DyadicAssembly.integrable_test_smul measurableSet_ball mj hd.continuous hc hs)
      (DyadicAssembly.integrable_test_smul measurableSet_ball mk hd.continuous hc hs), sub_eq_zero]
    apply neg_injective
    rw [← hj, ← hk]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    by_cases h : x ∈ ball (0 : Space n) r
    · rw [hx h]
    · rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun h' => h (hs h')),
        ContinuousLinearMap.zero_apply, zero_smul, zero_smul]

private theorem g2_top_order_sum {n p : ℕ} {r C : ℝ} {H : Type*} [NormedAddCommGroup H]
    (J : List (Fin n) → Space n → H)
    (cost : ∀ w : List (Fin n), w.length = p →
      (∫ x in ball (0 : Space n) r, ‖J w x‖^2) ≤ C)
    (m : ℕ) (w : List (Fin n)) (hw : m + w.length = p) :
    localJetIntegral (ball 0 r) J m w ≤ (n : ℝ)^m * C := by
  induction m generalizing w with
  | zero =>
    rw [pow_zero, one_mul]
    exact cost w (by simpa using hw)
  | succ m ih =>
    rw [localJetIntegral]
    calc
      _ ≤ ∑ _i : Fin n, (n : ℝ)^m * C := Finset.sum_le_sum fun i _ =>
        ih (i :: w) (by simp only [List.length_cons]; omega)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          pow_succ]; ring

/-- A different ShellRates witness is allowed for each ordered top word.
Equality of the physical base almost everywhere in each receiver fiber
identifies all those derivatives with the derivatives of a single jet. -/
theorem g2_top_common_jet {k : ℕ} {r C : ℝ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {ν : Measure Phys}
    (f : PartialWaveSpace k → Phys → K)
    (rows : ∀ w : List (Fin (2*k+3)), w.length = k+2 →
      ∃ J : List (Fin (2*k+3)) → PartialWaveSpace k → Lp K 2 ν,
        IsHilbertSobolevJetOn (ball 0 r) (k+2) J ∧
        (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 r),
          ∀ᵐ y ∂ν, J [] X y = f X y) ∧
        (∫ X in ball (0 : PartialWaveSpace k) r, ‖J w X‖^2) ≤ C) :
    ∃ G : List (Fin (2*k+3)) → PartialWaveSpace k → Lp K 2 ν,
      IsHilbertSobolevJetOn (ball 0 r) (k+2) G ∧
      (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 r),
        ∀ᵐ y ∂ν, G [] X y = f X y) ∧
      localJetIntegral (ball 0 r) G (k+2) [] ≤ ((2*k+3 : ℕ) : ℝ)^(k+2) * C := by
  obtain ⟨G,hG,hg,_⟩ := rows (List.replicate (k+2) ⟨0, by omega⟩) (by simp)
  refine ⟨G,hG,hg,g2_top_order_sum (p := k+2) G ?_ (k+2) [] (by simp)⟩
  intro w hw
  obtain ⟨J,hJ,hj,hcost⟩ := rows w hw
  have base : G [] =ᵐ[volume.restrict (ball 0 r)] J [] := by
    filter_upwards [hg,hj] with X hx hx'
    apply Lp.ext
    filter_upwards [hx,hx'] with y hy hy'
    exact hy.trans hy'.symm
  refine le_of_eq_of_le (integral_congr_ae ?_) hcost
  filter_upwards [g2_top_local_unique hG hJ base w hw.le hw.le] with X hX
  rw [hX]

end ThermalCrystals.Ground
