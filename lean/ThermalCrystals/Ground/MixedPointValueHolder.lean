import ThermalCrystals.Ground.MixedPointValueHolderStatement

noncomputable section
open MeasureTheory

universe u

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

private theorem mixedPointValueHolder_lp_norm_sq {m : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (f : Lp K 2 (volume : Measure (Euc m))) :
    ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂(volume : Measure (Euc m)) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem mixedPointValueHolder_norm_add_sq {K : Type*} [NormedAddCommGroup K]
    (x y : K) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y, norm_nonneg (x + y)]

private theorem hardyJetIntegral_mixedTrace_sub_le {n m a b : ℕ} {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} {C : ℝ}
    (hJ : IsMixedSobolevJet a b J)
    (hholder : ∀ Q : List (Fin n) → Euc n → Lp K 2 (volume : Measure (Euc m)),
      IsHilbertSobolevJet a Q → ∀ X X' : Euc n,
        ‖hilbertRep (Q []) X - hilbertRep (Q []) X'‖ ^ 2 ≤
          C * ‖X - X'‖ * hardyJetIntegral Q a [])
    (X X' : Euc n) :
    ∀ (l : ℕ) (w : List (Fin m)), l + w.length ≤ b →
      hardyJetIntegral (fun v y => (mixedTrace J v X) y - (mixedTrace J v X') y) l w ≤
        C * ‖X - X'‖ * mixedJetIntegral J a l [] w
  | 0, w, hw => by
      have hj := mixed_curry J hJ w (by omega)
      have h := hholder (fun z => mixedSlice (J z w)) hj.1 X X'
      have hnorm : hardyJetIntegral
          (fun v y => (mixedTrace J v X) y - (mixedTrace J v X') y) 0 w =
          ‖mixedTrace J w X - mixedTrace J w X'‖ ^ 2 := by
        rw [hardyJetIntegral, mixedPointValueHolder_lp_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (mixedTrace J w X) (mixedTrace J w X')] with y hy
        simp only [hy, Pi.sub_apply]
      rw [hnorm]
      exact h.trans_eq (by rw [hj.2 a le_rfl])
  | l + 1, w, hw => by
      rw [hardyJetIntegral, mixedJetIntegral_succ_right, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ =>
        hardyJetIntegral_mixedTrace_sub_le hJ hholder X X' l (k :: w)
          (by simp only [List.length_cons]; omega)

private theorem hilbertRep_mixedTrace_sub {n m a b : ℕ} {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K}
    (hna : n < 2 * a) (hmb : m < 2 * b) (hJ : IsMixedSobolevJet a b J) (X X' : Euc n) :
    hilbertRep (fun y => (mixedTrace J [] X) y - (mixedTrace J [] X') y) =
      fun y => mixedPointValue J X y - mixedPointValue J X' y := by
  have hX := mixedPointValue_continuous_ae hna hmb hJ X
  have hX' := mixedPointValue_continuous_ae hna hmb hJ X'
  refine hilbertRep_eq_of_continuous _ _ (hX.1.sub hX'.1) ?_
  filter_upwards [hX.2, hX'.2] with y hy hy'
  rw [hy, hy']

/-- Joint Hölder-1/2 modulus for the point value of a mixed Sobolev jet. -/
theorem mixed_pointValue_holder : mixed_pointValue_holder_statement.{u} := by
  intro n m a b ha hb
  have hna : n < 2 * a := by omega
  have hmb : m < 2 * b := by omega
  obtain ⟨Cx, hCx, hHX⟩ := jet_holder.{u} n a ha
  obtain ⟨Cy, hCy, hHY⟩ := jet_holder.{u} m b hb
  obtain ⟨Ct, hCt, hT⟩ := mixed_trace.{u} n m a b hna
  obtain ⟨Ce, hCe, hE⟩ := jet_embedding.{u} m b hmb
  refine ⟨4 * (Ce * Cx + Cy * Ct), by positivity, ?_⟩
  intro K _ _ _ _ _ J hJ X X' y y'
  let D : List (Fin m) → Euc m → K :=
    fun v y => (mixedTrace J v X) y - (mixedTrace J v X') y
  have hDj : IsHilbertSobolevJet b D :=
    (mixedTrace_isHilbertSobolevJet hna hJ X).sub
      (mixedTrace_isHilbertSobolevJet hna hJ X')
  have hrep := hilbertRep_mixedTrace_sub hna hmb hJ X X'
  have hrep_y : hilbertRep (D []) y = mixedPointValue J X y - mixedPointValue J X' y :=
    congrFun hrep y
  have hp := (hE K D hDj).2.2 1 one_pos y
  simp only [one_pow, one_mul, div_one, hrep_y] at hp
  have hs0 := hardyJetIntegral_mixedTrace_sub_le hJ
    (fun Q hQ => hHX (Lp K 2 (volume : Measure (Euc m))) Q hQ) X X' 0 [] (by simp)
  have hsb := hardyJetIntegral_mixedTrace_sub_le hJ
    (fun Q hQ => hHX (Lp K 2 (volume : Measure (Euc m))) Q hQ) X X' b [] (by simp)
  have hm0 := mixedJetIntegral_le_mixedJetNormSq J (i := a) (l := 0) le_rfl (Nat.zero_le b)
  have hmb' := mixedJetIntegral_le_mixedJetNormSq J (i := a) (l := b) le_rfl le_rfl
  have hs0' : hardyJetIntegral D 0 [] ≤ Cx * ‖X - X'‖ * mixedJetNormSq J a b :=
    hs0.trans (mul_le_mul_of_nonneg_left hm0 (by positivity))
  have hsb' : hardyJetIntegral D b [] ≤ Cx * ‖X - X'‖ * mixedJetNormSq J a b :=
    hsb.trans (mul_le_mul_of_nonneg_left hmb' (by positivity))
  have hx : ‖mixedPointValue J X y - mixedPointValue J X' y‖ ^ 2 ≤
      (2 * Ce * Cx) * ‖X - X'‖ * mixedJetNormSq J a b := by
    calc
      ‖mixedPointValue J X y - mixedPointValue J X' y‖ ^ 2
          ≤ Ce * (hardyJetIntegral D 0 [] + hardyJetIntegral D b []) := hp
      _ ≤ Ce * (Cx * ‖X - X'‖ * mixedJetNormSq J a b +
          Cx * ‖X - X'‖ * mixedJetNormSq J a b) :=
        mul_le_mul_of_nonneg_left (add_le_add hs0' hsb') hCe
      _ = (2 * Ce * Cx) * ‖X - X'‖ * mixedJetNormSq J a b := by ring
  have hy0 := hHY K (fun v => ⇑(mixedTrace J v X'))
    (mixedTrace_isHilbertSobolevJet hna hJ X') y y'
  have hnorm := ((hT K J hJ).2 X').2
  have htop := hardyJetIntegral_le_hilbertJetNormSq
    (fun v => ⇑(mixedTrace J v X')) (le_refl b)
  have hy : ‖mixedPointValue J X' y - mixedPointValue J X' y'‖ ^ 2 ≤
      (Cy * Ct) * ‖y - y'‖ * mixedJetNormSq J a b := by
    calc
      ‖mixedPointValue J X' y - mixedPointValue J X' y'‖ ^ 2
          ≤ Cy * ‖y - y'‖ * hardyJetIntegral (fun v => ⇑(mixedTrace J v X')) b [] := hy0
      _ ≤ Cy * ‖y - y'‖ * (Ct * mixedJetNormSq J a b) :=
        mul_le_mul_of_nonneg_left (htop.trans hnorm) (by positivity)
      _ = (Cy * Ct) * ‖y - y'‖ * mixedJetNormSq J a b := by ring
  have hsplit : mixedPointValue J X y - mixedPointValue J X' y' =
      (mixedPointValue J X y - mixedPointValue J X' y) +
        (mixedPointValue J X' y - mixedPointValue J X' y') := by abel
  rw [hsplit]
  calc
    ‖(mixedPointValue J X y - mixedPointValue J X' y) +
        (mixedPointValue J X' y - mixedPointValue J X' y')‖ ^ 2
        ≤ 2 * ‖mixedPointValue J X y - mixedPointValue J X' y‖ ^ 2 +
          2 * ‖mixedPointValue J X' y - mixedPointValue J X' y'‖ ^ 2 :=
      mixedPointValueHolder_norm_add_sq _ _
    _ ≤ 2 * ((2 * Ce * Cx) * ‖X - X'‖ * mixedJetNormSq J a b) +
          2 * ((Cy * Ct) * ‖y - y'‖ * mixedJetNormSq J a b) :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
        (mul_le_mul_of_nonneg_left hy (by norm_num))
    _ ≤ 4 * (Ce * Cx + Cy * Ct) * (‖X - X'‖ + ‖y - y'‖) * mixedJetNormSq J a b := by
      have hM := mixedJetNormSq_nonneg J a b
      have hdx := norm_nonneg (X - X')
      have hdy := norm_nonneg (y - y')
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCe hCx) hdy) hM,
        mul_nonneg (mul_nonneg (mul_nonneg hCy hCt) hdx) hM,
        mul_nonneg (mul_nonneg (mul_nonneg hCy hCt) hdy) hM]

end ThermalCrystals.Ground
