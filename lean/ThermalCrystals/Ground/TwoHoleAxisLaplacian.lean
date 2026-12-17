import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-! # Uniform `H²_y` budget for the axial `X`-Laplacian trace -/

noncomputable section

open MeasureTheory

universe u

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

private theorem mixedJetIntegral_shiftX {n m : ℕ} {K : Type*} [NormedAddCommGroup K]
    (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (σ : List (Fin n))
    (i l : ℕ) (w : List (Fin n)) (v : List (Fin m)) :
    mixedJetIntegral (fun w v => J (w ++ σ) v) i l w v = mixedJetIntegral J i l (w ++ σ) v := by
  induction i generalizing w with
  | zero =>
    induction l generalizing v with
    | zero => simp only [mixedJetIntegral]
    | succ l ih =>
      simp only [mixedJetIntegral]
      exact Finset.sum_congr rfl fun a _ => ih (a :: v)
  | succ i ih =>
    simp only [mixedJetIntegral]
    exact Finset.sum_congr rfl fun a _ => ih (a :: w)

/-- The norm of the jet shifted by a repeated coordinate is a subsum of
the norm through two more `X` derivatives of the original jet. -/
theorem mixedJetNormSq_shiftXX_le {n m : ℕ} {K : Type*} [NormedAddCommGroup K]
    (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K) (i l : ℕ) (j : Fin n) :
    mixedJetNormSq (fun w v => J (w ++ [j, j]) v) i l ≤ mixedJetNormSq J (i + 2) l := by
  simp only [mixedJetNormSq, mixedJetIntegral_shiftX, List.nil_append]
  have h (e f : ℕ) : mixedJetIntegral J e f [j, j] [] ≤ mixedJetIntegral J (e + 2) f [] [] := by
    rw [show e + 2 = e.succ.succ by omega]
    simp only [mixedJetIntegral]
    calc mixedJetIntegral J e f [j, j] [] ≤ ∑ t : Fin n, mixedJetIntegral J e f [t, j] [] :=
          Finset.single_le_sum (fun _ _ => mixedJetIntegral_nonneg ..) (Finset.mem_univ j)
      _ ≤ ∑ k : Fin n, ∑ t : Fin n, mixedJetIntegral J e f [t, k] [] :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg ..)
            (Finset.mem_univ j)
  let F := fun e => ∑ f ∈ Finset.range (l + 1), mixedJetIntegral J e f [] []
  have hF (e : ℕ) : 0 ≤ F e := Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg ..
  calc
    _ ≤ ∑ e ∈ Finset.range (i + 1), F (e + 2) :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => h e f
    _ ≤ ∑ e ∈ Finset.range (i + 2 + 1), F e := by
      rw [Finset.sum_range_succ' F (i + 2), Finset.sum_range_succ' (fun e => F (e + 1)) (i + 1)]
      exact le_trans (le_add_of_nonneg_right (hF 1)) (le_add_of_nonneg_right (hF 0))

private theorem hardyJetIntegral_sum_bound {ι : Type*} [Fintype ι] {m p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : ι → List (Fin m) → Euc m → H) (hJ : ∀ j, IsHilbertSobolevJet p (J j)) :
    ∀ e w, e + w.length ≤ p →
      hardyJetIntegral (fun w y => ∑ j, J j w y) e w ≤
        (Fintype.card ι : ℝ) * ∑ j, hardyJetIntegral (J j) e w := by
  intro e
  induction e with
  | zero =>
    intro w hw
    have hI (j : ι) := ((hJ j).memLp w (by simpa only [zero_add] using hw)).integrable_norm_pow
      (by norm_num : (2 : ℕ) ≠ 0)
    simp only [hardyJetIntegral, ← integral_finsetSum _ (fun i _ => hI i), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_finsetSum _ fun i _ => hI i).const_mul _) (ae_of_all _ fun y => ?_)
    calc
      ‖∑ j, J j w y‖ ^ 2 ≤ (∑ j, ‖J j w y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := by
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
            (fun j => ‖J j w y‖)
  | succ e ih =>
    intro w hw
    simp only [hardyJetIntegral]
    calc
      _ ≤ ∑ i : Fin m, (Fintype.card ι : ℝ) * ∑ j, hardyJetIntegral (J j) e (i :: w) :=
        Finset.sum_le_sum fun i _ => ih (i :: w) (by simp only [List.length_cons]; omega)
      _ = _ := by simp only [← Finset.mul_sum]; rw [Finset.sum_comm]

/-- The trace of the `X` Laplacian at the axis has a cell-independent
order-two squared jet budget, in addition to `laplacian_trace_isJet`. -/
theorem laplacian_trace_normSq_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2 * d + 3)) → List (Fin 3) → Euc (2 * d + 3) × Euc 3 → K),
      IsMixedSobolevJet (d + 4) 2 J →
        hilbertJetNormSq (fun v y =>
          ∑ j, (mixedTrace (fun w u => J (w ++ [j, j]) u) v 0 : Euc 3 → K) y) 2 ≤
          C * mixedJetNormSq J (d + 4) 2 := by
  obtain ⟨C, hC, hT⟩ := mixed_trace.{u} (2 * d + 3) 3 (d + 2) 2 (by omega)
  let N := Fintype.card (Fin (2 * d + 3))
  refine ⟨(N : ℝ) * ((N : ℝ) * C), by positivity, ?_⟩
  intro K _ _ _ _ _ J hJ
  let T (j : Fin (2 * d + 3)) (v : List (Fin 3)) (y : Euc 3) : K :=
    (mixedTrace (fun w u => J (w ++ [j, j]) u) v 0 : Euc 3 → K) y
  have hj (j : Fin (2 * d + 3)) := (hT K _ (hJ.shiftX [j, j] (d + 2) (by simp))).2 0
  have hB (j : Fin (2 * d + 3)) : hilbertJetNormSq (T j) 2 ≤ C * mixedJetNormSq J (d + 4) 2 :=
    (hj j).2.trans (mul_le_mul_of_nonneg_left (mixedJetNormSq_shiftXX_le J (d + 2) 2 j) hC)
  calc
    _ ≤ (N : ℝ) * ∑ j, hilbertJetNormSq (T j) 2 := by
      simp only [hilbertJetNormSq, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_le_sum fun e he => ?_
      simpa only [Finset.mul_sum, N, T] using hardyJetIntegral_sum_bound T (fun j => (hj j).1) e [] (by
        have := Finset.mem_range.mp he
        simp only [List.length_nil, add_zero]
        omega)
    _ ≤ (N : ℝ) * ∑ _j : Fin (2 * d + 3), C * mixedJetNormSq J (d + 4) 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hB j) (Nat.cast_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring

end ThermalCrystals.Ground
