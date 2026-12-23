module

public import ThermalCrystals.Ground.SobolevTraceTaylor

/-!
# Uniform bounds for the derivative of functions with three weak derivatives in `ℝ³`

Let `J` be the family of the weak derivatives, up to order three, of a function on `ℝ³` with
values in a Hilbert space. The continuous representative of the function is differentiable, with
derivative `jetDeriv J x`. The derivative and its ½-Hölder constant are bounded by one
constant times the square root of `hilbertJetNormSq J 3`, the sum of the squared norms of the weak
derivatives.
-/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

/-- A function on `ℝ³` with three square-integrable weak derivatives has a representative that is
differentiable at every point. The derivative in the direction `v` is
`Σⱼ vⱼ • hilbertRep (J [j]) x`. -/
theorem hasFDerivAt_hilbertRep :
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
      IsHilbertSobolevJet 3 J → ∀ x : Phys,
        HasFDerivAt (hilbertRep (J []))
          (∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight (hilbertRep (J [j]) x)) x := by
  intro H _ _ _ _ _ J hJ x
  obtain ⟨w, hmono, hnn, hlim, hb⟩ := jet_taylor_littleO_at 3 3 (by norm_num) H J hJ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδw⟩ : ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ → w r ≤ c := by
    have := (hlim.eventually (gt_mem_nhds hc))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨δ, hδ, h⟩ := this
    exact ⟨δ, hδ, fun r hr hrδ => (h (by simpa [abs_of_pos hr] using hrδ) hr).le⟩
  have hball : ball (0 : Phys) (min δ 1) ∈ 𝓝 (0 : Phys) := ball_mem_nhds _ (lt_min hδ one_pos)
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  obtain ⟨hhδ, hh1⟩ := hh
  have key := hb x (x + h)
  have hxh : x + h - x = h := by abel
  rw [hxh] at key
  have hL : (∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
      (hilbertRep (J [j]) x)) h = ∑ j : Fin 3, h j • hilbertRep (J [j]) x := by
    simp
  rw [hL]
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hne
  have hpow : ‖h‖ ^ (3 / 2 : ℝ) ≤ ‖h‖ := by
    calc ‖h‖ ^ (3 / 2 : ℝ) = ‖h‖ * ‖h‖ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
      _ ≤ ‖h‖ * 1 := by
          gcongr
          exact Real.rpow_le_one hpos.le hh1.le (by norm_num)
      _ = ‖h‖ := mul_one _
  calc ‖hilbertRep (J []) (x + h) - hilbertRep (J []) x - ∑ j : Fin 3, h j • hilbertRep (J [j]) x‖
      ≤ w ‖h‖ * ‖h‖ ^ (3 / 2 : ℝ) := key
    _ ≤ c * ‖h‖ := by
        calc w ‖h‖ * ‖h‖ ^ (3 / 2 : ℝ) ≤ w ‖h‖ * ‖h‖ :=
              mul_le_mul_of_nonneg_left hpow (hnn _)
          _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (hδw _ hpos hhδ) hpos.le
    _ = c * ‖h‖ := rfl

/-- The derivative of the continuous representative, assembled from the representatives of the
first weak derivatives. -/
def jetDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : List (Fin 3) → Phys → H) (x : Phys) : Phys →L[ℝ] H :=
  ∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight (hilbertRep (J [j]) x)

private theorem tag_hardy_append {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (w : List (Fin n)) :
    ∀ (i : ℕ) (v : List (Fin n)),
      hardyJetIntegral (fun z => J (z ++ w)) i v = hardyJetIntegral J i (v ++ w)
  | 0, _ => rfl
  | i + 1, v => by
    simp only [hardyJetIntegral]
    exact Finset.sum_congr rfl fun j _ => tag_hardy_append J w i (j :: v)

private theorem coulombCusp_proj_norm_le (j : Fin 3) :
    ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x j

private theorem coulombCusp_smulRight_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (j : Fin 3) (v : H) :
    ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight v‖ ≤ ‖v‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_mul_of_nonneg_right (coulombCusp_proj_norm_le j) (norm_nonneg v)).trans
    (le_of_eq (one_mul _))

/-- Uniform bounds for the derivative of a function on `ℝ³` with three square-integrable weak
derivatives, and for the ½-Hölder constant of the derivative. -/
theorem jetDeriv_bounds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
      IsHilbertSobolevJet 3 J →
        (∀ x, HasFDerivAt (hilbertRep (J [])) (jetDeriv J x) x) ∧
        (∀ x, ‖jetDeriv J x‖ ≤ C * √(hilbertJetNormSq J 3)) ∧
        (∀ x y, ‖jetDeriv J x - jetDeriv J y‖ ≤
          C * √(hilbertJetNormSq J 3) * √‖x - y‖) := by
  obtain ⟨C2, hC2, h2⟩ := jet_embedding.{0} 3 2 (by norm_num)
  obtain ⟨Cg, hCg, hg⟩ := jet_grad_holder.{0} 3 3 (by norm_num)
  refine ⟨3 * √(2 * C2) + 3 * √Cg, by positivity, fun H _ _ _ _ _ J hJ => ?_⟩
  set N := hilbertJetNormSq J 3
  have hN : 0 ≤ N := hilbertJetNormSq_nonneg J 3
  have hle : ∀ k, k ≤ 3 → hardyJetIntegral J k [] ≤ N := fun k hk =>
    hardyJetIntegral_le_hilbertJetNormSq J hk
  have hsN : 0 ≤ √N := Real.sqrt_nonneg N
  -- the first-order jets
  have hJj : ∀ j : Fin 3, IsHilbertSobolevJet 2 (fun z => J (z ++ [j])) := fun j =>
    hJ.from_component [j] (by simp)
  have hrepj : ∀ (j : Fin 3) (x : Phys),
      ‖hilbertRep (J [j]) x‖ ≤ √(2 * C2) * √N := by
    intro j x
    have hb := ((h2 H _ (hJj j)).2.2 1 one_pos x)
    simp only [one_pow, one_mul, div_one, List.nil_append] at hb
    have e0 : hardyJetIntegral (fun z => J (z ++ [j])) 0 [] ≤ N := by
      rw [tag_hardy_append]
      calc hardyJetIntegral J 0 ([] ++ [j]) ≤ hardyJetIntegral J 1 [] := by
            simp only [List.nil_append, hardyJetIntegral]
            exact Finset.single_le_sum (f := fun i => ∫ x, ‖J [i] x‖ ^ 2)
              (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ N := hle 1 (by norm_num)
    have e2 : hardyJetIntegral (fun z => J (z ++ [j])) 2 [] ≤ N := by
      rw [tag_hardy_append]
      calc hardyJetIntegral J 2 ([] ++ [j]) ≤ hardyJetIntegral J 3 [] := by
            conv_rhs => rw [hardyJetIntegral]
            exact Finset.single_le_sum (f := fun i => hardyJetIntegral J 2 [i])
              (fun i _ => hardyJetIntegral_nonneg J 2 [i]) (Finset.mem_univ j)
        _ ≤ N := hle 3 le_rfl
    have hsq : ‖hilbertRep (J [j]) x‖ ^ 2 ≤ 2 * C2 * N := by
      calc _ ≤ C2 * (hardyJetIntegral (fun z => J (z ++ [j])) 0 [] +
            hardyJetIntegral (fun z => J (z ++ [j])) 2 []) := hb
        _ ≤ C2 * (N + N) := by gcongr
        _ = 2 * C2 * N := by ring
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hsq
  refine ⟨fun x => hasFDerivAt_hilbertRep H J hJ x, ?_, ?_⟩
  · intro x
    calc ‖jetDeriv J x‖
        ≤ ∑ j : Fin 3, ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
            (hilbertRep (J [j]) x)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, √(2 * C2) * √N := Finset.sum_le_sum fun j _ =>
          (coulombCusp_smulRight_norm_le j _).trans (hrepj j x)
      _ = 3 * √(2 * C2) * √N := by simp; ring
      _ ≤ (3 * √(2 * C2) + 3 * √Cg) * √N := by
          gcongr
          have : 0 ≤ 3 * √Cg := by positivity
          linarith
  · intro x y
    have hS := hg H J hJ x y
    have h3N : hardyJetIntegral J 3 [] ≤ N := hle 3 le_rfl
    have hterm : ∀ j : Fin 3, ‖hilbertRep (J [j]) x - hilbertRep (J [j]) y‖ ≤
        √Cg * √N * √‖x - y‖ := by
      intro j
      have hsq : ‖hilbertRep (J [j]) x - hilbertRep (J [j]) y‖ ^ 2 ≤ Cg * N * ‖x - y‖ := by
        calc _ ≤ ∑ i : Fin 3, ‖hilbertRep (J [i]) x - hilbertRep (J [i]) y‖ ^ 2 :=
              Finset.single_le_sum (f := fun i => ‖hilbertRep (J [i]) x - hilbertRep (J [i]) y‖ ^ 2)
                (fun i _ => sq_nonneg _) (Finset.mem_univ j)
          _ ≤ Cg * ‖x - y‖ * hardyJetIntegral J 3 [] := hS
          _ ≤ Cg * ‖x - y‖ * N := by gcongr
          _ = Cg * N * ‖x - y‖ := by ring
      rw [← Real.sqrt_mul hCg, ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    have hdiff : jetDeriv J x - jetDeriv J y =
        ∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
          (hilbertRep (J [j]) x - hilbertRep (J [j]) y) := by
      simp only [jetDeriv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext v
      simp [smul_sub]
    rw [hdiff]
    calc _ ≤ ∑ j : Fin 3, ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
            (hilbertRep (J [j]) x - hilbertRep (J [j]) y)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, √Cg * √N * √‖x - y‖ := Finset.sum_le_sum fun j _ =>
          (coulombCusp_smulRight_norm_le j _).trans (hterm j)
      _ = 3 * √Cg * √N * √‖x - y‖ := by simp; ring
      _ ≤ (3 * √(2 * C2) + 3 * √Cg) * √N * √‖x - y‖ := by
          gcongr
          have : 0 ≤ 3 * √(2 * C2) := by positivity
          linarith

end ThermalCrystals.Ground
