import ThermalCrystals.Ground.TheoremJCuspJetC1

/-! # Uniform `C^{1,1/2}` bounds for order-three jets in `ℝ³`

For a Hilbert–Sobolev jet `J` of order three in `ℝ³`, the representative of `J []` is
differentiable everywhere with derivative `theoremJ_jetDeriv J x` built from the first-order
representatives (`theoremJ_cusp_jetC1_holds`). This module bounds the value, the
derivative and the `½`-Hölder modulus of the derivative by one constant times the square root of
the full order-three norm `hilbertJetNormSq J 3`. The constant depends on nothing else.

The value bound is `jet_embedding` at order three. The derivative bound is `jet_embedding` at
order two on each first-order jet `fun z => J (z ++ [j])`. The modulus is `jet_grad_holder` at
`n = 3`, `p = 3`.
-/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

/-- The derivative of the representative of an order-three jet in `ℝ³`, assembled from the
first-order representatives. -/
def theoremJ_jetDeriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : List (Fin 3) → Phys → H) (x : Phys) : Phys →L[ℝ] H :=
  ∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight (hilbertRep (J [j]) x)

private theorem theoremJ_hardy_append {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (w : List (Fin n)) :
    ∀ (i : ℕ) (v : List (Fin n)),
      hardyJetIntegral (fun z => J (z ++ w)) i v = hardyJetIntegral J i (v ++ w)
  | 0, _ => rfl
  | i + 1, v => by
    simp only [hardyJetIntegral]
    exact Finset.sum_congr rfl fun j _ => theoremJ_hardy_append J w i (j :: v)

private theorem theoremJ_proj_norm_le (j : Fin 3) :
    ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x j

private theorem theoremJ_smulRight_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (j : Fin 3) (v : H) :
    ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight v‖ ≤ ‖v‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_mul_of_nonneg_right (theoremJ_proj_norm_le j) (norm_nonneg v)).trans
    (le_of_eq (one_mul _))

/-- Uniform `C^{1,1/2}` bounds for order-three jets in `ℝ³`. -/
theorem theoremJ_jet_c1Bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin 3) → Phys → H),
      IsHilbertSobolevJet 3 J →
        Continuous (hilbertRep (J [])) ∧
        (∀ x, HasFDerivAt (hilbertRep (J [])) (theoremJ_jetDeriv J x) x) ∧
        (∀ x, ‖hilbertRep (J []) x‖ ≤ C * √(hilbertJetNormSq J 3)) ∧
        (∀ x, ‖theoremJ_jetDeriv J x‖ ≤ C * √(hilbertJetNormSq J 3)) ∧
        (∀ x y, ‖theoremJ_jetDeriv J x - theoremJ_jetDeriv J y‖ ≤
          C * √(hilbertJetNormSq J 3) * √‖x - y‖) := by
  obtain ⟨C3, hC3, h3⟩ := jet_embedding.{0} 3 3 (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := jet_embedding.{0} 3 2 (by norm_num)
  obtain ⟨Cg, hCg, hg⟩ := jet_grad_holder.{0} 3 3 (by norm_num)
  refine ⟨√(2 * C3) + 3 * √(2 * C2) + 3 * √Cg, by positivity,
    fun H _ _ _ _ _ J hJ => ?_⟩
  set N := hilbertJetNormSq J 3 with hNdef
  have hN : 0 ≤ N := hilbertJetNormSq_nonneg J 3
  have hle : ∀ k, k ≤ 3 → hardyJetIntegral J k [] ≤ N := fun k hk =>
    hardyJetIntegral_le_hilbertJetNormSq J hk
  have hsN : 0 ≤ √N := Real.sqrt_nonneg N
  obtain ⟨hcont, -, hb3⟩ := h3 H J hJ
  -- the first-order jets
  have hJj : ∀ j : Fin 3, IsHilbertSobolevJet 2 (fun z => J (z ++ [j])) := fun j =>
    hJ.from_component [j] (by simp)
  have hrepj : ∀ (j : Fin 3) (x : Phys),
      ‖hilbertRep (J [j]) x‖ ≤ √(2 * C2) * √N := by
    intro j x
    have hb := ((h2 H _ (hJj j)).2.2 1 one_pos x)
    simp only [one_pow, one_mul, div_one, List.nil_append] at hb
    have e0 : hardyJetIntegral (fun z => J (z ++ [j])) 0 [] ≤ N := by
      rw [theoremJ_hardy_append]
      calc hardyJetIntegral J 0 ([] ++ [j]) ≤ hardyJetIntegral J 1 [] := by
            simp only [List.nil_append, hardyJetIntegral]
            exact Finset.single_le_sum (f := fun i => ∫ x, ‖J [i] x‖ ^ 2)
              (fun i _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ N := hle 1 (by norm_num)
    have e2 : hardyJetIntegral (fun z => J (z ++ [j])) 2 [] ≤ N := by
      rw [theoremJ_hardy_append]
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
  refine ⟨hcont, fun x => theoremJ_cusp_jetC1_holds H J hJ x, ?_, ?_, ?_⟩
  · intro x
    have hb := hb3 1 one_pos x
    simp only [one_pow, one_mul, div_one] at hb
    have hsq : ‖hilbertRep (J []) x‖ ^ 2 ≤ 2 * C3 * N := by
      calc _ ≤ C3 * (hardyJetIntegral J 0 [] + hardyJetIntegral J 3 []) := hb
        _ ≤ C3 * (N + N) := by gcongr <;> exact hle _ (by norm_num)
        _ = 2 * C3 * N := by ring
    have : ‖hilbertRep (J []) x‖ ≤ √(2 * C3) * √N := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hsq
    refine this.trans ?_
    gcongr
    have : 0 ≤ 3 * √(2 * C2) + 3 * √Cg := by positivity
    linarith
  · intro x
    calc ‖theoremJ_jetDeriv J x‖
        ≤ ∑ j : Fin 3, ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
            (hilbertRep (J [j]) x)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, √(2 * C2) * √N := Finset.sum_le_sum fun j _ =>
          (theoremJ_smulRight_norm_le j _).trans (hrepj j x)
      _ = 3 * √(2 * C2) * √N := by simp; ring
      _ ≤ (√(2 * C3) + 3 * √(2 * C2) + 3 * √Cg) * √N := by
          gcongr
          have : 0 ≤ √(2 * C3) := Real.sqrt_nonneg _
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
    have hdiff : theoremJ_jetDeriv J x - theoremJ_jetDeriv J y =
        ∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
          (hilbertRep (J [j]) x - hilbertRep (J [j]) y) := by
      simp only [theoremJ_jetDeriv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext v
      simp [smul_sub]
    rw [hdiff]
    calc _ ≤ ∑ j : Fin 3, ‖(EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
            (hilbertRep (J [j]) x - hilbertRep (J [j]) y)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, √Cg * √N * √‖x - y‖ := Finset.sum_le_sum fun j _ =>
          (theoremJ_smulRight_norm_le j _).trans (hterm j)
      _ = 3 * √Cg * √N * √‖x - y‖ := by simp; ring
      _ ≤ (√(2 * C3) + 3 * √(2 * C2) + 3 * √Cg) * √N * √‖x - y‖ := by
          gcongr
          have : 0 ≤ √(2 * C3) := Real.sqrt_nonneg _
          have : 0 ≤ 3 * √(2 * C2) := by positivity
          linarith

end ThermalCrystals.Ground
