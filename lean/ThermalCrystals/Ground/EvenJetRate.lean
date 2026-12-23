module

public import ThermalCrystals.Ground.HighDegreeTrace
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.CoulombCuspRegularityTools

/-!
# The rate `‖X‖²` at the axis for even functions

A function on `ℝ^(2d+3)` with `d + 4` weak derivatives, with values in `H²(ℝ³)`, has values at
fixed `X` with one more derivative in `X` than these values need. For an even function the first
derivatives at `X = 0` vanish, and the second derivatives are bounded. So the values at `X` and at
zero differ by at most `C ‖X‖²`, for every derivative in the second variable of order at most two.
Since `H²(ℝ³)` is contained in the Hölder space of exponent `1/2`, this gives the pointwise
statement (`even_jet_rate`).
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal InnerProductSpace
namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-- The values at `X` of an even function with one more derivative than the trace theorem needs
approach the value at the origin at the rate `‖X‖²`. -/
theorem exists_even_trace_sq_rate {n : ℕ} (m p : ℕ) (hp : 2 * p = n + 3) (hn : n < 2 * (p - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} {b : ℕ} {B : ℝ}, 0 ≤ B →
      IsMixedSobolevJet (p + 1) b J → mixedJetNormSq J (p + 1) b ≤ B ^ 2 →
      (∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), J [] [] (-z.1, z.2) = J [] [] z) →
      ∀ v : List (Fin m), v.length ≤ b → ∀ X,
        ‖mixedTrace J v X - mixedTrace J v 0‖ ≤ C * B * ‖X‖ ^ 2 := by
  obtain ⟨C, hC, trace⟩ := exists_mixedTrace_le m (p - 1) hn
  refine ⟨(n:ℝ) ^ 2 * C, by positivity, fun {K} _ _ _ _ _ J b B hB hJ norm even v hv X => ?_⟩
  set T : List (Fin n) → Euc n → Lp K 2 (volume : Measure (Euc m)) :=
    fun u => mixedTrace (fun w => J (w ++ u)) v with hT
  set G : List (Fin n) → Euc n → Lp K 2 (volume : Measure (Euc m)) :=
    fun u X => T u X - if u = [] then T u 0 else 0 with hG
  have cons (j : Fin n) (u : List (Fin n)) : G (j :: u) = T (j :: u) := by
    funext X
    simp only [hG, List.cons_ne_nil, ite_false, sub_zero]
  have step (u : List (Fin n)) (hu : u.length < 2) (x : Euc n) :
      HasFDerivAt (G u) (differential fun j => G (j :: u) x) x := by
    simp only [cons]
    exact (hasFDerivAt_mixedTrace hp hJ (by omega) hv x).sub_const _
  have zero (u : List (Fin n)) (hu : u.length < 2) : G u 0 = 0 := by
    match u, hu with
    | [], _ => simp only [hG, ite_true, sub_self]
    | [j], _ =>
      rw [cons]
      exact mixed_even_trace n m (p + 1) b (by omega) K J hJ even j v hv
    | _ :: _ :: _, hu =>
      simp only [List.length_cons] at hu
      omega
  have top (u : List (Fin n)) (hu : u.length = 2) (x : Euc n) : ‖G u x‖ ≤ C * B := by
    have ne : u ≠ [] := by
      rintro rfl
      simp at hu
    simp only [hG, ite_eq_right ne, sub_zero]
    exact (trace hB hJ norm u v (by omega) hv).2 x
  have h := norm_le_pow_of_vanishing (mul_nonneg hC hB) step zero top 2 [] (by simp) X
  have value : G [] X = mixedTrace J v X - mixedTrace J v 0 := by
    simp only [hG, hT, ite_true, List.append_nil]
  rw [value] at h
  exact h.trans_eq (by ring)

/-- A bound for the Sobolev norm of order two from bounds for each derivative. -/
theorem hilbertJetNormSq_two_le {K : Type*} [NormedAddCommGroup K]
    {J : List (Fin 3) → Phys → K} {A : ℝ}
    (h : ∀ w : List (Fin 3), w.length ≤ 2 → ∫ y, ‖J w y‖ ^ 2 ≤ A) :
    hilbertJetNormSq J 2 ≤ 13 * A := by
  have main : ∀ k (w : List (Fin 3)), k + w.length ≤ 2 → hardyJetIntegral J k w ≤ 3 ^ k * A := by
    intro k
    induction k with
    | zero =>
      intro w hw
      simpa only [hardyJetIntegral, pow_zero, one_mul] using h w (by omega)
    | succ k ih =>
      intro w hw
      refine (Finset.sum_le_sum fun j _ => ih (j :: w) (by
        simp only [List.length_cons]
        omega)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
      push_cast
      ring
  have h₀ := main 0 [] (by simp)
  have h₁ := main 1 [] (by simp)
  have h₂ := main 2 [] (by simp)
  simp only [hilbertJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  linarith

/-- **The rate `‖X‖²` at the axis**, pointwise and in the Hölder norm of exponent `1/2`. -/
theorem even_jet_rate :
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
        [IsScalarTower ℝ ℂ K] [CompleteSpace K]
        {J : List (Fin (2 * d + 3)) → List (Fin 3) →
          EuclideanSpace ℝ (Fin (2 * d + 3)) × EuclideanSpace ℝ (Fin 3) → K} {B : ℝ}, 0 ≤ B →
        IsMixedSobolevJet (d + 4) 2 J → mixedJetNormSq J (d + 4) 2 ≤ B ^ 2 →
        (∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * d + 3)) × EuclideanSpace ℝ (Fin 3))),
          J [] [] (-z.1, z.2) = J [] [] z) →
        ∀ X y y',
          ‖mixedPointValue J X y - mixedPointValue J 0 y‖ ≤ C * B * ‖X‖ ^ 2 ∧
          ‖(mixedPointValue J X y - mixedPointValue J 0 y) -
              (mixedPointValue J X y' - mixedPointValue J 0 y')‖ ≤
            C * B * ‖X‖ ^ 2 * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
  intro d
  obtain ⟨C₁, h₁, rate⟩ := exists_even_trace_sq_rate (n := 2 * d + 3) 3 (d + 3) (by omega)
    (by omega)
  obtain ⟨C₂, h₂, holder⟩ := hilbertRep_halfHolder
  refine ⟨C₂ * (4 * C₁), by positivity, ?_⟩
  intro K _ _ _ _ _ J B hB hJ norm even X y y'
  have hna : 2 * d + 3 < 2 * (d + 4) := by omega
  set D : List (Fin 3) → Phys → K := fun v y => mixedTrace J v X y - mixedTrace J v 0 y with hD
  have jet : IsHilbertSobolevJet 2 D :=
    (mixedTrace_isHilbertSobolevJet hna hJ X).sub (mixedTrace_isHilbertSobolevJet hna hJ 0)
  have value : hilbertRep (D []) = fun y => mixedPointValue J X y - mixedPointValue J 0 y := by
    have hX := mixedPointValue_continuous_ae hna (by norm_num) hJ X
    have h0 := mixedPointValue_continuous_ae hna (by norm_num) hJ 0
    refine hilbertRep_eq_of_continuous _ _ (hX.1.sub h0.1) ?_
    filter_upwards [hX.2, h0.2] with y h h'
    rw [h, h']
  have size : hilbertJetNormSq D 2 ≤ (4 * (C₁ * B * ‖X‖ ^ 2)) ^ 2 := by
    refine (hilbertJetNormSq_two_le (A := (C₁ * B * ‖X‖ ^ 2) ^ 2) fun v hv => ?_).trans ?_
    · refine le_trans (le_of_eq ?_)
        (pow_le_pow_left₀ (norm_nonneg _) (rate hB hJ norm even v hv X) 2)
      rw [← Lp.toLp_coeFn (mixedTrace J v X - mixedTrace J v 0) (Lp.memLp _),
        RadialLift.norm_toLp_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mixedTrace J v X) (mixedTrace J v 0)] with y h
      rw [h]
      rfl
    · nlinarith [sq_nonneg (C₁ * B * ‖X‖ ^ 2)]
  have root : C₂ * √(hilbertJetNormSq D 2) ≤ C₂ * (4 * C₁) * B * ‖X‖ ^ 2 := by
    have : √(hilbertJetNormSq D 2) ≤ 4 * (C₁ * B * ‖X‖ ^ 2) :=
      (Real.sqrt_le_sqrt size).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ C₂ * (4 * (C₁ * B * ‖X‖ ^ 2)) := mul_le_mul_of_nonneg_left this h₂
      _ = _ := by ring
  have h := holder K D jet (‖y‖ + ‖y'‖ + 1)
  have hy : y ∈ ball (0 : Phys) (‖y‖ + ‖y'‖ + 1) :=
    mem_ball_zero_iff.mpr (by linarith [norm_nonneg y'])
  have hy' : y' ∈ ball (0 : Phys) (‖y‖ + ‖y'‖ + 1) :=
    mem_ball_zero_iff.mpr (by linarith [norm_nonneg y])
  have h1 := h.1 y hy
  have h2 := h.2 y hy y' hy'
  rw [value] at h1 h2
  refine ⟨h1.trans root, h2.trans ?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg _)

end ThermalCrystals.Ground
