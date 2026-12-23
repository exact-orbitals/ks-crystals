module

public import ThermalCrystals.Ground.MixedJetRow
public import ThermalCrystals.Ground.EvaluationHolder
public import ThermalCrystals.Ground.MixedReflection

/-! # Limits of scalar mixed jets

A countable family of bounded sequences of scalar jets of order `d + 3` in `ℝ^(2d+3)` and order two
in `ℝ³`, all even in the first variable, has a common subsequence along which the point values
converge locally uniformly (`exists_even_jet_limits`). Every limit approaches its trace at `X = 0`
at the rate `o(‖X‖ ^ (3 / 2))`, uniformly in `y` and in the Hölder norm of exponent `1 / 2`. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology FourierTransform

namespace ThermalCrystals.Ground

namespace MixedSobolev

/-- A translate of the value of a row is the value of a row of the same norm. -/
theorem exists_besselValue_translate (v : SecondVariableL2) (y : Phys) :
    ∃ w : SecondVariableL2, ‖w‖ = ‖v‖ ∧ ∀ h, besselValue w h = besselValue v (y + h) := by
  let e : Phys → ℂ := fun η => Complex.exp ((2 * Real.pi * inner ℝ η y : ℝ) * Complex.I)
  have norm (η : Phys) : ‖e η‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have cont : Continuous e := by fun_prop
  have mem : MemLp (fun η => e η * v η) 2 (volume : Measure Phys) :=
    (Lp.memLp v).mono (cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
      (.of_forall fun η => by rw [norm_mul, norm, one_mul])
  refine ⟨mem.toLp _, ?_, fun h => ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      mem.aestronglyMeasurable (Lp.aestronglyMeasurable v)
      (.of_forall fun η => by rw [norm_mul, norm, one_mul]))
  · rw [besselValue_eq_inverse, besselValue_eq_inverse, Real.fourierInv_eq',
      Real.fourierInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [mem.coeFn_toLp] with η hη
    simp only [hη, e, smul_eq_mul, Complex.real_smul, inner_add_right]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring

/-- Values of rows are bounded and Hölder continuous of exponent `1 / 2`. -/
theorem besselValue_halfHolder : ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : SecondVariableL2) (y y' : Phys),
    ‖besselValue v y‖ ≤ C * ‖v‖ ∧
    ‖besselValue v y - besselValue v y'‖ ≤ C * ‖v‖ * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, bound⟩ := besselValue_holder
  refine ⟨C, hC, fun v y y' => ⟨(bound v y).1, ?_⟩⟩
  obtain ⟨w, norm, value⟩ := exists_besselValue_translate v y'
  have h := (bound w (y - y')).2
  rwa [value, value, norm, add_zero, add_sub_cancel] at h

end MixedSobolev

open MixedSobolev

/-- The point value of an even jet is even at every point. -/
theorem mixedPointValue_neg {n m a b : ℕ} (hna : n < 2 * a) (hmb : m < 2 * b) {K : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K] [IsScalarTower ℝ ℂ K]
    [CompleteSpace K]
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}
    (hJ : IsMixedSobolevJet a b J)
    (even : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))),
      J [] [] (-z.1, z.2) = J [] [] z)
    (X : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    mixedPointValue J (-X) y = mixedPointValue J X y := by
  obtain ⟨_, _, hD⟩ := mixed_pointValue.{0} n m a b hna hmb
  obtain ⟨cont, value, -⟩ := hD K J hJ
  have flip : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) => (-z.1, z.2)) volume volume :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have h : (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      mixedPointValue J (-z.1) z.2) =ᵐ[volume] fun z => mixedPointValue J z.1 z.2 := by
    filter_upwards [value, flip.quasiMeasurePreserving.ae value, even] with z h₁ h₂ h₃
    exact h₂.trans (h₃.trans h₁.symm)
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (cont.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)) cont).1 h) (X, y)

/-- **Limits of even scalar jets.** -/
theorem exists_even_jet_limits {ι : Type*} [Countable ι] (d : ι → ℕ)
    (J : (i : ι) → ℕ → List (Fin (2 * d i + 3)) → List (Fin 3) →
      EuclideanSpace ℝ (Fin (2 * d i + 3)) × EuclideanSpace ℝ (Fin 3) → ℂ) (B : ι → ℝ)
    (jet : ∀ i n, IsMixedSobolevJet (d i + 3) 2 (J i n))
    (bound : ∀ i n, mixedJetNormSq (J i n) (d i + 3) 2 ≤ B i)
    (even : ∀ i n, ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 * d i + 3)) ×
      EuclideanSpace ℝ (Fin 3))), J i n [] [] (-z.1, z.2) = J i n [] [] z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : (i : ι) →
        EuclideanSpace ℝ (Fin (2 * d i + 3)) × EuclideanSpace ℝ (Fin 3) → ℂ, ∀ i,
      Continuous (f i) ∧
      TendstoLocallyUniformly (fun n z => mixedPointValue (J i (φ n)) z.1 z.2) (f i) atTop ∧
      ∀ ε > (0 : ℝ), ∀ᶠ X in 𝓝 (0 : EuclideanSpace ℝ (Fin (2 * d i + 3))), ∀ y y',
        ‖f i (X, y) - f i (0, y)‖ ≤ ε * ‖X‖ ^ (3 / 2 : ℝ) ∧
        ‖(f i (X, y) - f i (0, y)) - (f i (X, y') - f i (0, y'))‖ ≤
          ε * ‖X‖ ^ (3 / 2 : ℝ) * ‖y - y'‖ ^ (1 / 2 : ℝ) := by
  have row (i : ι) : ∃ C : ℝ, ∀ n, ∃ g : WeightedFourier (d i), ‖g‖ ≤ C ∧
      ∀ z, representative g z = mixedPointValue (J i n) z.1 z.2 := by
    obtain ⟨C, hC, toRow⟩ := mixedJet_eq_fourierIntegral (d i)
    refine ⟨√(C * B i), fun n => ?_⟩
    obtain ⟨g, norm, value⟩ := toRow (J i n) (jet i n)
    exact ⟨g, Real.le_sqrt_of_sq_le (norm.trans (mul_le_mul_of_nonneg_left (bound i n) hC)), value⟩
  choose C g hg value using row
  obtain ⟨φ, mono, v, hv⟩ := exists_common_uniform_subsequence d g C hg
  refine ⟨φ, mono, fun i => representative (v i), fun i => ?_⟩
  have tends : TendstoLocallyUniformly
      (fun n z => mixedPointValue (J i (φ n)) z.1 z.2) (representative (v i)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro S hS
    exact (hv i S hS).congr (.of_forall fun n z _ => value i (φ n) z)
  refine ⟨representative_continuous _, tends, fun ε hε => ?_⟩
  have point (z) := (tendstoLocallyUniformlyOn_univ.2 tends).tendsto_at (Set.mem_univ z)
  have profile : Function.Even (tagProfile (v i)) := by
    refine tagProfile_even _ fun X y => ?_
    refine tendsto_nhds_unique (point (-X, y)) ((point (X, y)).congr fun n => ?_)
    exact (mixedPointValue_neg (by omega) (by norm_num) (jet i (φ n)) (even i (φ n)) X y).symm
  obtain ⟨A, hA, holder⟩ := besselValue_halfHolder
  have small := (even_tagProfile_remainder (v i) profile).def
    (show 0 < ε / (A + 1) by positivity)
  filter_upwards [small] with X hX y y'
  have size : A * ‖tagProfile (v i) X - tagProfile (v i) 0‖ ≤ ε * ‖X‖ ^ (3 / 2 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hX
    have pos : 0 ≤ ‖X‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ (A + 1) * (ε / (A + 1) * ‖X‖ ^ (3 / 2 : ℝ)) :=
          mul_le_mul (by linarith) hX (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have h := holder (tagProfile (v i) X - tagProfile (v i) 0) y y'
  simp only [besselValue_sub, ← representative_eq_besselValue] at h
  exact ⟨h.1.trans size, h.2.trans
    (mul_le_mul_of_nonneg_right size (Real.rpow_nonneg (norm_nonneg _) _))⟩

end ThermalCrystals.Ground
