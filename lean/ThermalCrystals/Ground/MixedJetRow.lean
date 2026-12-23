module

public import ThermalCrystals.Ground.MixedSobolevIterated
public import ThermalCrystals.Ground.SobolevTraceMixedTrace

@[expose] public noncomputable section
/-! # Functions of two variables with mixed Sobolev derivatives as weighted Fourier integrals -/

open MeasureTheory Filter Topology FourierTransform TemperedDistribution
open scoped SchwartzMap FourierTransform ComplexConjugate ContDiff

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

namespace ThermalCrystals.Ground.MixedSobolev

section Weighted

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A distribution whose weighted Fourier transform is the `L²` function `g` is the distribution
with this weighted Fourier transform. -/
theorem ofBesselPotential_eq_of_smul (s : ℝ) (f : 𝓢'(V,H)) (g : Lp H 2 (volume : Measure V))
    (h : smulLeftCLM H (fun x : V => (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 f) =
      (g : 𝓢'(V,H))) :
    ofBesselPotential s g = f := by
  have h1 : 𝓕 (besselPotential V H s f) = (g : 𝓢'(V,H)) := by
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
    exact h
  have h2 : besselPotential V H s f = ((𝓕⁻ g : Lp H 2 (volume : Measure V)) : 𝓢'(V,H)) := by
    rw [← Lp.fourierInv_toTemperedDistribution_eq, ← h1, fourierInv_fourier_eq]
  rw [ofBesselPotential, ← h2, besselPotential_besselPotential_apply]
  simp

/-- A distribution with Bessel potential `b` in `L²` has the weighted Fourier transform `𝓕 b`. -/
theorem ofBesselPotential_fourier (s : ℝ) (f : 𝓢'(V,H)) (b : Lp H 2 (volume : Measure V))
    (hb : besselPotential V H s f = (b : 𝓢'(V,H))) : ofBesselPotential s (𝓕 b) = f := by
  unfold ofBesselPotential
  rw [fourierInv_fourier_eq, ← hb, besselPotential_besselPotential_apply]
  simp

/-- Multiplication of an `L²` function by a function of temperate growth, on distributions. -/
theorem smulLeftCLM_lp_eq (m : V → ℂ) (hm : m.HasTemperateGrowth) (f g : Lp H 2 (volume : Measure V))
    (h : ⇑g =ᵐ[volume] fun x => m x • f x) :
    smulLeftCLM H m (f : 𝓢'(V,H)) = (g : 𝓢'(V,H)) := by
  ext φ
  simp only [smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply hm]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, smul_smul]
  simp [smul_eq_mul, mul_comm]

end Weighted

/-- If the Fourier transform of `S` is `(1 + ‖η‖²)` times that of `u`, then the continuous
function with weighted Fourier transform `𝓕 S` is equal to `u` almost everywhere. -/
theorem besselValue_ae_eq_of_weighted (u S : Lp ℂ 2 (volume : Measure Phys))
    (h : ⇑(𝓕 S : Lp ℂ 2 (volume : Measure Phys)) =ᵐ[volume] fun η : Phys => (((1 + ‖η‖ ^ 2 : ℝ)) : ℂ) • (𝓕 u : Lp ℂ 2 (volume : Measure Phys)) η) :
    besselValue (𝓕 S) =ᵐ[volume] ⇑u := by
  have htg : (fun η : Phys => (((1 + ‖η‖ ^ 2 : ℝ)) : ℂ)).HasTemperateGrowth := by
    fun_prop
  have hB : ofBesselPotential 2 (𝓕 S) = (u : 𝓢'(Phys, ℂ)) := by
    apply ofBesselPotential_eq_of_smul
    rw [Lp.fourier_toTemperedDistribution_eq]
    have e : (fun x : Phys => (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
        fun x : Phys => (((1 + ‖x‖ ^ 2 : ℝ)) : ℂ) := by
      funext x
      norm_num
    rw [e]
    exact smulLeftCLM_lp_eq _ htg _ _ h
  have hrep := (besselValue_represents (𝓕 S)).2
  have hcont := (besselValue_represents (𝓕 S)).1
  refine ae_eq_of_integral_contDiff_smul_eq (hcont.locallyIntegrable)
    ((Lp.memLp u).locallyIntegrable (by norm_num)) ?_
  intro φ hφ hcs
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hcs.comp_left rfl
  have hc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  have := hrep (hcomp.toSchwartzMap hc)
  rw [hB, Lp.toTemperedDistribution_apply] at this
  simpa [Complex.coe_smul] using this.symm

end ThermalCrystals.Ground.MixedSobolev

namespace ThermalCrystals.Ground

/-- The function `(1 - (2π)⁻² Δ_y) J` and its derivatives. -/
def secondVariableBessel {n : ℕ} (J : List (Fin n) → List (Fin 3) → Euc n × Euc 3 → ℂ) :
    List (Fin n) → List (Fin 3) → Euc n × Euc 3 → ℂ :=
  fun w v z => J w (v ++ []) z - (1 / (4 * Real.pi ^ 2) : ℝ) •
    (J w (v ++ [0, 0]) z + J w (v ++ [1, 1]) z + J w (v ++ [2, 2]) z)

/-- Applying `1 - (2π)⁻² Δ_y` uses the two derivatives in `y`. -/
theorem isMixedSobolevJet_secondVariableBessel {n a : ℕ}
    {J : List (Fin n) → List (Fin 3) → Euc n × Euc 3 → ℂ} (hJ : IsMixedSobolevJet a 2 J) :
    IsMixedSobolevJet a 0 (secondVariableBessel J) := by
  have h0 := hJ.shiftY [] 0 (by simp)
  have h1 := hJ.shiftY [0, 0] 0 (by simp)
  have h2 := hJ.shiftY [1, 1] 0 (by simp)
  have h3 := hJ.shiftY [2, 2] 0 (by simp)
  have hs := (h1.add h2).add h3
  exact h0.sub (hs.smul (1 / (4 * Real.pi ^ 2) : ℝ))

private theorem sq_four (x y0 y1 y2 c : ℝ) :
    (x + c * (y0 + y1 + y2)) ^ 2 ≤ 4 * (x ^ 2 + c ^ 2 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2)) := by
  nlinarith [sq_nonneg (x - c * y0), sq_nonneg (x - c * y1), sq_nonneg (x - c * y2),
    sq_nonneg (c * y0 - c * y1), sq_nonneg (c * y0 - c * y2), sq_nonneg (c * y1 - c * y2)]

private theorem pointwise_bound (x y0 y1 y2 : ℂ) :
    ‖x - (1 / (4 * Real.pi ^ 2) : ℝ) • (y0 + y1 + y2)‖ ^ 2 ≤
      4 * (‖x‖ ^ 2 + (1 / (4 * Real.pi ^ 2)) ^ 2 * (‖y0‖ ^ 2 + ‖y1‖ ^ 2 + ‖y2‖ ^ 2)) := by
  set c : ℝ := 1 / (4 * Real.pi ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ‖x - c • (y0 + y1 + y2)‖ ≤ ‖x‖ + c * (‖y0‖ + ‖y1‖ + ‖y2‖) := by
    calc ‖x - c • (y0 + y1 + y2)‖ ≤ ‖x‖ + ‖c • (y0 + y1 + y2)‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + c * (‖y0‖ + ‖y1‖ + ‖y2‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        gcongr
        exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  calc ‖x - c • (y0 + y1 + y2)‖ ^ 2 ≤ (‖x‖ + c * (‖y0‖ + ‖y1‖ + ‖y2‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := sq_four _ _ _ _ c

/-- The norm of `(1 - (2π)⁻² Δ_y) J` is bounded by the norms of `J` and its second derivatives in
`y`. -/
theorem mixedJetIntegral_secondVariableBessel_le {n a : ℕ}
    {J : List (Fin n) → List (Fin 3) → Euc n × Euc 3 → ℂ} (hJ : IsMixedSobolevJet a 2 J) :
    ∀ (i : ℕ) (w : List (Fin n)), i + w.length ≤ a →
      mixedJetIntegral (secondVariableBessel J) i 0 w [] ≤
        4 * (mixedJetIntegral J i 0 w [] + (1 / (4 * Real.pi ^ 2)) ^ 2 *
          (mixedJetIntegral J i 0 w [0, 0] + mixedJetIntegral J i 0 w [1, 1] +
            mixedJetIntegral J i 0 w [2, 2]))
  | 0, w, hw => by
    simp only [mixedJetIntegral, secondVariableBessel]
    have hi : ∀ v : List (Fin 3), v.length ≤ 2 →
        Integrable (fun z => ‖J w v z‖ ^ 2) (volume : Measure (Euc n × Euc 3)) := fun v hv =>
      (hJ.memLp w v (by simpa using hw) hv).integrable_norm_pow (by norm_num)
    have hl := hi [] (by simp)
    have h0 := hi [0, 0] (by simp)
    have h1 := hi [1, 1] (by simp)
    have h2 := hi [2, 2] (by simp)
    have hab : Integrable (fun z => ‖J w [0, 0] z‖ ^ 2 + ‖J w [1, 1] z‖ ^ 2)
        (volume : Measure (Euc n × Euc 3)) := h0.add h1
    have habc : Integrable (fun z => ‖J w [0, 0] z‖ ^ 2 + ‖J w [1, 1] z‖ ^ 2 + ‖J w [2, 2] z‖ ^ 2)
        (volume : Measure (Euc n × Euc 3)) := hab.add h2
    have hr : Integrable (fun z => (1 / (4 * Real.pi ^ 2)) ^ 2 *
        (‖J w [0, 0] z‖ ^ 2 + ‖J w [1, 1] z‖ ^ 2 + ‖J w [2, 2] z‖ ^ 2))
        (volume : Measure (Euc n × Euc 3)) := habc.const_mul _
    have hrhs : Integrable (fun z => 4 * (‖J w [] z‖ ^ 2 + (1 / (4 * Real.pi ^ 2)) ^ 2 *
        (‖J w [0, 0] z‖ ^ 2 + ‖J w [1, 1] z‖ ^ 2 + ‖J w [2, 2] z‖ ^ 2)))
        (volume : Measure (Euc n × Euc 3)) := (hl.add hr).const_mul _
    have hlhs : Integrable (fun z => ‖J w ([] ++ []) z - (1 / (4 * Real.pi ^ 2) : ℝ) •
        (J w ([] ++ [0, 0]) z + J w ([] ++ [1, 1]) z + J w ([] ++ [2, 2]) z)‖ ^ 2)
        (volume : Measure (Euc n × Euc 3)) := by
      have := (isMixedSobolevJet_secondVariableBessel hJ).memLp w [] (by simpa using hw) (by simp)
      exact this.integrable_norm_pow (by norm_num)
    calc _ ≤ ∫ z, 4 * (‖J w [] z‖ ^ 2 + (1 / (4 * Real.pi ^ 2)) ^ 2 *
          (‖J w [0, 0] z‖ ^ 2 + ‖J w [1, 1] z‖ ^ 2 + ‖J w [2, 2] z‖ ^ 2)) :=
          integral_mono hlhs hrhs fun z => pointwise_bound _ _ _ _
      _ = _ := by
        rw [integral_const_mul, integral_add hl hr, integral_const_mul, integral_add hab h2,
          integral_add h0 h1]
  | i + 1, w, hw => by
    simp only [mixedJetIntegral]
    have IH := fun j : Fin n => mixedJetIntegral_secondVariableBessel_le hJ i (j :: w)
      (by simp only [List.length_cons]; omega)
    calc _ ≤ ∑ j, 4 * (mixedJetIntegral J i 0 (j :: w) [] + (1 / (4 * Real.pi ^ 2)) ^ 2 *
          (mixedJetIntegral J i 0 (j :: w) [0, 0] + mixedJetIntegral J i 0 (j :: w) [1, 1] +
            mixedJetIntegral J i 0 (j :: w) [2, 2])) := Finset.sum_le_sum fun j _ => IH j
      _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]

/-- The three pure second derivatives in `y` are among all the second derivatives. -/
theorem mixedJetIntegral_diag_le {n : ℕ} (J : List (Fin n) → List (Fin 3) → Euc n × Euc 3 → ℂ)
    (i : ℕ) (w : List (Fin n)) :
    mixedJetIntegral J i 0 w [0, 0] + mixedJetIntegral J i 0 w [1, 1] +
      mixedJetIntegral J i 0 w [2, 2] ≤ mixedJetIntegral J i 2 w [] := by
  rw [mixedJetIntegral_succ_right J i 1 w [], Fin.sum_univ_three]
  have e : ∀ k : Fin 3, mixedJetIntegral J i 1 w [k] =
      ∑ k' : Fin 3, mixedJetIntegral J i 0 w [k', k] := fun k =>
    mixedJetIntegral_succ_right J i 0 w [k]
  simp only [e, Fin.sum_univ_three]
  have n0 := fun k₁ k₂ : Fin 3 => mixedJetIntegral_nonneg J i 0 w [k₁, k₂]
  have := n0 0 1; have := n0 0 2; have := n0 1 0; have := n0 1 2; have := n0 2 0; have := n0 2 1
  linarith [n0 0 0, n0 1 1, n0 2 2, n0 0 1, n0 0 2, n0 1 0, n0 1 2, n0 2 0, n0 2 1]

end ThermalCrystals.Ground

namespace ThermalCrystals.Ground
open MixedSobolev

/-- The Fourier transform in `y` as a real-linear map. -/
def secondVariableFourier : SecondVariableL2 →L[ℝ] SecondVariableL2 :=
  ((Lp.fourierTransformₗᵢ Phys ℂ).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

theorem secondVariableFourier_apply (u : SecondVariableL2) : secondVariableFourier u = 𝓕 u := rfl

theorem norm_secondVariableFourier_le : ‖secondVariableFourier‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [secondVariableFourier_apply, one_mul]
  exact (Lp.norm_fourier_eq u).le

theorem norm_sq_eq_integral (η : Phys) : ‖η‖ ^ 2 = η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

/-- For almost every `X` the Fourier transform in `y` of `(1 - (2π)⁻² Δ_y) J` at `X` is `(1 +
‖η‖²)` times that of `J` at `X`. -/
theorem fourier_slice_weighted {d : ℕ}
    {J : List (Fin (2 * d + 3)) → List (Fin 3) → Euc (2 * d + 3) × Euc 3 → ℂ}
    (hJ : IsMixedSobolevJet (d + 3) 2 J) :
    ∀ᵐ X ∂(volume : Measure (Euc (2 * d + 3))),
      ⇑(𝓕 (mixedSlice (secondVariableBessel J [] []) X) : SecondVariableL2) =ᵐ[(volume : Measure Phys)]
        fun η : Phys => (((1 + ‖η‖ ^ 2 : ℝ)) : ℂ) • (𝓕 (mixedTrace J [] X) : SecondVariableL2) η := by
  have hna : 2 * d + 3 < 2 * (d + 3) := by omega
  have hJ' := isMixedSobolevJet_secondVariableBessel hJ
  have e0 := mixedTrace_ae_eq_mixedSlice hna hJ (v := []) (by simp)
  have e1 := mixedTrace_ae_eq_mixedSlice hna hJ (v := [0, 0]) (by simp)
  have e2 := mixedTrace_ae_eq_mixedSlice hna hJ (v := [1, 1]) (by simp)
  have e3 := mixedTrace_ae_eq_mixedSlice hna hJ (v := [2, 2]) (by simp)
  have m0 := ae_memLp_mixedSlice (hJ.memLp [] [] (Nat.zero_le _) (by simp))
  have m1 := ae_memLp_mixedSlice (hJ.memLp [] [0, 0] (Nat.zero_le _) (by simp))
  have m2 := ae_memLp_mixedSlice (hJ.memLp [] [1, 1] (Nat.zero_le _) (by simp))
  have m3 := ae_memLp_mixedSlice (hJ.memLp [] [2, 2] (Nat.zero_le _) (by simp))
  have mS := ae_memLp_mixedSlice (hJ'.memLp [] [] (Nat.zero_le _) (by simp))
  filter_upwards [e0, e1, e2, e3, m0, m1, m2, m3, mS] with X h0 h1 h2 h3 n0 n1 n2 n3 nS
  have hjet := mixedTrace_isHilbertSobolevJet hna hJ X
  have hS : mixedSlice (secondVariableBessel J [] []) X = mixedTrace J [] X - (1 / (4 * Real.pi ^ 2) : ℝ) •
      (mixedTrace J [0, 0] X + mixedTrace J [1, 1] X + mixedTrace J [2, 2] X) := by
    rw [h0, h1, h2, h3]
    refine Lp.ext ?_
    filter_upwards [coeFn_mixedSlice nS, Lp.coeFn_sub (mixedSlice (J [] []) X)
      ((1 / (4 * Real.pi ^ 2) : ℝ) • (mixedSlice (J [] [0, 0]) X + mixedSlice (J [] [1, 1]) X +
        mixedSlice (J [] [2, 2]) X)), Lp.coeFn_smul (1 / (4 * Real.pi ^ 2) : ℝ)
      (mixedSlice (J [] [0, 0]) X + mixedSlice (J [] [1, 1]) X + mixedSlice (J [] [2, 2]) X),
      Lp.coeFn_add (mixedSlice (J [] [0, 0]) X + mixedSlice (J [] [1, 1]) X)
        (mixedSlice (J [] [2, 2]) X),
      Lp.coeFn_add (mixedSlice (J [] [0, 0]) X) (mixedSlice (J [] [1, 1]) X),
      coeFn_mixedSlice n0, coeFn_mixedSlice n1, coeFn_mixedSlice n2, coeFn_mixedSlice n3]
      with y a b c d e f g h i
    simp only [secondVariableBessel, List.nil_append] at a
    simp only [a, b, c, d, e, f, g, h, i, Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
  have hw : ∀ w : List (Fin 3), w.length ≤ 2 →
      ⇑(l2Fourier (⇑(mixedTrace J w X))) =ᵐ[(volume : Measure Phys)] fun η : Phys =>
        (w.map fun i => (2 * Real.pi * Complex.I * (η i : ℂ))).prod •
          l2Fourier (⇑(mixedTrace J [] X)) η := fun w hw =>
    jet_fourier_word (fun v => ⇑(mixedTrace J v X)) hjet w hw
  have hl : ∀ v : List (Fin 3), l2Fourier (⇑(mixedTrace J v X)) = 𝓕 (mixedTrace J v X) :=
    fun v => by simp [l2Fourier, l2Class_coeFn]
  have w1 := hw [0, 0] (by simp)
  have w2 := hw [1, 1] (by simp)
  have w3 := hw [2, 2] (by simp)
  rw [hl] at w1 w2 w3
  simp only [hl] at w1 w2 w3
  rw [hS, ← secondVariableFourier_apply, map_sub, map_smul, map_add, map_add]
  filter_upwards [Lp.coeFn_sub (secondVariableFourier (mixedTrace J [] X))
      ((1 / (4 * Real.pi ^ 2) : ℝ) • (secondVariableFourier (mixedTrace J [0, 0] X) +
        secondVariableFourier (mixedTrace J [1, 1] X) + secondVariableFourier (mixedTrace J [2, 2] X))),
    Lp.coeFn_smul (1 / (4 * Real.pi ^ 2) : ℝ) (secondVariableFourier (mixedTrace J [0, 0] X) +
        secondVariableFourier (mixedTrace J [1, 1] X) + secondVariableFourier (mixedTrace J [2, 2] X)),
    Lp.coeFn_add (secondVariableFourier (mixedTrace J [0, 0] X) + secondVariableFourier (mixedTrace J [1, 1] X))
      (secondVariableFourier (mixedTrace J [2, 2] X)),
    Lp.coeFn_add (secondVariableFourier (mixedTrace J [0, 0] X)) (secondVariableFourier (mixedTrace J [1, 1] X)),
    w1, w2, w3] with η a b c d e f g
  simp only [secondVariableFourier_apply] at a b c d e f g ⊢
  simp only [a, b, c, d, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, e, f, g, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil]
  rw [norm_sq_eq_integral]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  generalize (⇑(𝓕 (mixedTrace J [] X) : SecondVariableL2) η : ℂ) = v
  field_simp
  linear_combination (-4 * ((η.ofLp 0 : ℂ) ^ 2 + (η.ofLp 1 : ℂ) ^ 2 + (η.ofLp 2 : ℂ) ^ 2) * v) * hI

private theorem stronglyMeasurable_simpleFunc_eval {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} (f : SimpleFunc X (Lp ℂ 2 ν)) :
    StronglyMeasurable (Function.uncurry fun x y => f x y) := by
  classical
  induction f using SimpleFunc.induction' with
  | const c => exact (Lp.stronglyMeasurable c).comp_measurable measurable_snd
  | @pcw f g s hs ihf ihg =>
      have h := @StronglyMeasurable.piecewise (X × Y) ℂ _ _ _ _ _ (Classical.decPred _)
        (hs.preimage measurable_fst) ihf ihg
      convert h using 1
      ext ⟨x, y⟩
      by_cases hx : x ∈ s <;>
        simp [SimpleFunc.piecewise_apply, Set.piecewise_eq_of_mem, Set.piecewise_eq_of_notMem, hx]

private theorem memLp_simpleFunc_eval {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] (f : SimpleFunc X (Lp ℂ 2 ν)) (hf : MemLp f 2 μ) :
    MemLp (Function.uncurry fun x y => f x y) 2 (μ.prod ν) := by
  have hsm := stronglyMeasurable_simpleFunc_eval f
  apply (memLp_two_iff_lintegral hsm.aestronglyMeasurable).2
  rw [lintegral_prod _ (hsm.measurable.eNorm.pow_const 2).aemeasurable]
  have hcurry (x : X) : curryL2 ν (fun x y => f x y) x = f x := by
    rw [curryL2_of_memLp (f := fun x y => f x y) (x := x) (Lp.memLp (f x)), Lp.toLp_coeFn]
  calc
    (∫⁻ x, ∫⁻ y, ‖f x y‖ₑ ^ 2 ∂ν ∂μ) =
        ∫⁻ x, ‖curryL2 ν (fun x y => f x y) x‖ₑ ^ 2 ∂μ :=
      lintegral_congr_ae (ae_of_all _ fun x => (eNorm_sq_curryL2 (Lp.memLp (f x))).symm)
    _ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by simp only [hcurry]
    _ < ⊤ := (memLp_two_iff_lintegral hf.aestronglyMeasurable).1 hf

private def simpleLift {d : ℕ} (f : Lp.simpleFunc SecondVariableL2 2 (volume : Measure (PartialWaveSpace d))) :
    WeightedFourier d :=
  (memLp_simpleFunc_eval (Lp.simpleFunc.toSimpleFunc f) (Lp.simpleFunc.memLp f)).toLp _

private theorem tagRow_simpleLift {d : ℕ}
    (f : Lp.simpleFunc SecondVariableL2 2 (volume : Measure (PartialWaveSpace d))) :
    tagRow (simpleLift f) = (f : Lp SecondVariableL2 2 (volume : Measure (PartialWaveSpace d))) := by
  apply Lp.ext
  filter_upwards [tagRow_slice (simpleLift f),
    Measure.ae_ae_of_ae_prod
      (memLp_simpleFunc_eval (Lp.simpleFunc.toSimpleFunc f) (Lp.simpleFunc.memLp f)).coeFn_toLp,
    Lp.simpleFunc.toSimpleFunc_eq_toFun f] with ξ htag hraw hf
  apply Lp.ext
  filter_upwards [htag, hraw] with η ht hr
  rw [ht]
  unfold simpleLift
  rw [hr]
  change (Lp.simpleFunc.toSimpleFunc f) ξ η = (f : Lp SecondVariableL2 2 volume) ξ η
  rw [hf]

private def tagRowIsometry (d : ℕ) :
    WeightedFourier d →ₗᵢ[ℂ] Lp SecondVariableL2 2 (volume : Measure (PartialWaveSpace d)) where
  toFun := tagRow
  map_add' f g := by
    change tagRow (f + g) = tagRow f + tagRow g
    apply Lp.ext
    filter_upwards [tagRow_slice (f + g), tagRow_slice f, tagRow_slice g,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add f g),
      Lp.coeFn_add (tagRow f) (tagRow g)] with ξ hfg hf hg hadd hout
    rw [hout]
    change tagRow (f + g) ξ = tagRow f ξ + tagRow g ξ
    apply Lp.ext
    filter_upwards [hfg, hf, hg, hadd, Lp.coeFn_add (tagRow f ξ) (tagRow g ξ)] with η h1 h2 h3 h4 h5
    simp only [h1, h4, h5, Pi.add_apply, h2, h3]
  map_smul' c f := by
    change tagRow (c • f) = c • tagRow f
    apply Lp.ext
    filter_upwards [tagRow_slice (c • f), tagRow_slice f,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c f),
      Lp.coeFn_smul c (tagRow f)] with ξ hcf hf hsmul hout
    rw [hout]
    change tagRow (c • f) ξ = c • tagRow f ξ
    apply Lp.ext
    filter_upwards [hcf, hf, hsmul, Lp.coeFn_smul c (tagRow f ξ)] with η h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply]
  norm_map' := norm_tagRow

/-- Every square integrable function with values in `L²` of the second variable comes from a
function of both variables. -/
theorem tagRow_surjective (d : ℕ) : Function.Surjective (tagRow (d := d)) := by
  have hclosed : IsClosed (Set.range (tagRow (d := d))) :=
    (tagRowIsometry d).isometry.isClosedEmbedding.isClosed_range
  intro b
  exact (Lp.simpleFunc.denseRange (E := SecondVariableL2) (μ := (volume : Measure (PartialWaveSpace d)))
    (p := 2) (by norm_num)).induction_on b hclosed fun f => ⟨simpleLift f, tagRow_simpleLift f⟩

set_option maxHeartbeats 1000000 in
/-- The Fourier transform in `y` of `(1 - (2π)⁻² Δ_y) J`, as a function of `X` with values in
`L²`, has a Bessel potential in `L²`, bounded by the norm of `J`. -/
theorem bessel_of_mixedJet {d : ℕ} {J : List (Fin (2 * d + 3)) → List (Fin 3) → Euc (2 * d + 3) × Euc 3 → ℂ}
    (hJ : IsMixedSobolevJet (d + 3) 2 J) :
    ∃ b : Lp SecondVariableL2 2 (volume : Measure (Euc (2 * d + 3))),
      besselPotential (Euc (2 * d + 3)) SecondVariableL2 (((d + 3 : ℕ) : ℝ))
        (l2Distribution (fun X => (𝓕 (mixedSlice (secondVariableBessel J [] []) X) : SecondVariableL2))) =
          (b : 𝓢'(Euc (2 * d + 3), SecondVariableL2)) ∧
      MemLp (fun X => (𝓕 (mixedSlice (secondVariableBessel J [] []) X) : SecondVariableL2)) 2
        (volume : Measure (Euc (2 * d + 3))) ∧
      ‖b‖ ^ 2 ≤ 2 ^ (d + 3) * (((d + 3 : ℕ) : ℝ) + 1) * 8 * mixedJetNormSq J (d + 3) 2 := by
  have hJ' := isMixedSobolevJet_secondVariableBessel hJ
  obtain ⟨hcur, hcurN⟩ := mixed_curry (secondVariableBessel J) hJ' [] (le_refl _)
  let Φ : List (Fin (2 * d + 3)) → Euc (2 * d + 3) → SecondVariableL2 := fun w X =>
    secondVariableFourier (mixedSlice (secondVariableBessel J w []) X)
  have hΦ : IsHilbertSobolevJet (d + 3) Φ :=
    (jet_map_clm secondVariableFourier _ hcur).1
  have hΦn := (jet_map_clm secondVariableFourier _ hcur).2
  obtain ⟨b, hb, hbn⟩ := jet_memSobolev Φ hΦ
  -- the norm bound
  set N := mixedJetNormSq J (d + 3) 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
    mixedJetIntegral_nonneg J i l [] []
  have hc2 : ((1 / (4 * Real.pi ^ 2) : ℝ)) ^ 2 ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2 : 1 / (4 * Real.pi ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h1
    have h3 : 0 ≤ 1 / (4 * Real.pi ^ 2) := by positivity
    nlinarith
  have hhardy : ∀ k ≤ d + 3, hardyJetIntegral Φ k [] ≤ 8 * N := by
    intro k hk
    have h1 := hΦn k hk
    have h2 := hcurN k hk
    have h3 := mixedJetIntegral_secondVariableBessel_le hJ k [] (by simpa using hk)
    have h4 := mixedJetIntegral_diag_le J k []
    have h5 := mixedJetIntegral_le_mixedJetNormSq J (a := d + 3) (b := 2) (i := k) (l := 0) hk
      (by norm_num)
    have h6 := mixedJetIntegral_le_mixedJetNormSq J (a := d + 3) (b := 2) (i := k) (l := 2) hk
      le_rfl
    have hT : ‖secondVariableFourier‖ ^ 2 ≤ 1 := by
      have := norm_secondVariableFourier_le
      have h0 := norm_nonneg secondVariableFourier
      nlinarith
    have hh0 := hardyJetIntegral_nonneg (fun w => mixedSlice (secondVariableBessel J w [])) k []
    have hz := mixedJetIntegral_nonneg J k 0 [] []
    calc hardyJetIntegral Φ k [] ≤ ‖secondVariableFourier‖ ^ 2 * hardyJetIntegral
          (fun w => mixedSlice (secondVariableBessel J w [])) k [] := h1
      _ ≤ 1 * hardyJetIntegral (fun w => mixedSlice (secondVariableBessel J w [])) k [] :=
          mul_le_mul_of_nonneg_right hT hh0
      _ = mixedJetIntegral (secondVariableBessel J) k 0 [] [] := by rw [one_mul, h2]
      _ ≤ 4 * (mixedJetIntegral J k 0 [] [] + (1 / (4 * Real.pi ^ 2)) ^ 2 *
          (mixedJetIntegral J k 0 [] [0, 0] + mixedJetIntegral J k 0 [] [1, 1] +
            mixedJetIntegral J k 0 [] [2, 2])) := h3
      _ ≤ 4 * (N + N) := by
          have hs0 : 0 ≤ mixedJetIntegral J k 0 [] [0, 0] + mixedJetIntegral J k 0 [] [1, 1] +
              mixedJetIntegral J k 0 [] [2, 2] := by
            have := mixedJetIntegral_nonneg J k 0 [] [0, 0]
            have := mixedJetIntegral_nonneg J k 0 [] [1, 1]
            have := mixedJetIntegral_nonneg J k 0 [] [2, 2]
            linarith
          have hB : (1 / (4 * Real.pi ^ 2)) ^ 2 * (mixedJetIntegral J k 0 [] [0, 0] +
              mixedJetIntegral J k 0 [] [1, 1] + mixedJetIntegral J k 0 [] [2, 2]) ≤ N := by
            calc _ ≤ 1 * mixedJetIntegral J k 2 [] [] := mul_le_mul hc2 h4 hs0 zero_le_one
              _ ≤ N := by linarith
          linarith
      _ = 8 * N := by ring
  have hbound : ‖b‖ ^ 2 ≤ 2 ^ (d + 3) * (((d + 3 : ℕ) : ℝ) + 1) * 8 * N := by
    rw [hbn]
    calc ∑ k ∈ Finset.range (d + 3 + 1), ((d + 3).choose k : ℝ) * hardyJetIntegral Φ k [] /
          (2 * Real.pi) ^ (2 * k)
        ≤ ∑ _k ∈ Finset.range (d + 3 + 1), 2 ^ (d + 3) * (8 * N) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ d + 3 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hE := hardyJetIntegral_nonneg Φ k []
          have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * k) := one_le_pow₀ (by linarith [Real.pi_gt_three])
          have h2 : ((d + 3).choose k : ℝ) ≤ 2 ^ (d + 3) := by
            exact_mod_cast Nat.choose_le_two_pow (d + 3) k
          calc ((d + 3).choose k : ℝ) * hardyJetIntegral Φ k [] / (2 * Real.pi) ^ (2 * k)
              ≤ ((d + 3).choose k : ℝ) * hardyJetIntegral Φ k [] := div_le_self (by positivity) h1
            _ ≤ 2 ^ (d + 3) * (8 * N) := mul_le_mul h2 (hhardy k hk') hE (by positivity)
      _ = 2 ^ (d + 3) * (((d + 3 : ℕ) : ℝ) + 1) * 8 * N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  exact ⟨b, hb, hΦ.memLp [] (by simp), hbound⟩

/-- A function whose Bessel potential in `X` has the Fourier transform `g` is equal almost
everywhere to the continuous function given by `g`. -/
theorem tagProfile_ae_eq {d : ℕ} (g : WeightedFourier d) (Φ0 : Euc (2 * d + 3) → SecondVariableL2)
    (hΦm : MemLp Φ0 2 (volume : Measure (Euc (2 * d + 3))))
    (hA : ofBesselPotential ((d : ℝ) + 3) (tagRow g) = l2Distribution Φ0) :
    Φ0 =ᵐ[(volume : Measure (Euc (2 * d + 3)))] tagProfile g := by
  have hrep := (tagProfile_critical g).2
  rw [hA] at hrep
  refine ae_eq_of_integral_contDiff_smul_eq (hΦm.locallyIntegrable (by norm_num))
    (((tagProfile_critical g).1).locallyIntegrable) ?_
  intro φ hφ hcs
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hcs.comp_left rfl
  have hc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  have h1 := hrep (hcomp.toSchwartzMap hc)
  rw [l2Distribution_apply hΦm] at h1
  have h1' : ∫ x : Euc (2 * d + 3), ((Complex.ofRealCLM ∘ φ) x) • Φ0 x =
      ∫ x : Euc (2 * d + 3), ((Complex.ofRealCLM ∘ φ) x) • tagProfile g x := h1
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.coe_smul] at h1'
  exact h1'

/-- The weighted Fourier transform in `X` from the Bessel potential. -/
theorem besselPotential_tagRow {d : ℕ} (Φ0 : Euc (2 * d + 3) → SecondVariableL2)
    (b : Lp SecondVariableL2 2 (volume : Measure (Euc (2 * d + 3)))) (g : WeightedFourier d)
    (hg : tagRow g = 𝓕 b)
    (hb : besselPotential (Euc (2 * d + 3)) SecondVariableL2 (((d + 3 : ℕ) : ℝ)) (l2Distribution Φ0) =
      (b : 𝓢'(Euc (2 * d + 3), SecondVariableL2))) :
    ofBesselPotential ((d : ℝ) + 3) (tagRow g) = l2Distribution Φ0 := by
  have hs : (d : ℝ) + 3 = ((d + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [hg, hs]
  exact ofBesselPotential_fourier _ _ b hb

/-- The continuous representative of `g` is equal to `J` almost everywhere. -/
theorem representative_ae_eq {d : ℕ}
    {J : List (Fin (2 * d + 3)) → List (Fin 3) → Euc (2 * d + 3) × Euc 3 → ℂ}
    (hJ : IsMixedSobolevJet (d + 3) 2 J) (g : WeightedFourier d)
    (hB : (fun X => (𝓕 (mixedSlice (secondVariableBessel J [] []) X) : SecondVariableL2)) =ᵐ[(volume : Measure (Euc (2 * d + 3)))]
      tagProfile g) :
    (fun z : PairSpace d => representative g z) =ᵐ[(volume : Measure (PairSpace d))]
      fun z => J [] [] (z.1, z.2) := by
  have hna : 2 * d + 3 < 2 * (d + 3) := by omega
  have hC := fourier_slice_weighted hJ
  have e0 := mixedTrace_ae_eq_mixedSlice hna hJ (v := []) (by simp)
  have m0 := ae_memLp_mixedSlice (hJ.memLp [] [] (Nat.zero_le _) (by simp))
  have hD : ∀ᵐ X ∂(volume : Measure (Euc (2 * d + 3))), ∀ᵐ y ∂(volume : Measure Phys),
      representative g (X, y) = J [] [] (X, y) := by
    filter_upwards [hB, hC, e0, m0] with X h1 h2 h3 h4
    have h5 := besselValue_ae_eq_of_weighted (mixedTrace J [] X)
      (mixedSlice (secondVariableBessel J [] []) X) h2
    have h6 : (tagProfile g X) = 𝓕 (mixedSlice (secondVariableBessel J [] []) X) := h1.symm
    filter_upwards [h5, coeFn_mixedSlice h4] with y k1 k2
    rw [representative_eq_besselValue, h6, k1, h3, k2]
  obtain ⟨g', hgm, hJg⟩ := (hJ.memLp [] [] (Nat.zero_le _) (by simp)).aestronglyMeasurable
  have hmeas : MeasurableSet {z : PairSpace d | representative g z = g' z} :=
    (representative_continuous g).stronglyMeasurable.measurableSet_eq_fun hgm
  have hJg' : ∀ᵐ z ∂((volume : Measure (Euc (2 * d + 3))).prod (volume : Measure Phys)),
      J [] [] z = g' z := hJg
  have hprod : ∀ᵐ z ∂((volume : Measure (Euc (2 * d + 3))).prod (volume : Measure Phys)),
      representative g z = g' z := by
    refine (Measure.ae_prod_iff_ae_ae hmeas).2 ?_
    filter_upwards [hD, Measure.ae_ae_of_ae_prod hJg'] with X h1 h2
    filter_upwards [h1, h2] with y k1 k2
    rw [k1, k2]
  have hprod' : (fun z : PairSpace d => representative g z)
      =ᵐ[(volume : Measure (PairSpace d))] g' := hprod
  exact hprod'.trans hJg.symm

/-- **Mixed Sobolev functions as weighted Fourier integrals.** For every `d` there is `C ≥ 0` such
that every scalar function `J` on `ℝ^{2d+3} × ℝ³` with `d + 3` derivatives in the first and two in
the second variable is the weighted Fourier integral of some `g` in `L²` with `‖g‖² ≤ C ‖J‖²`, and
the integral is the point value of `J` at every point. -/
theorem mixedJet_eq_fourierIntegral :
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ J : List (Fin (2*d+3)) → List (Fin 3) →
          EuclideanSpace ℝ (Fin (2*d+3)) × EuclideanSpace ℝ (Fin 3) → ℂ,
        IsMixedSobolevJet (d + 3) 2 J →
          ∃ g : MixedSobolev.WeightedFourier d, ‖g‖ ^ 2 ≤ C * mixedJetNormSq J (d + 3) 2 ∧
            ∀ z : MixedSobolev.PairSpace d, MixedSobolev.representative g z = mixedPointValue J z.1 z.2 := by
  intro d
  refine ⟨2 ^ (d + 3) * (((d + 3 : ℕ) : ℝ) + 1) * 8, by positivity, ?_⟩
  intro J hJ
  obtain ⟨b, hb, hΦm, hbound⟩ := bessel_of_mixedJet hJ
  obtain ⟨g, hg⟩ := tagRow_surjective d (𝓕 b)
  refine ⟨g, ?_, ?_⟩
  · have : ‖g‖ = ‖b‖ := by rw [← norm_tagRow, hg, Lp.norm_fourier_eq]
    rw [this]
    exact hbound
  · have hna : 2 * d + 3 < 2 * (d + 3) := by omega
    have hmb : 3 < 2 * 2 := by norm_num
    have hA := besselPotential_tagRow _ b g hg hb
    have hB := tagProfile_ae_eq g _ hΦm hA
    have hae := representative_ae_eq hJ g hB
    obtain ⟨C, -, hP⟩ := mixed_pointValue (2 * d + 3) 3 (d + 3) 2 hna hmb
    obtain ⟨hcont, hpae, -⟩ := hP ℂ J hJ
    intro z
    have heq : (fun z : PairSpace d => representative g z) = fun z => mixedPointValue J z.1 z.2 := by
      refine (Continuous.ae_eq_iff_eq (volume : Measure (PairSpace d))
        (representative_continuous g) hcont).1 ?_
      exact hae.trans hpae.symm
    exact congrFun heq z
end ThermalCrystals.Ground
