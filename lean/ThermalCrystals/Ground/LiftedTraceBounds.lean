module

public import ThermalCrystals.Ground.RadialLiftJet
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.SobolevTraceRadial
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The trace of a lifted mode

In dimension `2d + 3` a mode with `d + 4` derivatives in `H`, and
`d + 3` in the form space, has a continuous trace at every point. The trace is bounded in the form
space, and an even mode approaches its value at the origin at the rate `‖X‖ ^ (3 / 2)`. Two
derivatives of the mode and its source have continuous bounded traces in `H`, and the gradient of an
even mode vanishes at the origin. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground


local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

section Shift

variable {n m : ℕ} {K : Type*} [NormedAddCommGroup K]
  (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K)

/-- The norm of one derivative is part of the norm of the jet. -/
theorem mixedJetIntegral_word_le (i l : ℕ) (u : List (Fin n)) (v : List (Fin m)) :
    mixedJetIntegral J i l u v ≤ mixedJetIntegral J (i + u.length) (l + v.length) [] [] := by
  induction u generalizing i with
  | nil =>
    induction v generalizing l with
    | nil => exact le_rfl
    | cons k v ih =>
      refine le_trans ?_ ((ih (l + 1)).trans_eq (by rw [List.length_cons, add_right_comm]; rfl))
      rw [mixedJetIntegral_succ_right]
      exact Finset.single_le_sum (f := fun k => mixedJetIntegral J i l [] (k :: v))
        (fun k _ => mixedJetIntegral_nonneg J i l [] (k :: v)) (Finset.mem_univ k)
  | cons j u ih =>
    refine le_trans ?_ ((ih (i + 1)).trans_eq (by rw [List.length_cons, add_right_comm]; rfl))
    rw [mixedJetIntegral]
    exact Finset.single_le_sum (f := fun j => mixedJetIntegral J i l (j :: u) v)
      (fun j _ => mixedJetIntegral_nonneg J i l (j :: u) v) (Finset.mem_univ j)

theorem mixedJetIntegral_shift (i l : ℕ) (w u : List (Fin n)) (v : List (Fin m)) :
    mixedJetIntegral (fun w => J (w ++ u)) i l w v = mixedJetIntegral J i l (w ++ u) v := by
  simp only [RadialLift.mixedJetIntegral_eq_wsum, List.append_assoc]

end Shift

/-- The trace of a derivative of a mixed jet, with more than half the dimension of derivatives
left, is continuous and bounded by the norm of the jet. -/
theorem exists_mixedTrace_le {n : ℕ} (m p : ℕ) (hp : n < 2 * p) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} {a b : ℕ} {B : ℝ}, 0 ≤ B →
      IsMixedSobolevJet a b J → mixedJetNormSq J a b ≤ B ^ 2 →
      ∀ (u : List (Fin n)) (v : List (Fin m)), p + u.length ≤ a → v.length ≤ b →
        Continuous (mixedTrace (fun w => J (w ++ u)) v) ∧
        ∀ X, ‖mixedTrace (fun w => J (w ++ u)) v X‖ ≤ C * B := by
  obtain ⟨C, hC, embed⟩ := jet_embedding.{0} n p hp
  refine ⟨√(2 * C), Real.sqrt_nonneg _, fun {K} _ _ _ _ _ J a b B hB hJ norm u v hu hv => ?_⟩
  have shift : IsMixedSobolevJet p b (fun w => J (w ++ u)) := hJ.shiftX u p hu
  obtain ⟨jet, size⟩ := mixed_curry _ shift v hv
  refine ⟨continuous_mixedTrace hp shift hv, fun X => ?_⟩
  have level (k : ℕ) (hk : k ≤ p) : mixedJetIntegral (fun w => J (w ++ u)) k 0 [] v ≤ B ^ 2 := by
    rw [mixedJetIntegral_shift]
    exact ((mixedJetIntegral_word_le J k 0 u v).trans
      (mixedJetIntegral_le_mixedJetNormSq J (by omega) (by omega))).trans norm
  have h := (embed (Lp K 2 (volume : Measure (Euc m))) _ jet).2.2 1 one_pos X
  rw [one_pow, one_pow, one_mul, div_one, size 0 (Nat.zero_le _), size p le_rfl] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [level 0 (Nat.zero_le _), level p le_rfl]

/-- The trace commutes with a bounded operator. -/
theorem mixedTrace_map {n m p b : ℕ} (hp : n < 2 * p) {F H : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [InnerProductSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (I : F →L[ℝ] H)
    {J : List (Fin n) → List (Fin m) → Euc n × Euc m → F}
    {L : List (Fin n) → List (Fin m) → Euc n × Euc m → H} (hJ : IsMixedSobolevJet p b J)
    {v : List (Fin m)} (hv : v.length ≤ b) (same : (fun z => I (J [] v z)) =ᵐ[volume] L [] v)
    (X : Euc n) :
    ∀ᵐ y ∂(volume : Measure (Euc m)), I (mixedTrace J v X y) = mixedTrace L v X y := by
  have slices : mixedSlice (L [] v) =ᵐ[(volume : Measure (Euc n))]
      fun X => I.compLpL 2 volume (mixedSlice (J [] v) X) := by
    have same' : ∀ᵐ z ∂((volume : Measure (Euc n)).prod (volume : Measure (Euc m))),
        I (J [] v z) = L [] v z := same
    filter_upwards [mixedSlice_ae_eq same, ae_memLp_mixedSlice (hJ.memLp [] v (Nat.zero_le _) hv)]
      with X h hX
    rw [← h, mixedSlice_of_memLp (f := fun z => I (J [] v z)) (I.comp_memLp' hX)]
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (f := fun y => I (J [] v (X, y))) (I.comp_memLp' hX),
      I.coeFn_compLpL (mixedSlice (J [] v) X), coeFn_mixedSlice hX] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have trace := congrFun (jet_two_norm n p hp _ _ (I.compLpL 2 (volume : Measure (Euc m))) _ _
    (mixed_curry J hJ v hv).1 slices) X
  filter_upwards [I.coeFn_compLpL (mixedTrace J v X)] with y h
  change _ = hilbertRep (mixedSlice (L [] v)) X y
  rw [trace]
  exact h.symm

/-- At `d + 3` derivatives in dimension `2d + 3` the trace of an even mixed jet approaches its value
at the origin at the rate `‖X‖ ^ (3 / 2)`. -/
theorem exists_even_trace_rate {n : ℕ} (m p : ℕ) (hp : 2 * p = n + 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      {J : List (Fin n) → List (Fin m) → Euc n × Euc m → K} {b : ℕ} {B : ℝ}, 0 ≤ B →
      IsMixedSobolevJet p b J → mixedJetNormSq J p b ≤ B ^ 2 →
      (∀ᵐ z ∂(volume : Measure (Euc n × Euc m)), J [] [] (-z.1, z.2) = J [] [] z) →
      ∀ v : List (Fin m), v.length ≤ b → ∀ X,
        ‖mixedTrace J v X - mixedTrace J v 0‖ ≤ C * B * ‖X‖ ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, rate⟩ := jet_even.{0} n p hp
  refine ⟨√C, Real.sqrt_nonneg _, fun {K} _ _ _ _ _ J b B hB hJ norm even v hv X => ?_⟩
  obtain ⟨jet, size⟩ := mixed_curry J hJ v hv
  have slices : ∀ᵐ X ∂(volume : Measure (Euc n)),
      mixedSlice (J [] v) (-X) = mixedSlice (J [] v) X := by
    filter_upwards [mixedSlice_ae_eq (f := fun z => J [] v (-z.1, z.2)) (g := J [] v)
      (mixedJet_levels_even hJ even v hv)] with X h
    rw [← mixedSlice_comp_neg, h]
  have total : hilbertJetNormSq (fun w => mixedSlice (J w v)) p ≤ B ^ 2 := by
    refine (Finset.sum_le_sum fun k hk => ?_).trans norm
    rw [size k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    refine (mixedJetIntegral_word_le J k 0 [] v).trans ?_
    exact Finset.single_le_sum (f := fun l => mixedJetIntegral J k l [] [])
      (fun l _ => mixedJetIntegral_nonneg J k l [] []) (Finset.mem_range.2 (by omega))
  have h := (rate (Lp K 2 (volume : Measure (Euc m))) _ jet slices).2 X
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans ?_)
  have cube : (‖X‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖X‖ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
    norm_num
  rw [mul_pow, mul_pow, Real.sq_sqrt hC, cube]
  calc _ ≤ C * ‖X‖ ^ 3 * B ^ 2 := mul_le_mul_of_nonneg_left total (by positivity)
    _ = _ := by ring

attribute [local instance] InnerProductSpace.complexToReal

/-- The traces in the first variable of the derivative `v` in the second tag, for a lifted mode, its
form-valued lift and its source. The value of the mode at the origin is the trace at `0`. -/
structure LiftedTraceBounds {d : ℕ} {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : F →L[ℝ] H)
    (mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H)
    (form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F)
    (v : List (Fin 3)) (C : ℝ) : Prop where
  form_continuous : Continuous (mixedTrace form v)
  form_le : ∀ X, ‖mixedTrace form v X‖ ≤ C
  image : ∀ X, ∀ᵐ y ∂(volume : Measure Phys), I (mixedTrace form v X y) = mixedTrace mode v X y
  rate : ∀ X, ‖mixedTrace form v X - mixedTrace form v 0‖ ≤ C * ‖X‖ ^ (3 / 2 : ℝ)
  mode_continuous : ∀ u : List (Fin (2 * d + 3)), u.length ≤ 2 →
    Continuous (mixedTrace (fun w => mode (w ++ u)) v)
  mode_le : ∀ u : List (Fin (2 * d + 3)), u.length ≤ 2 →
    ∀ X, ‖mixedTrace (fun w => mode (w ++ u)) v X‖ ≤ C
  gradient_zero : ∀ j, mixedTrace (fun w => mode (w ++ [j])) v 0 = 0
  source_continuous : Continuous (mixedTrace source v)
  source_le : ∀ X, ‖mixedTrace source v X‖ ≤ C

/-- Uniform trace estimates for the mode, its derivatives, form-valued mode and source. -/
theorem exists_lifted_trace (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : F →L[ℝ] H},
      Function.Injective I →
      ∀ {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
        {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F} {B : ℝ},
      0 ≤ B → IsMixedSobolevJet (d + 4) 2 mode → mixedJetNormSq mode (d + 4) 2 ≤ B ^ 2 →
      IsMixedSobolevJet (d + 3) 2 form → mixedJetNormSq form (d + 3) 2 ≤ B ^ 2 →
      (∀ v, v.length ≤ 2 → (fun z => I (form [] v z)) =ᵐ[volume] mode [] v) →
      IsMixedSobolevJet (d + 2) 2 source → mixedJetNormSq source (d + 2) 2 ≤ B ^ 2 →
      (∃ p : ℝ × Phys → H, mode [] [] =ᵐ[volume] fun z => p (‖z.1‖, z.2)) →
      ∀ v : List (Fin 3), v.length ≤ 2 → LiftedTraceBounds I mode source form v (C * B) := by
  obtain ⟨C₁, h₁, trace⟩ := exists_mixedTrace_le (n := 2 * d + 3) 3 (d + 2) (by omega)
  obtain ⟨C₂, h₂, rate⟩ := exists_even_trace_rate (n := 2 * d + 3) 3 (d + 3) (by omega)
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ I inj mode source form B hB hm mode_le hf form_le image hs source_le radial
    v hv
  have le₁ : C₁ * B ≤ (C₁ + C₂) * B := by nlinarith
  have flip : MeasurePreserving (fun z : MixedSobolev.PartialWaveSpace d × Phys => (-z.1, z.2)) volume volume :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have even : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      mode [] [] (-z.1, z.2) = mode [] [] z := by
    obtain ⟨p, radial⟩ := radial
    filter_upwards [radial, flip.quasiMeasurePreserving.ae radial] with z h h'
    rw [h, h', norm_neg]
  have formEven : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)),
      form [] [] (-z.1, z.2) = form [] [] z := by
    have value := image [] (Nat.zero_le _)
    filter_upwards [value, flip.quasiMeasurePreserving.ae value, even] with z h h' same
    exact inj (h'.trans (same.trans h.symm))
  have forms := trace hB hf form_le [] v (by simp) hv
  have modes (u : List (Fin (2 * d + 3))) (hu : u.length ≤ 2) :=
    trace hB hm mode_le u v (by omega) hv
  have sources := trace hB hs source_le [] v (by simp) hv
  exact
  { form_continuous := forms.1
    form_le := fun X => (forms.2 X).trans le₁
    image := mixedTrace_map (p := d + 3) (by omega) I hf hv (image v hv)
    rate := fun X => (rate hB hf form_le formEven v hv X).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))
    mode_continuous := fun u hu => (modes u hu).1
    mode_le := fun u hu X => ((modes u hu).2 X).trans le₁
    gradient_zero := fun j =>
      mixed_even_trace (2 * d + 3) 3 (d + 4) 2 (by omega) H mode hm even j v hv
    source_continuous := sources.1
    source_le := fun X => (sources.2 X).trans le₁ }

end ThermalCrystals.Ground
