module

public import ThermalCrystals.Ground.WeightedClass

/-! # The energy of a masked column

The energy step without derivatives. If the column solves the equation with the pole of the first
tag, a regular potential and the drift of the second tag, then a square
integral of `K' w` bounds the energy of `χ K w` (`basic_energy_step`). The pole and the drift are
bounded by the energy of the test, by Hardy's inequality and by its gradient in the second tag. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {I : F →L[ℝ] H}

private theorem sqrt_two_le : Real.sqrt 2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Hardy's inequality for the value of an energy. -/
theorem norm_pole_le (q : energyGraph 6 I) :
    MemLp (fun z => ‖tagX z‖⁻¹ • energyValue I q z) 2 volume ∧
      ‖jetColumn fun z => ‖tagX z‖⁻¹ • energyValue I q z‖ ≤ 12 * ‖q‖ := by
  obtain ⟨mem, le⟩ := coordinate_hardy (Fin.castAddEmb 3 : Fin 3 ↪ Fin (3 + 3)) fun k =>
    HasCoordinateDerivative.of_weakGradient (energyValue_gradient I q) (letterX k)
  simp only [norm_tagX]
  refine ⟨mem, ?_⟩
  have grad (k : Fin 3) : ‖energyGradient I (letterX k) q‖ ≤ 2 * ‖q‖ :=
    ((energyGradient I (letterX k)).le_of_opNorm_le (energyGradient_norm_le I _) q).trans
      (mul_le_mul_of_nonneg_right sqrt_two_le (norm_nonneg q))
  have sq (k : Fin 3) := pow_le_pow_left₀ (norm_nonneg _) (grad k) 2
  refine abs_le_of_sq_le_sq' (le.trans ?_) (by positivity) |>.2
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => sq k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  nlinarith [sq_nonneg ‖q‖]

/-- A unit vector in the second tag does not increase the norm. -/
private theorem exists_direction (k : Fin 3) (S : Column 6 H) : ∃ E : Column 6 H,
    (∀ᵐ z ∂(volume : Measure (Euclid 6)), E z = (tagY z k / ‖tagY z‖) • S z) ∧ ‖E‖ ≤ ‖S‖ := by
  set m : Euclid 6 → H →L[ℝ] H := fun z => (tagY z k / ‖tagY z‖) • ContinuousLinearMap.id ℝ H
  have meas : AEStronglyMeasurable m volume := by
    have : Measurable fun z : Euclid 6 => tagY z k / ‖tagY z‖ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp tagY.continuous).measurable).div
        tagY.continuous.norm.measurable
    exact this.aestronglyMeasurable.smul_const _
  have bound (z : Euclid 6) : ‖m z‖ ≤ 1 := by
    have h₁ : ‖tagY z k / ‖tagY z‖‖ ≤ 1 := by
      rw [norm_div, norm_norm]
      exact div_le_one_of_le₀ (PiLp.norm_apply_le (tagY z) k) (norm_nonneg _)
    rw [norm_smul]
    exact (mul_le_mul h₁ ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  refine ⟨fieldColumn m S, fieldColumn_ae meas bound S, ?_⟩
  simpa only [one_mul] using fieldColumn_norm_le meas bound S

private theorem cut_algebra (K : H →L[ℝ] H) {x ρ κ ζ Z : ℝ} {g u r : H} {D : Fin 3 → H}
    {e : Fin 3 → ℝ} (h : g = (Z / ρ) • u + r + κ • u - ζ • ∑ k, e k • D k) :
    x • K g = Z • ρ⁻¹ • x • K u + x • (K r + κ • K u) - ζ • ∑ k, e k • x • K (D k) := by
  rw [h]
  simp only [map_sub, map_add, map_smul, map_sum, smul_sub, smul_add, Finset.smul_sum,
    div_eq_mul_inv, mul_smul]
  simp only [smul_comm x]
  abel

private theorem norm_combination_le {P P' : H} {E : Fin 3 → H} {ζ Z b : ℝ} (hE : ∀ k, ‖E k‖ ≤ b) :
    ‖Z • P + P' - ζ • ∑ k, E k‖ ≤ |Z| * ‖P‖ + ‖P'‖ + |ζ| * (3 * b) := by
  have h₁ := norm_sub_le (Z • P + P') (ζ • ∑ k, E k)
  have h₂ := norm_add_le (Z • P) P'
  rw [norm_smul, Real.norm_eq_abs] at h₁ h₂
  have h₃ : ‖∑ k, E k‖ ≤ 3 * b := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hE k).trans_eq ?_)
    simp
  have := mul_le_mul_of_nonneg_left h₃ (abs_nonneg ζ)
  linarith

section Step

variable {N K K' : H →L[ℝ] H} {c M κ ζ Z Λ B : ℝ} {U Q : Set (Euclid 6)}
  {R : Euclid 6 → H →L[ℝ] H} {w : energyGraph 6 I} {χ : Cutoff 6}

/-- The regular part of the masked source. -/
private theorem regular_part_le (mask : MaskStep I N K K' c) (openU : IsOpen U)
    (contR : ContinuousOn R U) (boundR : ∀ z ∈ U, ∀ f, ‖K (R z f)‖ ≤ M * ‖K' f‖)
    (hM : 0 ≤ M) (hχ : tsupport (⇑χ) ⊆ U) (hQ : tsupport (⇑χ) ⊆ Q)
    (small : ∀ z, |χ z| ≤ 1) (u : Column 6 H) (hB : SquareBound Q B fun z => K' (u z)) :
    LocallyL2 U (fun z => K (R z (u z)) + κ • K (u z)) ∧
      ‖cutFunction χ fun z => K (R z (u z)) + κ • K (u z)‖ ≤ (M + |κ| * c) * B := by
  have hc := mask.nonneg
  have hu : LocallyL2 U u := Lp.locallyL2 u
  have loc : LocallyL2 U fun z => K (R z (u z)) + κ • K (u z) :=
    (((hu.field openU contR).fibre K).add (hu.fibre (κ • K))).congr
      (.of_forall fun z _ => by rw [smul_apply])
  refine ⟨loc, (norm_cutFunction_le_mul loc (hu.fibre K') hχ (.of_forall fun z hz => ?_)).trans
    (mul_le_mul_of_nonneg_left (by simpa using hB.norm_cutFunction_le hQ zero_le_one small)
      (by positivity))⟩
  have h₁ := boundR z hz (u z)
  have h₃ : ‖κ • K (u z)‖ ≤ |κ| * (c * ‖K' (u z)‖) := by
    rw [norm_smul, Real.norm_eq_abs, mask.split]
    exact mul_le_mul_of_nonneg_left (mask.factor.le_of_opNorm_le mask.factor_norm _) (abs_nonneg κ)
  have h₅ := norm_add_le (K (R z (u z))) (κ • K (u z))
  linarith

/-- The masked source in terms of the localized energy. -/
private theorem cut_source_eq {G v P P' : Column 6 H} {D E : Fin 3 → Column 6 H}
    (source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      G z = (Z / ‖tagX z‖) • v z + R z (v z) + κ • v z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • D k z)
    (hχ : tsupport (⇑χ) ⊆ U)
    (hP : ∀ᵐ z ∂(volume : Measure (Euclid 6)), P z =
      ‖tagX z‖⁻¹ • cutColumn χ (K.compLpL 2 volume v) z)
    (hP' : ∀ᵐ z ∂(volume : Measure (Euclid 6)), P' z =
      χ z • (K (R z (v z)) + κ • K (v z)))
    (hE : ∀ k, ∀ᵐ z ∂(volume : Measure (Euclid 6)), E k z =
      (tagY z k / ‖tagY z‖) • cutColumn χ (K.compLpL 2 volume (D k)) z) :
    cutColumn χ (K.compLpL 2 volume G) = Z • P + P' - ζ • ∑ k, E k := by
  have readP : ∀ᵐ z ∂(volume : Measure (Euclid 6)), P z = ‖tagX z‖⁻¹ • χ z • K (v z) := by
    filter_upwards [hP, K.coeFn_compLpL v, cutColumn_ae χ (K.compLpL 2 volume v)] with z h₁ h₂ h₃
    rw [h₁, h₃, h₂]
  have readE : ∀ᵐ z ∂(volume : Measure (Euclid 6)), (∑ k, E k : Column 6 H) z =
      ∑ k, (tagY z k / ‖tagY z‖) • χ z • K (D k z) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ E, ae_all_iff.mpr hE,
      ae_all_iff.mpr fun k : Fin 3 => cutColumn_ae χ (K.compLpL 2 volume (D k)),
      ae_all_iff.mpr fun k : Fin 3 => K.coeFn_compLpL (D k)] with z h₁ h₂ h₃ h₄
    rw [h₁, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [h₂, h₃, h₄]
  apply Lp.ext
  filter_upwards [source, cutColumn_ae χ (K.compLpL 2 volume G), K.coeFn_compLpL G, readP, readE,
    hP', Lp.coeFn_sub (Z • P + P') (ζ • ∑ k, E k), Lp.coeFn_add (Z • P) P',
    Lp.coeFn_smul Z P, Lp.coeFn_smul ζ (∑ k, E k)] with z h₁ h₂ h₃ h₄ h₅ h₆ a₁ a₂ a₃ a₄
  rw [a₁, Pi.sub_apply, a₂, Pi.add_apply, a₃, a₄, Pi.smul_apply, Pi.smul_apply, h₂, h₃, h₄, h₅, h₆]
  by_cases hz : z ∈ tsupport (⇑χ)
  · exact cut_algebra K (h₁ (hχ hz))
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- The localized derivative of a masked column. -/
private theorem localized_gradient_le (q : energyGraph 6 I) (i : Fin 6) {v d : Column 6 H}
    (grad : energyGradient I i q = cutColumn (cutDeriv i χ) v + cutColumn χ d) :
    ‖cutColumn χ d‖ ≤ 2 * (‖q‖ + cutoffLoss χ v) := by
  rw [← sub_eq_iff_eq_add'.mpr grad]
  refine (norm_sub_le _ _).trans ?_
  have h₁ := ((energyGradient I i).le_of_opNorm_le (energyGradient_norm_le I _) q).trans
    (mul_le_mul_of_nonneg_right sqrt_two_le (norm_nonneg q))
  have h₂ : ‖cutColumn (cutDeriv i χ) v‖ ≤ cutoffLoss χ v := cutDeriv_norm_le_loss χ _ _
  have h₃ := cutoffLoss_nonneg χ v
  linarith

/-- The norm of the masked source on the support of the cutoff. -/
private theorem masked_source_le (mask : MaskStep I N K K' c) (openU : IsOpen U)
    (contR : ContinuousOn R U) (boundR : ∀ z ∈ U, ∀ f, ‖K (R z f)‖ ≤ M * ‖K' f‖)
    {G : Column 6 H} (source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      G z = (Z / ‖tagX z‖) • energyValue I w z + R z (energyValue I w z) + κ • energyValue I w z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z)
    (hM : 0 ≤ M) (hχ : tsupport (⇑χ) ⊆ U) (hQ : tsupport (⇑χ) ⊆ Q)
    (small : ∀ z, |χ z| ≤ 1) (hB : SquareBound Q B fun z => K' (energyValue I w z))
    {q : energyGraph 6 I}
    (value : energyValue I q = cutColumn χ (K.compLpL 2 volume (energyValue I w)))
    (grad : ∀ i, energyGradient I i q =
      cutColumn (cutDeriv i χ) (K.compLpL 2 volume (energyValue I w)) +
        cutColumn χ (K.compLpL 2 volume (energyGradient I i w))) :
    ‖cutColumn χ (K.compLpL 2 volume G)‖ ≤ (12 * |Z| + 6 * |ζ|) *
      (‖q‖ + cutoffLoss χ (K.compLpL 2 volume (energyValue I w))) + (M + |κ| * c) * B := by
  obtain ⟨loc, regular⟩ := regular_part_le (κ := κ) mask openU contR boundR hM hχ
    hQ small (energyValue I w) hB
  obtain ⟨loss, hl⟩ : ∃ l, l = cutoffLoss χ (K.compLpL 2 volume (energyValue I w)) := ⟨_, rfl⟩
  have hloss : 0 ≤ loss := hl ▸ cutoffLoss_nonneg _ _
  rw [← hl]
  have hq := norm_nonneg q
  have pole := (norm_pole_le q).2
  choose E hE normE using fun k => exists_direction k
    (cutColumn χ (K.compLpL 2 volume (energyGradient I (letterY k) w)))
  have normE' (k : Fin 3) : ‖E k‖ ≤ 2 * (‖q‖ + loss) :=
    (normE k).trans (hl ▸ localized_gradient_le q (letterY k) (grad (letterY k)))
  have readP : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      jetColumn (fun z => ‖tagX z‖⁻¹ • energyValue I q z) z =
        ‖tagX z‖⁻¹ • cutColumn χ (K.compLpL 2 volume (energyValue I w)) z :=
    value ▸ jetColumn_ae (norm_pole_le q).1
  refine (congrArg norm (cut_source_eq source hχ readP (cutFunction_ae loc hχ) hE)).trans_le
    ((norm_combination_le normE').trans ?_)
  have := mul_le_mul_of_nonneg_left (pole.trans (show 12 * ‖q‖ ≤ 12 * (‖q‖ + loss) by linarith))
    (abs_nonneg Z)
  linarith

/-- The value of a localized masked column. -/
private theorem norm_cut_masked_le (mask : MaskStep I N K K' c) (u : Column 6 H)
    (hB : SquareBound Q B fun z => K' (u z)) {φ : Cutoff 6} {b : ℝ} (hφ : tsupport (⇑φ) ⊆ Q)
    (hb : 0 ≤ b) (le : ∀ z, |φ z| ≤ b) : ‖cutFunction φ fun z => K (u z)‖ ≤ c * (b * B) :=
  (norm_cutFunction_le_mul (U := univ) ((Lp.locallyL2 u).fibre K) ((Lp.locallyL2 u).fibre K')
    (subset_univ _) (.of_forall fun z _ => by
      rw [mask.split]; exact mask.factor.le_of_opNorm_le mask.factor_norm _)).trans
        (mul_le_mul_of_nonneg_left (hB.norm_cutFunction_le hφ hb le) mask.nonneg)

private theorem cutColumn_masked (K : H →L[ℝ] H) (u : Column 6 H) :
    cutColumn χ (K.compLpL 2 volume u) = cutFunction χ fun z => K (u z) := by
  apply Lp.ext
  filter_upwards [cutColumn_ae χ (K.compLpL 2 volume u),
    cutFunction_ae (U := univ) ((Lp.locallyL2 u).fibre K) (subset_univ _),
    K.coeFn_compLpL u] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃]

private theorem localizedQuotient_gradient {A : F →L[ℝ] F} (compat : I.comp A = K.comp I) (h : ℝ)
    (i : Fin 6) : energyGradient I i (localizedQuotient I A K compat χ [] w h) =
      cutColumn (cutDeriv i χ) (K.compLpL 2 volume (energyValue I w)) +
        cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) := by
  rw [localizedQuotient, cutEnergy_gradient, transverseMask_value, transverseMask_gradient]
  rfl

private theorem source_product_le {A C T q l v : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hl : 0 ≤ l) (h₁ : v ≤ q) (h₂ : v ≤ T) :
    (A * (q + l) + C) * v ≤ (A * T + C) * (q + l) := by
  have e₁ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hA (add_nonneg hq hl))
  have e₂ := mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_right hl)) hC
  linarith

/-- The cost of the source without derivatives. -/
private theorem basic_cost (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (mask : MaskStep I N K K' c) (openU : IsOpen U)
    (contR : ContinuousOn R U) (boundR : ∀ z ∈ U, ∀ f, ‖K (R z f)‖ ≤ M * ‖K' f‖)
    {G : Column 6 H} (source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      G z = (Z / ‖tagX z‖) • energyValue I w z + R z (energyValue I w z) + κ • energyValue I w z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z)
    (hM : 0 ≤ M) (hχ : tsupport (⇑χ) ⊆ U) (hQ : tsupport (⇑χ) ⊆ Q)
    (small : ∀ z, |χ z| ≤ 1) (hB : SquareBound Q B fun z => K' (energyValue I w z)) :
    SourceCost I mask.formMask K mask.compat χ [] w (K.compLpL 2 volume G)
      ((12 * |Z| + 6 * |ζ|) * (c * B) + (M + |κ| * c) * B) := by
  have hB₀ := hB.1
  have hc := mask.nonneg
  have hA : 0 ≤ 12 * |Z| + 6 * |ζ| :=
    add_nonneg (mul_nonneg (by norm_num) (abs_nonneg Z)) (mul_nonneg (by norm_num) (abs_nonneg ζ))
  have hC : 0 ≤ (M + |κ| * c) * B :=
    mul_nonneg (add_nonneg hM (mul_nonneg (abs_nonneg κ) hc)) hB₀
  refine ⟨fun _ => (12 * |Z| + 6 * |ζ|) * (c * B) + (M + |κ| * c) * B,
    fun _ => add_nonneg (mul_nonneg hA (mul_nonneg hc hB₀)) hC, tendsto_const_nhds,
        .of_forall fun h => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = localizedQuotient I mask.formMask K mask.compat χ [] w h := ⟨_, rfl⟩
  have value : energyValue I q = cutColumn χ (K.compLpL 2 volume (energyValue I w)) :=
    hq ▸ localizedQuotient_value h
  have grad (i : Fin 6) := localizedQuotient_gradient (χ := χ) (w := w) mask.compat h i
  rw [← hq] at grad
  have le := masked_source_le mask openU contR boundR source hM hχ hQ small hB
    value grad
  rw [← hq]
  change inner ℝ (K.compLpL 2 volume G) (cutColumn χ (energyValue I q)) ≤ _ *
    (‖q‖ + cutoffLoss χ (K.compLpL 2 volume (energyValue I w)))
  have hloss := cutoffLoss_nonneg χ (K.compLpL 2 volume (energyValue I w))
  have norm₁ : ‖energyValue I q‖ ≤ ‖q‖ := energyValue_norm_le I contractive q
  have norm₂ : ‖energyValue I q‖ ≤ c * B := by
    refine (congrArg norm (value.trans (cutColumn_masked K _))).trans_le ?_
    simpa using norm_cut_masked_le mask _ hB hQ zero_le_one small
  rw [← cutColumn_symmetric]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans
    (source_product_le hA hC (norm_nonneg q) hloss norm₁ norm₂))

private theorem cutLoss_masked_le (mask : MaskStep I N K K' c) (u : Column 6 H)
    (hB : SquareBound Q B fun z => K' (u z)) (hQ : tsupport (⇑χ) ⊆ Q) (hΛ : 0 ≤ Λ)
    (slope : ∀ i z, |cutDeriv i χ z| ≤ Λ) :
    cutLoss χ (fun x => K (u x)) ≤ 3 * (c * (Λ * B)) := by
  have hB₀ := hB.1
  have hc := mask.nonneg
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have each (j : Fin 6) := pow_le_pow_left₀ (norm_nonneg _)
    (norm_cut_masked_le mask u hB ((tsupport_cutDeriv j χ).trans hQ) hΛ (slope j)) 2
  refine (Finset.sum_le_sum fun j _ => each j).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (c * (Λ * B))]

/-- The constant of the energy step without derivatives. -/
def basicConstant (c M κ ζ Z : ℝ) : ℝ :=
  (12 * |Z| + 6 * |ζ|) * c + (M + |κ| * c) + 4 * c

private theorem jet_zero (T : H →L[ℝ] H) (u : Column 6 H) : LocalJet U {0} fun _ z => T (u z) :=
  ⟨fun a b hab ha => by
    rw [mem_singleton_iff] at ha ⊢
    exact Multiset.le_zero.mp (ha ▸ hab), fun _ _ => (Lp.locallyL2 u).fibre T, fun b hb => by
    rw [mem_singleton_iff.mp hb]; exact .refl _⟩

private theorem basicConstant_le {x y : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hΛ : 1 ≤ Λ) (hx : x ≤ 3 * (c * (Λ * B))) (hy : y ≤ c * B) :
    (12 * |Z| + 6 * |ζ|) * (c * B) + (M + |κ| * c) * B + x + y ≤
      basicConstant c M κ ζ Z * (Λ * B) := by
  have h : ((12 * |Z| + 6 * |ζ|) * c + (M + |κ| * c) + c) * B ≤
      ((12 * |Z| + 6 * |ζ|) * c + (M + |κ| * c) + c) * (Λ * B) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB hΛ) (by positivity)
  rw [basicConstant]
  linarith

/-- **The energy step without derivatives.** -/
theorem basic_energy_step (inj : Function.Injective I) (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (mask : MaskStep I N K K' c) (openU : IsOpen U)
    (contR : ContinuousOn R U) (boundR : ∀ z ∈ U, ∀ f, ‖K (R z f)‖ ≤ M * ‖K' f‖)
    (eq : ColumnEquation I N U κ ζ
      (fun z => (Z / ‖tagX z‖) • energyValue I w z + R z (energyValue I w z)) w)
    (hM : 0 ≤ M) (hχ : tsupport (⇑χ) ⊆ U) (hQ : tsupport (⇑χ) ⊆ Q)
    (small : ∀ z, |χ z| ≤ 1) (hΛ : 1 ≤ Λ) (slope : ∀ i z, |cutDeriv i χ z| ≤ Λ)
    (hB : SquareBound Q B fun z => K' (energyValue I w z)) :
    ∃ z : energyGraph 6 I, energyValue I z = cutFunction χ (fun x => K (energyValue I w x)) ∧
      ‖z‖ ≤ basicConstant c M κ ζ Z * (Λ * B) := by
  obtain ⟨G, source, law⟩ := eq.source
  have hB₀ := hB.1
  have hc := mask.nonneg
  have loc' : LocallyL2 U fun z => K' (energyValue I w z) := (Lp.locallyL2 _).fibre K'
  have cost := basic_cost contractive mask openU contR boundR source hM hχ hQ small hB
  obtain ⟨z, value, bound⟩ := LocalJet.energy_step I mask.formMask K mask.compat (χ := χ) (a := [])
    (S := {0}) (w := w) (mask.loss.comp K') N inj mask.sym (fun f => mask.ims f) mask.fixed openU
    (jet_zero K _) (.of_forall fun _ _ => rfl) (jet_zero (mask.loss.comp K') _)
    (.of_forall fun _ _ => rfl)
    (mem_singleton _) law hχ cost
  refine ⟨z, value, bound.trans ?_⟩
  have loss := cutLoss_masked_le mask _ hB hQ (zero_le_one.trans hΛ) slope
  have ims : ‖cutFunction χ fun x => (mask.loss.comp K') (energyValue I w x)‖ ≤ c * B := by
    refine (norm_cutFunction_le_mul (loc'.fibre mask.loss) loc' hχ (c := c)
      (.of_forall fun z _ => mask.loss.le_of_opNorm_le mask.loss_norm _)).trans
        (mul_le_mul_of_nonneg_left ?_ hc)
    simpa using hB.norm_cutFunction_le hQ zero_le_one small
  exact basicConstant_le hc hM hB₀ hΛ loss ims

end Step

end ThermalCrystals.Ground.LiftRegularity
