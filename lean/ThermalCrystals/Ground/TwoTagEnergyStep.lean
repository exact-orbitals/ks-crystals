module

public import ThermalCrystals.Ground.SecondTagDrift

/-! # The energy step for the two-tag column equation

The column solves `⟨w, θ⟩ = ⟨g + κ w - ζ e · ∇_y w, θ⟩` for the interior tests fixed by a mask `N`.
Here `ζ e · ∇_y` is the drift of the cusp gauge and `g` is the remaining source. If the column with
the successor mask `K'` has `p` derivatives in the first tag and `s ≤ 2` in the second, then the
column with the mask `K` gains one derivative in every tag variable. Only words with the same number
of letters of the first tag enter the bound, and the slope of the cutoffs enters once. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A mask `K` that is controlled by its successor `K'`: both `K` and the localization error of the
form are bounded multiples of `K'`. -/
structure MaskStep (I : F →L[ℝ] H) (N K K' : H →L[ℝ] H) (c : ℝ) where
  factor : H →L[ℝ] H
  formMask : F →L[ℝ] F
  loss : H →L[ℝ] H
  nonneg : 0 ≤ c
  factor_norm : ‖factor‖ ≤ c
  loss_norm : ‖loss‖ ≤ c
  split : ∀ f, K f = factor (K' f)
  compat : I.comp formMask = K.comp I
  sym : K.toLinearMap.IsSymmetric
  fixed : ∀ f, N (K f) = K f
  ims : ∀ f, ‖formMask f‖ ^ 2 ≤ inner ℝ f (formMask (formMask f)) + ‖loss (K' (I f))‖ ^ 2

/-- The column equation with the drift of the second tag. -/
structure ColumnEquation (I : F →L[ℝ] H) (N : H →L[ℝ] H) (U : Set (Euclid 6)) (κ ζ : ℝ)
    (g : Euclid 6 → H) (w : energyGraph 6 I) : Prop where
  source : ∃ G : Column 6 H, (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      G z = g z + κ • energyValue I w z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z) ∧
    ∀ θ : energyGraph 6 I, InteriorEnergyTest I U θ →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), N (energyValue I θ z) = energyValue I θ z) →
      inner ℝ w θ = inner ℝ G (energyValue I θ)

variable {I : F →L[ℝ] H} {N K K' : H →L[ℝ] H} {c Ce κ ζ : ℝ} {p s : ℕ} {U : Set (Euclid 6)}
  {g : Euclid 6 → H} {w : energyGraph 6 I} {J JG : Multiset (Fin 6) → Euclid 6 → H}
      {S : Set (Multiset (Fin 6))}
  {e : Fin 3 → Multiset (Fin 6) → Euclid 6 → ℝ}

/-- The gradient of the masked column is read from its jet. -/
theorem jet_gradient {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : F →L[ℝ] H} {K' : H →L[ℝ] H} {w : energyGraph n I} {U : Set (Euclid n)}
    {S : Set (Multiset (Fin n))} {J : Multiset (Fin n) → Euclid n → H} (openU : IsOpen U)
    (jet : LocalJet U S J)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → K' (energyValue I w z) = J 0 z)
    {i : Fin n} (hi : {i} ∈ S) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → K' (energyGradient I i w z) = J {i} z := by
  have weak : HasWeakDerivative U {i} (J 0) fun z => K' (energyGradient I i w z) := by
    rw [hasWeakDerivative_single]
    intro φ hφ
    have global := (HasCoordinateDerivative.of_weakGradient (energyValue_gradient I w) i).fibre K'
    have := global.weak φ
    refine (integral_congr_ae ?_).trans (this.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [agree, K'.coeFn_compLpL (energyValue I w)] with z h₁ h₂
      by_cases hz : z ∈ tsupport (⇑φ)
      · rw [h₂, h₁ (hφ hz)]
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_cutDeriv i φ h), zero_smul,
          zero_smul]
    · filter_upwards [K'.coeFn_compLpL (energyGradient I i w)] with z h
      rw [h]
  have loc : LocallyL2 U fun z => K' (energyGradient I i w z) :=
    (Lp.locallyL2 (energyGradient I i w)).fibre K'
  exact weak.unique openU loc (jet.mem _ hi) (jet.weak _ hi)

/-- A pair of nested cutoffs for one energy step. -/
structure StepCutoffs (U Q : Set (Euclid 6)) (Λ : ℝ) (χ ψ : Cutoff 6) : Prop where
  slope_one : 1 ≤ Λ
  small : ∀ z, |χ z| ≤ 1
  small' : ∀ z, |ψ z| ≤ 1
  slope : ∀ i z, |cutDeriv i χ z| ≤ Λ
  slope' : ∀ i z, |cutDeriv i ψ z| ≤ Λ
  plateau : ∃ W : Set (Euclid 6), IsOpen W ∧ tsupport (⇑χ) ⊆ W ∧ ∀ z ∈ W, ψ z = 1
  inside : tsupport (⇑ψ) ⊆ U
  region : tsupport (⇑ψ) ⊆ Q

theorem StepCutoffs.nested {Q : Set (Euclid 6)} {Λ : ℝ} {χ ψ : Cutoff 6}
    (h : StepCutoffs U Q Λ χ ψ) : tsupport (⇑χ) ⊆ tsupport (⇑ψ) := by
  obtain ⟨W, -, sub, one⟩ := h.plateau
  exact fun z hz => subset_tsupport _ (by
    rw [Function.mem_support, one z (sub hz)]
    exact one_ne_zero)

section Costs

variable {t m : ℕ} {Q : Set (Euclid 6)} {Λ B : ℝ} {χ ψ : Cutoff 6} {a : List (Fin 6)}
  {A : F →L[ℝ] F} {compat : I.comp A = K.comp I}

/-- The drift costs one slope. -/
theorem drift_cost (contractive : ∀ f, ‖I f‖ ≤ ‖f‖) (he : IsUnitField Ce e) (ht : t ≤ 1)
    (cut : StepCutoffs U Q Λ χ ψ)
    {U' : Set (Euclid 6)} (openU' : IsOpen U') (hψ : tsupport (⇑ψ) ⊆ U')
    (jet : LocalJet U' (tagOrder m (t + 1)) J) (ha : (a : Multiset (Fin 6)) ∈ tagOrder m (t + 1))
    (hB : ∀ c, orderX c = orderX a → orderY c ≤ t + 1 → SquareBound Q B (J c))
    (R : H →L[ℝ] H) {P : Column 6 H}
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U' → P z = R (driftJet e J 0 z)) :
    SourceCost I A K compat χ a w P (‖R‖ * (72 * 2 ^ a.length * Ce * Λ * B)) := by
  have drift := drift_jet he openU' jet ht
  have jetR := drift.fibre R
  have hB₀ := (hB a rfl ha.2).1
  have hΛ := cut.slope_one
  have hCe := he.nonneg
  obtain ⟨O, openO, sub, one⟩ := cut.plateau
  have read {φ : Cutoff 6} (hφ : tsupport (⇑φ) ⊆ U') {b : Multiset (Fin 6)}
      (hb : b ∈ tagOrder m t) :
      ‖cutFunction φ fun z => R (driftJet e J b z)‖ ≤ ‖R‖ * ‖cutFunction φ (driftJet e J b)‖ :=
    norm_cutFunction_le_mul (jetR.mem b hb) (drift.mem b hb) hφ
      (.of_forall fun z _ => R.le_opNorm _)
  by_cases h : orderY a = 0
  · have ha' : (a : Multiset (Fin 6)) ∈ tagOrder m t := ⟨ha.1, h.trans_le t.zero_le⟩
    have cost := SourceCost.of_jet (I := I) (A := A) (K := K) (compat := compat) (w := w)
      contractive openU' jetR ha' (cut.nested.trans hψ) agree
    refine cost.mono ((read (cut.nested.trans hψ) ha').trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    refine (norm_drift_le he openU' jet ht ha' (cut.nested.trans hψ)
      (cut.nested.trans cut.region) hΛ cut.small cut.slope hB).trans ?_
    rw [Multiset.coe_card]
    have : 0 ≤ (2:ℝ) ^ a.length * Ce * Λ * B := by positivity
    nlinarith
  · obtain ⟨k, b, hb⟩ := exists_letterY h
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    have perm : a.Perm (letterY k :: b) := Multiset.coe_eq_coe.mp hb
    have hx : orderX (b : Multiset (Fin 6)) = orderX a := by
      rw [hb]; exact (orderX_cons_letterY k _).symm
    have hy : orderY (b : Multiset (Fin 6)) + 1 = orderY a := by
      rw [hb]; exact (orderY_cons_letterY k _).symm
    have hb' : (b : Multiset (Fin 6)) ∈ tagOrder m t :=
      ⟨hx ▸ ha.1, by have := ha.2; change orderY (b : Multiset (Fin 6)) ≤ t; omega⟩
    have cost := SourceCost.of_jet_moved (I := I) (A := A) (K := K) (compat := compat) (w := w)
      cut.small openU' jetR perm hb' hψ openO one sub agree
    refine cost.mono ?_
    have bd := (read hψ hb').trans (mul_le_mul_of_nonneg_left
      (norm_drift_le he openU' jet ht hb' hψ cut.region hΛ cut.small' cut.slope'
        fun c hc hc' => hB c (hc.trans hx) hc') (norm_nonneg R))
    have len : a.length = b.length + 1 := by simpa using perm.length_eq
    have root : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine (mul_le_mul root bd (norm_nonneg _) (by norm_num)).trans ?_
    rw [Multiset.coe_card, len, pow_succ]
    have : 0 ≤ ‖R‖ * ((2:ℝ) ^ b.length * Ce * Λ * B) := by positivity
    linarith

theorem singleton_letterY_mem (k : Fin 3) :
    ({letterY k} : Multiset (Fin 6)) ∈ tagOrder m (t + 1) := by
  rw [← Multiset.cons_zero]
  refine ⟨?_, ?_⟩
  · rw [orderX_cons_letterY]
    exact Nat.zero_le _
  · rw [orderY_cons_letterY]
    exact Nat.succ_le_succ (Nat.zero_le _)

private theorem masked_sum (K R : H →L[ℝ] H) {g₀ G₀ v v' : H} {r : Fin 3 → ℝ}
    {D D' : Fin 3 → H}
    (hg : K g₀ = G₀) (hv : K v = R v') (hD : ∀ k, K (D k) = R (D' k)) :
    K (g₀ + κ • v - ζ • ∑ k, r k • D k) = G₀ + ((κ • R) v' +
      (-ζ • R) (∑ k, r k • D' k)) := by
  have sum : K (∑ k, r k • D k) = R (∑ k, r k • D' k) := by
    simp only [map_sum, map_smul, hD]
  rw [map_sub, map_add, map_smul, map_smul, hg, hv, sum]
  simp only [neg_apply, smul_apply, neg_smul]
  abel

/-- The masked source in terms of the jets. -/
theorem masked_source (mask : MaskStep I N K K' c)
    (he : IsUnitField Ce e) (openU : IsOpen U) (jet : LocalJet U (tagOrder m (t + 1)) J)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K' (energyValue I w z) = J 0 z)
    (agreeG : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K (g z) = JG 0 z) {G : Column 6 H}
    (source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      G z = g z + κ • energyValue I w z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K.compLpL 2 volume G z =
      JG 0 z + ((κ • mask.factor) (J 0 z) + (-ζ • mask.factor) (driftJet e J 0 z)) := by
  have grad (k : Fin 3) := jet_gradient openU jet agree (singleton_letterY_mem k)
  filter_upwards [K.coeFn_compLpL G, agree, agreeG, source, ae_all_iff.mpr grad,
    ae_ne_zero tagY_ne_zero] with z h₀ h₁ h₂ h₃ h₄ hy hz
  have drift : driftJet e J 0 z = ∑ k, (tagY z k / ‖tagY z‖) • J {letterY k} z := by
    simp only [driftJet, Multiset.antidiagonal_zero, Multiset.map_singleton,
      Multiset.sum_singleton, he.value _ z hy, Multiset.cons_zero]
  rw [h₀, h₃ hz, drift]
  exact masked_sum K mask.factor (h₂ hz) (by rw [mask.split, h₁ hz])
    fun k => by rw [mask.split, h₄ k hz]

variable (c Ce κ ζ) in
/-- The constant of the energy step for a word of `n` letters. -/
def stepConstant (n : ℕ) : ℝ := |κ| * c + |ζ| * c * (72 * 2 ^ n * Ce) + 4 * c

/-- The energy step for the two-tag column equation, with a given cost `T` of the external source.
The word `a` has at most `t + 1 ≤ 2` letters of the second tag. -/
theorem two_tag_step_of_cost (inj : Function.Injective I) (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (mask : MaskStep I N K K' c)
    (he : IsUnitField Ce e) (ht : t ≤ 1) (openU : IsOpen U) (eq : ColumnEquation I N U κ ζ g w)
    (jet : LocalJet U (tagOrder m (t + 1)) J)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K' (energyValue I w z) = J 0 z)
    (jetG : LocalJet U S JG)
    (agreeG : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K (g z) = JG 0 z)
    (ha : (a : Multiset (Fin 6)) ∈ tagOrder m (t + 1)) (zeroS : 0 ∈ S)
    (cut : StepCutoffs U Q Λ χ ψ)
    (hB : ∀ c, orderX c = orderX a → orderY c ≤ t + 1 → SquareBound Q B (J c)) {T : ℝ}
    (external : ∀ P : Column 6 H, ∀ U' : Set (Euclid 6), IsOpen U' → tsupport (⇑ψ) ⊆ U' → U' ⊆ U →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U' → P z = JG 0 z) →
        SourceCost I mask.formMask K mask.compat χ a w P T) :
    ∃ z : energyGraph 6 I, energyValue I z = cutFunction χ (fun x => mask.factor (J a x)) ∧
      ‖z‖ ≤ T + stepConstant c Ce κ ζ a.length * (Λ * B) := by
  obtain ⟨G, source, law⟩ := eq.source
  have hB₀ := (hB a rfl ha.2).1
  have hΛ := cut.slope_one
  have hc := mask.nonneg
  have hχ := cut.nested.trans cut.inside
  have hχQ := cut.nested.trans cut.region
  have plain := jet.fibre (κ • mask.factor)
  have drift := (drift_jet he openU jet ht).fibre (-ζ • mask.factor)
  have hBa : ‖cutFunction χ (J a)‖ ≤ B := by
    simpa using (hB a rfl ha.2).norm_cutFunction_le hχQ zero_le_one cut.small
  have fib (R : H →L[ℝ] H) {f : Euclid 6 → H} (hf : LocallyL2 U f) {φ : Cutoff 6}
      (hφ : tsupport (⇑φ) ⊆ U) : ‖cutFunction φ fun z => R (f z)‖ ≤ ‖R‖ * ‖cutFunction φ f‖ :=
    norm_cutFunction_le_mul (hf.fibre R) hf hφ (.of_forall fun z _ => R.le_opNorm _)
  have plainBound : ‖cutFunction χ fun z => (κ • mask.factor) (J a z)‖ ≤ |κ| * c * (Λ * B) := by
    have n : ‖κ • mask.factor‖ ≤ |κ| * c := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left mask.factor_norm (abs_nonneg κ)
    exact (fib (κ • mask.factor) (jet.mem a ha) hχ).trans
      (mul_le_mul n (hBa.trans (le_mul_of_one_le_left hB₀ hΛ)) (norm_nonneg _) (by positivity))
  have cost : SourceCost I mask.formMask K mask.compat χ a w (K.compLpL 2 volume G)
      (T + (|κ| * c * (Λ * B) +
        |ζ| * c * (72 * 2 ^ a.length * Ce) * (Λ * B))) := by
    have zeroT := zero_mem_tagOrder m (t + 1)
    have zeroT' := zero_mem_tagOrder m t
    refine .of_add openU (jetG.mem 0 zeroS) ((plain.mem 0 zeroT).add (drift.mem 0 zeroT'))
      cut.nested cut.inside (masked_source mask he openU jet agree agreeG source) external ?_
    · intro P U' openU' hU' le same
      refine .of_add openU' ((plain.mem 0 zeroT).mono le) ((drift.mem 0 zeroT').mono le)
        cut.nested hU' same ?_ ?_
      · intro P U'' openU'' hU'' le' same
        exact (SourceCost.of_jet contractive openU''
          (plain.mono (le'.trans le) plain.lower subset_rfl) ha (cut.nested.trans hU'') same).mono
            plainBound
      · intro P U'' openU'' hU'' le' same
        refine (drift_cost contractive he ht cut openU'' hU''
          (jet.mono (le'.trans le) jet.lower subset_rfl) ha hB (-ζ • mask.factor) same).mono ?_
        have n : ‖-ζ • mask.factor‖ ≤ |ζ| * c := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg]
          exact mul_le_mul_of_nonneg_left mask.factor_norm (abs_nonneg ζ)
        have hCe := he.nonneg
        refine (mul_le_mul_of_nonneg_right n (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨z, hz, bound⟩ := (jet.fibre mask.factor).energy_step I mask.formMask K mask.compat
    (mask.loss.comp K') N inj mask.sym mask.ims mask.fixed openU
    (by filter_upwards [agree] with z h hz; rw [mask.split, h hz]) (jet.fibre mask.loss)
    (by filter_upwards [agree] with z h hz; rw [ContinuousLinearMap.comp_apply, h hz]) ha law hχ
    cost
  refine ⟨z, hz, bound.trans ?_⟩
  have l₁ : ‖cutFunction χ fun z => mask.loss (J a z)‖ ≤ c * (Λ * B) := by
    refine (fib _ (jet.mem a ha) hχ).trans (mul_le_mul mask.loss_norm
      (hBa.trans (le_mul_of_one_le_left hB₀ hΛ)) (norm_nonneg _) hc)
  have l₂ : cutLoss χ (fun z => mask.factor (J a z)) ≤ 3 * (c * (Λ * B)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have each (j : Fin 6) : ‖cutFunction (cutDeriv j χ) fun z => mask.factor (J a z)‖ ^ 2 ≤
        (c * (Λ * B)) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (fib _ (jet.mem a ha) ((tsupport_cutDeriv j χ).trans hχ)).trans
        (mul_le_mul mask.factor_norm ?_ (norm_nonneg _) hc)
      exact (hB a rfl ha.2).norm_cutFunction_le ((tsupport_cutDeriv j χ).trans hχQ)
        (zero_le_one.trans hΛ) (cut.slope j)
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    nlinarith [sq_nonneg (c * (Λ * B))]
  rw [stepConstant]
  linarith

/-- **The energy step for the two-tag column equation.** The external source has the derivative `b`,
which is `a` without the letter `i`. -/
theorem two_tag_step (inj : Function.Injective I) (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (mask : MaskStep I N K K' c)
    (he : IsUnitField Ce e) (ht : t ≤ 1) (openU : IsOpen U) (eq : ColumnEquation I N U κ ζ g w)
    (jet : LocalJet U (tagOrder m (t + 1)) J)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K' (energyValue I w z) = J 0 z)
    (jetG : LocalJet U S JG)
    (agreeG : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K (g z) = JG 0 z)
    (ha : (a : Multiset (Fin 6)) ∈ tagOrder m (t + 1)) {i : Fin 6} {b : List (Fin 6)}
    (perm : a.Perm (i :: b)) (hb : (b : Multiset (Fin 6)) ∈ S) (cut : StepCutoffs U Q Λ χ ψ)
    (hB : ∀ c, orderX c = orderX a → orderY c ≤ t + 1 → SquareBound Q B (J c)) :
    ∃ z : energyGraph 6 I, energyValue I z = cutFunction χ (fun x => mask.factor (J a x)) ∧
      ‖z‖ ≤ Real.sqrt 2 * ‖cutFunction ψ (JG b)‖ + stepConstant c Ce κ ζ a.length * (Λ * B) := by
  obtain ⟨O, openO, sub, one⟩ := cut.plateau
  exact two_tag_step_of_cost inj contractive mask he ht openU eq jet agree jetG agreeG ha
    (jetG.lower (Multiset.zero_le _) hb) cut hB fun _ _ openU' hU' le same =>
      .of_jet_moved cut.small openU' (jetG.mono le jetG.lower subset_rfl) perm hb hU' openO one sub
        same

/-- The energy step when the external source has the derivative `a`. -/
theorem two_tag_step_same (inj : Function.Injective I) (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (mask : MaskStep I N K K' c)
    (he : IsUnitField Ce e) (ht : t ≤ 1) (openU : IsOpen U) (eq : ColumnEquation I N U κ ζ g w)
    (jet : LocalJet U (tagOrder m (t + 1)) J)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K' (energyValue I w z) = J 0 z)
    (jetG : LocalJet U S JG)
    (agreeG : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K (g z) = JG 0 z)
    (ha : (a : Multiset (Fin 6)) ∈ tagOrder m (t + 1)) (haS : (a : Multiset (Fin 6)) ∈ S)
    (cut : StepCutoffs U Q Λ χ ψ)
    (hB : ∀ c, orderX c = orderX a → orderY c ≤ t + 1 → SquareBound Q B (J c)) :
    ∃ z : energyGraph 6 I, energyValue I z = cutFunction χ (fun x => mask.factor (J a x)) ∧
      ‖z‖ ≤ ‖cutFunction χ (JG a)‖ + stepConstant c Ce κ ζ a.length * (Λ * B) :=
  two_tag_step_of_cost inj contractive mask he ht openU eq jet agree jetG agreeG ha
    (jetG.lower (Multiset.zero_le _) haS) cut hB fun _ _ openU' hU' le same =>
      .of_jet contractive openU' (jetG.mono le jetG.lower subset_rfl) haS (cut.nested.trans hU')
        same

end Costs

end ThermalCrystals.Ground.LiftRegularity
