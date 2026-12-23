module

public import ThermalCrystals.Ground.TwoTagEnergyStep
public import ThermalCrystals.Ground.AnnularCutoffs

/-! # One more derivative for the two-tag column

The energy step gives every derivative of the next order as a locally square-integrable function
(`two_tag_gain`), with one bound for all nested cutoffs.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section General

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U Q : Set (Euclid n)}

/-- Changing a weakly differentiable function almost everywhere preserves its weak derivative. -/
theorem HasWeakDerivative.congr_left {c : Multiset (Fin n)} {f f' g : Euclid n → H}
    (h : HasWeakDerivative U c f g)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → f' z = f z) :
    HasWeakDerivative U c f' g := by
  intro φ hφ
  rw [← h φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [same] with z hz
  by_cases hs : z ∈ tsupport (⇑(cutDerivs c φ))
  · rw [hz (hφ (tsupport_cutDerivs c φ hs))]
  · rw [image_eq_zero_of_notMem_tsupport hs, zero_smul, zero_smul]

/-- A locally square-integrable function is square integrable on compact sets. -/
theorem LocallyL2.exists_squareBound {f : Euclid n → H} (hf : LocallyL2 U f) (openU : IsOpen U)
    (compact : IsCompact Q) (sub : Q ⊆ U) : ∃ B, SquareBound Q B f := by
  obtain ⟨φ, hφ, -, W, -, inW, one⟩ := Cutoff.exists_plateau compact openU sub
  exact ⟨_, .of_cutFunction hf hφ compact.measurableSet (fun z hz => one z (inW hz)) le_rfl⟩

theorem finite_words (N : ℕ) : {c : Multiset (Fin n) | c.card ≤ N}.Finite := by
  have each (k : ℕ) : {c : Multiset (Fin n) | c.card = k}.Finite :=
    have : Finite {c : Multiset (Fin n) | c.card = k} := inferInstanceAs (Finite (Sym (Fin n) k))
    Set.toFinite _
  have : {c : Multiset (Fin n) | c.card ≤ N} = ⋃ k ∈ Finset.range (N + 1), {c | c.card = k} := by
    ext c
    simp
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => each k

/-- One bound for finitely many functions. -/
theorem exists_common_squareBound {ι : Type*} {s : Set ι} (finite : s.Finite)
    {f : ι → Euclid n → H} (h : ∀ c ∈ s, ∃ B, SquareBound Q B (f c)) :
    ∃ B, 0 ≤ B ∧ ∀ c ∈ s, SquareBound Q B (f c) := by
  choose! B hB using h
  refine ⟨∑ c ∈ finite.toFinset, |B c|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun c hc => ?_⟩
  refine (hB c hc).mono subset_rfl ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun c => |B c|) (fun _ _ => abs_nonneg _)
    (finite.mem_toFinset.mpr hc)

end General

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I : F →L[ℝ] H} {N K K' : H →L[ℝ] H} {c Ce κ ζ : ℝ} {m t : ℕ} {U : Set (Euclid 6)}
  {g : Euclid 6 → H} {w : energyGraph 6 I} {J JG : Multiset (Fin 6) → Euclid 6 → H}
      {S : Set (Multiset (Fin 6))}
  {e : Fin 3 → Multiset (Fin 6) → Euclid 6 → ℝ} {a b : Multiset (Fin 6)}

/-- Cutoffs for a qualitative energy step. -/
theorem exists_stepCutoffs (openU : IsOpen U) {χ : Cutoff 6} (hχ : tsupport (⇑χ) ⊆ U)
    (small : ∀ z, |χ z| ≤ 1) :
    ∃ (ψ : Cutoff 6) (Λ : ℝ), StepCutoffs U (tsupport (⇑ψ)) Λ χ ψ := by
  obtain ⟨ψ, hψ, range, O, openO, sub, one⟩ :=
    Cutoff.exists_plateau χ.hasCompactSupport openU hχ
  obtain ⟨M, hM⟩ := χ.exists_slope
  obtain ⟨M', hM'⟩ := ψ.exists_slope
  exact ⟨ψ, max 1 (max M M'), le_max_left _ _, small,
    fun z => abs_le.mpr ⟨by linarith [(range z).1], (range z).2⟩,
    fun i z => (hM i z).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun i z => (hM' i z).trans ((le_max_right _ _).trans (le_max_right _ _)),
    ⟨O, openO, sub, one⟩, hψ, subset_rfl⟩

variable (c Ce κ ζ) in
/-- The constant for the next derivative of a word of `n` letters. -/
def gainConstant (n : ℕ) : ℝ := 2 * |stepConstant c Ce κ ζ n| + 2 + 3 * |c|

/-- **One more derivative.** Every derivative of the masked column along one more letter exists
locally, and it is bounded by the derivatives with the successor mask of the same order in the first
tag, at the cost of one slope, and by the source with one letter fewer. -/
theorem two_tag_gain (inj : Function.Injective I) (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (mask : MaskStep I N K K' c)
    (he : IsUnitField Ce e) (ht : t ≤ 1) (openU : IsOpen U) (eq : ColumnEquation I N U κ ζ g w)
    (jet : LocalJet U (tagOrder m (t + 1)) J)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K' (energyValue I w z) = J 0 z)
    (jetG : LocalJet U S JG)
    (agreeG : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → K (g z) = JG 0 z)
    (ha : a ∈ tagOrder m (t + 1)) {i : Fin 6} (split : a = i ::ₘ b) (hb : b ∈ S) (j : Fin 6) :
    ∃ v : Euclid 6 → H, LocallyL2 U v ∧
      HasWeakDerivative U (j ::ₘ a) (fun z => K (energyValue I w z)) v ∧
      ∀ {Q : Set (Euclid 6)} {Λ B B' : ℝ} {χ ψ : Cutoff 6}, StepCutoffs U Q Λ χ ψ →
        (∀ c, orderX c = orderX a → orderY c ≤ t + 1 → SquareBound Q B (J c)) →
        SquareBound Q B' (JG b) →
        ‖cutFunction χ v‖ ≤ gainConstant c Ce κ ζ a.card * (Λ * B + B') := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep a
  obtain ⟨b, rfl⟩ := Quot.exists_rep b
  change (a : Multiset (Fin 6)) ∈ _ at ha
  change (b : Multiset (Fin 6)) ∈ _ at hb
  have perm : a.Perm (i :: b) := Multiset.coe_eq_coe.mp split
  have step {Q : Set (Euclid 6)} {Λ B : ℝ} {χ ψ : Cutoff 6} (cut : StepCutoffs U Q Λ χ ψ)
      (hB : ∀ c, orderX c = orderX a → orderY c ≤ t + 1 → SquareBound Q B (J c)) :=
    two_tag_step inj contractive mask he ht openU eq jet agree jetG agreeG ha perm hb cut hB
  have jetK := jet.fibre mask.factor
  have hKa : LocallyL2 U fun z => mask.factor (J a z) := jetK.mem a ha
  have energy (χ : Cutoff 6) (hχ : tsupport (⇑χ) ⊆ U) :
      ∃ z : energyGraph 6 I, energyValue I z = cutFunction χ fun z => mask.factor (J a z) := by
    obtain ⟨φ, hφ, range, O, -, sub, one⟩ :=
      Cutoff.exists_plateau χ.hasCompactSupport openU hχ
    obtain ⟨ψ, Λ, cut⟩ := exists_stepCutoffs openU hφ
      fun z => abs_le.mpr ⟨by linarith [(range z).1], (range z).2⟩
    have words : {c : Multiset (Fin 6) | c ∈ tagOrder m (t + 1)}.Finite :=
      (finite_words (m + (t + 1))).subset fun c hc => by
        have := orderX_add_orderY c
        have := hc.1
        have := hc.2
        change c.card ≤ _
        omega
    obtain ⟨B, -, hB⟩ := exists_common_squareBound words fun c hc =>
      (jet.mem c hc).exists_squareBound openU ψ.hasCompactSupport cut.inside
    obtain ⟨z, hz, -⟩ := step cut fun c hc hc' => hB c ⟨hc.trans_le ha.1, hc'⟩
    refine ⟨cutEnergy I χ z, ?_⟩
    rw [cutEnergy_value, hz]
    apply Lp.ext
    filter_upwards [cutColumn_ae χ (cutFunction φ fun z => mask.factor (J a z)),
      cutFunction_ae hKa hφ, cutFunction_ae hKa hχ] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    by_cases hz : z ∈ tsupport (⇑χ)
    · rw [one z (sub hz), one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_smul]
  obtain ⟨v, hv, weak⟩ := jetK.next_of_energy openU ha energy j
  refine ⟨v, hv, ((jetK.weak a ha).cons weak).congr_left ?_, fun {Q Λ B B' χ ψ} cut hB hB' => ?_⟩
  · filter_upwards [agree] with z h hz
    rw [mask.split, h hz]
  obtain ⟨z, hz, bound⟩ := step cut hB
  have hB₀ := (hB a rfl ha.2).1
  have hΛ := cut.slope_one
  have hc := mask.nonneg
  have hχ := cut.nested.trans cut.inside
  have hχQ := cut.nested.trans cut.region
  have source : ‖cutFunction ψ (JG b)‖ ≤ B' := by
    simpa using hB'.norm_cutFunction_le cut.region zero_le_one cut.small'
  have loss : cutLoss χ (fun z => mask.factor (J a z)) ≤ 3 * (c * (Λ * B)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have each (j : Fin 6) : ‖cutFunction (cutDeriv j χ) fun z => mask.factor (J a z)‖ ^ 2 ≤
        (c * (Λ * B)) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have fib := norm_cutFunction_le_mul hKa (jet.mem a ha) ((tsupport_cutDeriv j χ).trans hχ)
        (c := c) (.of_forall fun z _ => mask.factor.le_of_opNorm_le mask.factor_norm _)
      refine fib.trans (mul_le_mul_of_nonneg_left ?_ hc)
      exact (hB a rfl ha.2).norm_cutFunction_le ((tsupport_cutDeriv j χ).trans hχQ)
        (zero_le_one.trans hΛ) (cut.slope j)
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    nlinarith [sq_nonneg (c * (Λ * B))]
  have next := LocalJet.next_norm_le (I := I) hKa hv weak hχ hz
  have root : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have root' : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have root₀ := Real.sqrt_nonneg 2
  have base : 0 ≤ Λ * B := mul_nonneg (zero_le_one.trans hΛ) hB₀
  have hB'₀ := hB'.1
  set A := stepConstant c Ce κ ζ a.length with hA
  have e₁ : Real.sqrt 2 * (Real.sqrt 2 * ‖cutFunction ψ (JG b)‖) ≤ 2 * B' := by
    rw [← mul_assoc, root]
    exact mul_le_mul_of_nonneg_left source (by norm_num)
  have e₂ : Real.sqrt 2 * (A * (Λ * B)) ≤ 2 * |A| * (Λ * B) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ base
    exact (mul_le_mul_of_nonneg_left (le_abs_self A) root₀).trans
      (mul_le_mul_of_nonneg_right root' (abs_nonneg A))
  have e₃ : Real.sqrt 2 * ‖z‖ ≤ 2 * B' + 2 * |A| * (Λ * B) := by
    refine (mul_le_mul_of_nonneg_left bound root₀).trans ?_
    rw [mul_add]
    exact add_le_add e₁ e₂
  have len : Multiset.card (Quot.mk _ a : Multiset (Fin 6)) = a.length := rfl
  rw [gainConstant, len, ← hA, abs_of_nonneg hc]
  have := mul_nonneg (abs_nonneg A) hB'₀
  have := mul_nonneg hc hB'₀
  nlinarith

end ThermalCrystals.Ground.LiftRegularity
