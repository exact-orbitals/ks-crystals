module

public import ThermalCrystals.Ground.RegularPotentialTail

/-! # Hardy's inequality for the angular tails on a ball

A tail of degree `d` with square-integrable derivatives of order `J` in the first tag, on a ball
that meets the axis, vanishes on the axis to the order `min J (d + 1)` (`exists_tail_order`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

/-- A cutoff that is a product of a function of `‖x‖` and a function of `y`. -/
theorem exists_product_cutoff {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) (hρ : ρ₀ < ρ₁)
    (hσ : σ₀ < σ₁) : ∃ (χ : Cutoff 6) (η : ℝ → ℝ) (θ : Phys → ℝ), Measurable η ∧ Measurable θ ∧
      (∀ y, |θ y| ≤ 1) ∧ (∀ z, χ z = η ‖tagX z‖ * θ (tagY z)) ∧ (∀ z ∈ tagBall ρ₀ σ₀, χ z = 1) ∧
      tsupport (⇑χ) ⊆ tagBall ρ₁ σ₁ := by
  obtain ⟨ρ, h₀, h₁⟩ := exists_between hρ
  obtain ⟨σ, k₀, k₁⟩ := exists_between hσ
  let η (a b r : ℝ) : ℝ := Real.smoothTransition ((b ^ 2 - r ^ 2) / (b ^ 2 - a ^ 2))
  have pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have one {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : 0 ≤ r) (le : r ≤ a) : η a b r = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div (pos ha hab)]
    nlinarith
  have zero {a b r : ℝ} (ha : 0 < a) (hab : a < b) (le : b ≤ r) : η a b r = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (pos ha hab).le
  have smooth (a b : ℝ) (L : Euclid 6 →L[ℝ] Phys) : ContDiff ℝ ∞ fun z => η a b ‖L z‖ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp L.contDiff)).div_const _)
  have cont (a b : ℝ) : Continuous (η a b) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  set K : Set (Euclid 6) := {z | ‖tagX z‖ ≤ ρ ∧ ‖tagY z‖ ≤ σ}
  have closed : IsClosed K := (isClosed_le tagX.continuous.norm continuous_const).inter
    (isClosed_le tagY.continuous.norm continuous_const)
  have compact : IsCompact K := by
    have box : IsCompact (jointTagCoords ⁻¹' (closedBall (0 : Phys) ρ ×ˢ closedBall (0 : Phys)
        σ)) :=
      jointTagCoords.toHomeomorph.isCompact_preimage.mpr
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    exact box.of_isClosed_subset closed fun z hz =>
      ⟨mem_closedBall_zero_iff.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩
  have supp : tsupport (fun z : Euclid 6 => η ρ₀ ρ ‖tagX z‖ * η σ₀ σ ‖tagY z‖) ⊆ K := by
    refine closure_minimal (fun z hz => ?_) closed
    refine ⟨?_, ?_⟩ <;> by_contra h <;> refine hz ?_
    · change _ * _ = (0:ℝ)
      rw [zero hρ₀ h₀ (not_le.mp h).le, zero_mul]
    · change _ * _ = (0:ℝ)
      rw [zero hσ₀ k₀ (not_le.mp h).le, mul_zero]
  refine ⟨⟨_, (smooth ρ₀ ρ tagX).mul (smooth σ₀ σ tagY), compact.of_isClosed_subset
    (isClosed_tsupport _) supp, fun _ _ => trivial⟩, η ρ₀ ρ, fun y => η σ₀ σ ‖y‖,
    (cont _ _).measurable, ((cont _ _).comp continuous_norm).measurable, fun y => ?_, fun z => rfl,
    fun z hz => ?_, supp.trans fun z hz => ⟨hz.1.trans_lt h₁, hz.2.trans_lt k₁⟩⟩
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · change η ρ₀ ρ ‖tagX z‖ * η σ₀ σ ‖tagY z‖ = 1
    rw [one hρ₀ h₀ (norm_nonneg _) hz.1.le, one hσ₀ k₀ (norm_nonneg _) hz.2.le, one_mul]

/-- The derivatives of a cutoff up to a given order are bounded. -/
theorem Cutoff.exists_bound {n : ℕ} (φ : Cutoff n) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c : Multiset (Fin n), c.card ≤ N → ∀ z, |cutDerivs c φ z| ≤ M := by
  choose M hM using fun c : Multiset (Fin n) =>
    (cutDerivs c φ).continuous.bounded_above_of_compact_support (cutDerivs c φ).hasCompactSupport
  refine ⟨∑ c ∈ (finite_words (n := n) N).toFinset, |M c|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun c hc z => ?_⟩
  exact ((hM c z).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun c => |M c|)
    (fun _ _ => abs_nonneg _) ((finite_words N).mem_toFinset.mpr hc))

/-- A word is a word of the first tag followed by a word of the second. -/
theorem exists_split {p s : ℕ} {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p s) :
    ∃ a b, c = a + b ∧ a ∈ tagOrder p 0 ∧ b ∈ tagOrder 0 s := by
  induction c using Multiset.induction_on generalizing p s with
  | empty => exact ⟨0, 0, rfl, zero_mem_tagOrder _ _, zero_mem_tagOrder _ _⟩
  | cons i c ih =>
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
    · obtain ⟨h₁, h₂⟩ := hc
      rw [orderX_cons_letterX] at h₁
      rw [orderY_cons_letterX] at h₂
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h₁)
      rw [zero_add] at h₁ ⊢
      obtain ⟨a, b, rfl, ha, hb⟩ := ih (p := p) (s := s) ⟨Nat.le_of_succ_le_succ h₁, h₂⟩
      refine ⟨letterX k ::ₘ a, b, (Multiset.cons_add _ _ _).symm, ⟨?_, ?_⟩, hb⟩
      · rw [orderX_cons_letterX]; exact Nat.succ_le_succ ha.1
      · rw [orderY_cons_letterX]; exact ha.2
    · obtain ⟨h₁, h₂⟩ := hc
      rw [orderX_cons_letterY] at h₁
      rw [orderY_cons_letterY] at h₂
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) h₂)
      rw [zero_add] at h₂ ⊢
      obtain ⟨a, b, rfl, ha, hb⟩ := ih (p := p) (s := s) ⟨h₁, Nat.le_of_succ_le_succ h₂⟩
      refine ⟨a, letterY k ::ₘ b, (Multiset.add_cons _ _ _).symm, ha, ⟨?_, ?_⟩⟩
      · rw [orderX_cons_letterY]; exact hb.1
      · rw [orderY_cons_letterY]; exact Nat.succ_le_succ hb.2

private theorem ae_multisetSum {n : ℕ} {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Multiset ι) (u : ι → Column n V) : ∀ᵐ z ∂(volume : Measure (Euclid n)),
      (s.map u).sum z = (s.map fun i => u i z).sum := by
  induction s using Multiset.induction_on with
  | empty => exact .of_forall fun z => by simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    filter_upwards [ih, Lp.coeFn_add (u i) (s.map u).sum] with z h₁ h₂
    rw [h₂, Pi.add_apply, h₁]

private theorem sum_antidiagonal {ι V : Type*} [AddCommGroup V] [Module ℝ V] {δ : Multiset ι → ℝ}
    (one : δ 0 = 1) (zero : ∀ i c, δ (i ::ₘ c) = 0) (a : Multiset ι) (J : Multiset ι → V) :
    (a.antidiagonal.map fun p => δ p.1 • J p.2).sum = J a := by
  induction a using Multiset.induction_on generalizing J with
  | empty => simp [one]
  | cons i a ih =>
    rw [Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Multiset.map_map]
    have second : (a.antidiagonal.map ((fun p : Multiset ι × Multiset ι => δ p.1 • J p.2) ∘
        Prod.map (Multiset.cons i) id)).sum = 0 := by
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨p, -, rfl⟩ := Multiset.mem_map.mp hx
      exact (congrArg (· • J p.2) (zero i p.1)).trans (zero_smul _ _)
    have first := ih fun c => J (i ::ₘ c)
    refine (congrArg₂ (· + ·) first second).trans (add_zero _) |>.symm ▸ ?_
    rfl

/-- The Leibniz family where the cutoff is one. -/
theorem cutFamily_value {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {U O : Set (Euclid n)} {S : Set (Multiset (Fin n))}
    {J : Multiset (Fin n) → Euclid n → V} (jet : LocalJet U S J) {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) (openO : IsOpen O) (one : ∀ z ∈ O, φ z = 1) {a : Multiset (Fin n)}
    (ha : a ∈ S) : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ O → LocalJet.cutFamily φ J a z =
        J a z := by
  have flat (c : Multiset (Fin n)) (i : Fin n) : ∀ z ∈ O, cutDerivs (i ::ₘ c) φ z = 0 := by
    have const {ψ : Cutoff n} {r : ℝ} (h : ∀ z ∈ O, ψ z = r) (i : Fin n) :
        ∀ z ∈ O, cutDeriv i ψ z = 0 := fun z hz => by
      have : ⇑ψ =ᶠ[𝓝 z] fun _ => r := by
        filter_upwards [openO.mem_nhds hz] with w hw using h w hw
      rw [cutDeriv_apply, this.fderiv_eq, fderiv_fun_const]
      rfl
    induction c using Multiset.induction_on generalizing i with
    | empty => rw [cutDerivs_cons, cutDerivs_zero]; exact const one i
    | cons k c ih => rw [cutDerivs_cons]; exact const (ih k) i
  have terms : ∀ᵐ z ∂(volume : Measure (Euclid n)), ∀ p ∈ a.antidiagonal.toFinset,
      cutFunction (cutDerivs p.1 φ) (J p.2) z = cutDerivs p.1 φ z • J p.2 z := by
    refine (Finset.eventually_all _).mpr fun p hp => ?_
    have le : p.2 ≤ a := Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hp) ▸
      Multiset.le_add_left _ _
    exact cutFunction_ae (jet.mem _ (jet.lower le ha)) ((tsupport_cutDerivs _ φ).trans hφ)
  filter_upwards [ae_multisetSum a.antidiagonal fun p => cutFunction (cutDerivs p.1 φ) (J p.2),
    terms] with z h₁ h₂ hz
  rw [LocalJet.cutFamily, h₁, Multiset.map_congr rfl fun p hp => h₂ p (Multiset.mem_toFinset.mpr
      hp)]
  exact sum_antidiagonal (δ := fun c => cutDerivs c φ z) (by rw [cutDerivs_zero]; exact one z hz)
    (fun i c => flat c i z hz) a fun c => J c z

/-- A word in the first tag and a word in the second. -/
theorem add_mem_tagOrder {p s : ℕ} {a b : Multiset (Fin 6)} (ha : a ∈ tagOrder p 0)
    (hb : b ∈ tagOrder 0 s) : a + b ∈ tagOrder p s := by
  refine ⟨?_, ?_⟩
  · rw [orderX_add, Nat.le_zero.mp hb.1, add_zero]
    exact ha.1
  · rw [orderY_add, Nat.le_zero.mp ha.2, zero_add]
    exact hb.2

/-- The jet in the first tag of a derivative in the second. -/
theorem LocalJet.add_second {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {U : Set (Euclid 6)} {p s : ℕ} {J : Multiset (Fin 6) → Euclid 6 → V}
    (jet : LocalJet U (tagOrder p s) J) {b : Multiset (Fin 6)} (hb : b ∈ tagOrder 0 s) :
    LocalJet U (tagOrder p 0) fun c => J (c + b) :=
  .of_step (isLowerSet_tagOrder p 0) (fun c hc => jet.mem _ (add_mem_tagOrder hc hb))
    fun i c hc => by
      have := add_mem_tagOrder hc hb
      rw [Multiset.cons_add] at this ⊢
      exact jet.step this

theorem norm_cutFamily_le {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {U : Set (Euclid n)} {J : Multiset (Fin n) → Euclid n → V} {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) {a : Multiset (Fin n)} {M B : ℝ} (hM : 0 ≤ M)
    (small : ∀ c ≤ a, ∀ z, |cutDerivs c φ z| ≤ M) (bound : ∀ c ≤ a, SquareBound U B (J c)) :
    ‖LocalJet.cutFamily φ J a‖ ≤ 2 ^ a.card * (M * B) := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (M * B) fun x hx => ?_).trans_eq ?_
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    have eq := Multiset.mem_antidiagonal.mp hp
    exact (bound p.2 (eq ▸ Multiset.le_add_left _ _)).norm_cutFunction_le
      ((tsupport_cutDerivs _ φ).trans hφ) hM (small p.1 (eq ▸ Multiset.le_add_right _ _))
  · rw [Multiset.card_map, Multiset.card_antidiagonal, nsmul_eq_mul]
    push_cast
    rfl

/-- **Hardy's inequality for a tail.** -/
theorem exists_tail_order.{u} (d J s : ℕ) {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hσ₀ : 0 < σ₀) (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁) (hρ₁ : ρ₁ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {j : Multiset (Fin 6) → Euclid 6 → H} {B : ℝ},
      LocalJet (tagBall ρ₁ σ₁) (tagOrder J s) j →
      (∀ c ∈ tagOrder J s, SquareBound (tagBall ρ₁ σ₁) B (j c)) →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ →
        regionTail (tagBall ρ₁ σ₁) d (j 0) z = j 0 z) →
      Weighted ρ₀ σ₀ (min J (d + 1) : ℕ) J s (C * B) (j 0) := by
  obtain ⟨χ, η, θ, hη, hθ, hθ₁, product, one, supp⟩ := exists_product_cutoff hρ₀ hσ₀ hρ hσ
  set L := min J (d + 1) with hL
  obtain ⟨M, hM, small⟩ := χ.exists_bound L
  obtain ⟨K, hK, hardy⟩ := twoTagTail_hardy.{u} d L (min_le_right _ _)
  refine ⟨K * (2 ^ L * M) + 1, by positivity, ?_⟩
  intro H _ _ _ _ j B jet bound tail
  have openU := isOpen_tagBall ρ₁ σ₁
  have mU := openU.measurableSet
  have hU := tagProduct_tagBall ρ₁ σ₁
  have hB := (bound 0 (zero_mem_tagOrder _ _)).1
  have sub : punctured ρ₀ σ₀ ⊆ tagBall ρ₁ σ₁ :=
    inter_subset_left.trans (tagBall_mono hρ.le hσ.le)
  -- the derivatives in the second tag are tails
  have fixed (b : Multiset (Fin 6)) (hb : b ∈ tagOrder 0 s) :
      ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ →
        regionTail (tagBall ρ₁ σ₁) d (j b) z = j b z := by
    have up {c : Multiset (Fin 6)} (hc : c ∈ tagOrder 0 s) : c ∈ tagOrder J s :=
      tagOrder_mono J.zero_le le_rfl hc
    induction b using Multiset.induction_on with
    | empty => exact tail
    | cons i b ih =>
      have hb' := isLowerSet_tagOrder 0 s (Multiset.le_cons_self b i) hb
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
      · have := hb.1
        rw [orderX_cons_letterX] at this
        omega
      · have step := jet.step (up hb)
        have weak := (step.tail_second (d := d) (tagExhausted_tagBall ρ₁ σ₁) openU
          (bound _ (up hb')) (bound _ (up hb))).congr_left
          ((ih hb').mono fun z h hz => (h hz).symm)
        exact weak.unique openU (Lp.locallyL2 _) (jet.mem _ (up hb)) step
  refine ⟨j, jet.mono sub (isLowerSet_tagOrder J s) subset_rfl, rfl, fun c hc => ?_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := exists_split hc
  have oX : orderX (a + b) = orderX a := by rw [orderX_add, Nat.le_zero.mp hb.1, add_zero]
  have hB' := (bound _ hc).mono sub le_rfl
  by_cases high : orderX a ≤ L
  swap
  · -- the top derivative
    have flat : SquareBound (punctured ρ₀ σ₀) B fun z => ‖tagX z‖ ^ (0 : ℤ) • j (a + b) z := by
      simpa only [zpow_zero, one_smul] using hB'
    have := flat.weaken (hρ.le.trans hρ₁) (l := (orderX (a + b) : ℤ) - (L : ℕ)) (by omega)
    exact this.mono subset_rfl (by
      have : 0 ≤ K * (2 ^ L * M) * B := by positivity
      linarith)
  have mem {c : Multiset (Fin 6)} (h : c ∈ tagOrder L 0) : c + b ∈ tagOrder J s :=
    add_mem_tagOrder (tagOrder_mono (min_le_left _ _) le_rfl h) hb
  have shifted : LocalJet (tagBall ρ₁ σ₁) (tagOrder L 0) fun c => j (c + b) :=
    (jet.add_second hb).mono subset_rfl (isLowerSet_tagOrder L 0)
      (tagOrder_mono (min_le_left _ _) le_rfl)
  have card {c : Multiset (Fin 6)} (h : c ∈ tagOrder L 0) : c.card ≤ L := by
    rw [← orderX_add_orderY]
    exact add_le_add h.1 h.2
  have zeroMem := zero_mem_tagOrder L 0
  have start : LocalJet.cutFamily χ (fun c => j (c + b)) 0 = cutFunction χ (j b) := by
    rw [(shifted.hasDerivativesBelow_cutFamily supp zeroMem).zero, zero_add]
  have isTail : twoTagTail d (LocalJet.cutFamily χ (fun c => j (c + b)) 0) =
      LocalJet.cutFamily χ (fun c => j (c + b)) 0 := by
    rw [start]
    have hjb := bound b (tagOrder_mono J.zero_le le_rfl hb)
    have key := twoTagTail_product (d := d) hη hθ hθ₁ (u := columnOn (tagBall ρ₁ σ₁) (j b))
      (v := cutFunction χ (j b)) (by
        filter_upwards [cutFunction_ae (hjb.locallyL2 mU) supp, columnOn_ae hjb mU] with z h₁ h₂
        rw [h₁, h₂, ← product]
        by_cases hz : z ∈ tagBall ρ₁ σ₁
        · rw [indicator_of_mem hz]
        · rw [image_eq_zero_of_notMem_tsupport fun h => hz (supp h), zero_smul, zero_smul])
    refine Lp.ext ?_
    filter_upwards [key, cutFunction_ae (hjb.locallyL2 mU) supp, fixed b hb] with z h₁ h₂ h₃
    rw [h₁, h₂, ← product]
    by_cases hz : z ∈ tagBall ρ₁ σ₁
    · exact congrArg _ (h₃ hz)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (supp h), zero_smul, zero_smul]
  have ha' : a ∈ tagOrder L 0 := ⟨high, ha.2⟩
  obtain ⟨v, hv, eq⟩ := hardy (LocalJet.cutFamily χ fun c => j (c + b)) (2 ^ L * (M * B)) isTail
    (fun i c hc => (shifted.hasDerivativesBelow_cutFamily supp hc).step _ _ le_rfl)
    (fun c hc => (norm_cutFamily_le supp hM (fun e he => small e ((Multiset.card_le_card he).trans
      (card hc))) fun e he => bound _ (mem (isLowerSet_tagOrder L 0 he hc))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card hc))
          (mul_nonneg hM hB))) a ha'
  have value := cutFamily_value shifted supp (isOpen_tagBall ρ₀ σ₀) one ha'
  refine ((Lp.squareBound (U := punctured ρ₀ σ₀) v).mono subset_rfl (hv.trans ?_)).congr ?_
  · have : K * (2 ^ L * (M * B)) = K * (2 ^ L * M) * B := by ring
    linarith
  filter_upwards [ae_restrict_of_ae eq, ae_restrict_of_ae value,
    ae_restrict_mem (isOpen_punctured ρ₀ σ₀).measurableSet] with z h₁ h₂ hz
  have pos := norm_tagX_pos hz
  rw [← h₂ hz.1, h₁, smul_smul, oX, ← zpow_natCast, ← zpow_add₀ pos.ne',
    show ((orderX a : ℤ) - (L : ℕ)) + ((L - orderX a : ℕ) : ℤ) = 0 by omega, zpow_zero, one_smul]

end ThermalCrystals.Ground.LiftRegularity
