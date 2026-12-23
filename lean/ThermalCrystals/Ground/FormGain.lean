module

public import ThermalCrystals.Ground.TailClass
public import ThermalCrystals.Ground.TailGain

/-!
# Derivatives with values in the form space

The energy step bounds the derivatives of the masked column in the energy norm. So the same
derivatives exist with values in the form space, one order below the gain with values in the
spectator space.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A weak derivative can be read after an injective map. -/
theorem HasWeakDerivative.of_injective {n : ℕ} {U : Set (Euclid n)} {c : Multiset (Fin n)}
    {f g : Euclid n → F} {I : F →L[ℝ] H} (inj : Function.Injective I) (hf : LocallyL2 U f)
    (hg : LocallyL2 U g) (h : HasWeakDerivative U c (fun z => I (f z)) fun z => I (g z)) :
    HasWeakDerivative U c f g := by
  intro φ hφ
  have hc := (tsupport_cutDerivs c φ).trans hφ
  have read {ψ : Cutoff n} {u : Euclid n → F} (hu : Integrable (fun z => ψ z • u z) volume) :
      ∫ z, ψ z • I (u z) = I (∫ z, ψ z • u z) := by
    rw [← I.integral_comp_comm hu]
    exact integral_congr_ae (.of_forall fun z => (map_smul I _ _).symm)
  refine inj ?_
  rw [← read (hf.integrable hc), h φ hφ, map_smul, ← read (hg.integrable hφ)]

theorem HasWeakDerivative.congr_right {n : ℕ} {U : Set (Euclid n)} {c : Multiset (Fin n)}
    {f g g' : Euclid n → H} (h : HasWeakDerivative U c f g)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → g' z = g z) :
    HasWeakDerivative U c f g' := by
  intro φ hφ
  rw [h φ hφ]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [same] with z hz
  by_cases hs : z ∈ tsupport (⇑φ)
  · rw [hz (hφ hs)]
  · rw [image_eq_zero_of_notMem_tsupport hs, zero_smul, zero_smul]

/-- The columns of finite energy given by the energy step, as a jet with values in the form space.
-/
private theorem form_jet {I : F →L[ℝ] H} (inj : Function.Injective I) {U : Set (Euclid 6)}
    {S : Set (Multiset (Fin 6))} {J : Multiset (Fin 6) → Euclid 6 → H} (jet : LocalJet U S J)
    {B : ℝ} (energy : ∀ a ∈ S, ∃ z : energyGraph 6 I, ‖z‖ ≤ B ∧
      ∀ᵐ x ∂(volume : Measure (Euclid 6)), x ∈ U → energyValue I z x = J a x) :
    ∃ v : Euclid 6 → F, JetBound U S B v ∧ (0 ∈ S →
      ∀ᵐ x ∂(volume : Measure (Euclid 6)), x ∈ U → I (v x) = J 0 x) := by
  classical
  choose! z bound value using energy
  have read (a) (ha : a ∈ S) : ∀ᵐ x ∂(volume : Measure (Euclid 6)), x ∈ U →
      I (energyTransverse I (z a) x) = J a x := by
    filter_upwards [value a ha, I.coeFn_compLpL (energyTransverse I (z a))] with x h h' hx
    exact h'.symm.trans (h hx)
  refine ⟨energyTransverse I (z 0), ⟨fun a => energyTransverse I (z a), ?_, rfl, fun a ha => ?_⟩,
    read 0⟩
  · refine .of_step jet.lower (fun a _ => Lp.locallyL2 _) fun i b hb => ?_
    have hb' := jet.lower (Multiset.le_cons_self b i) hb
    refine .of_injective inj (Lp.locallyL2 _) (Lp.locallyL2 _) ?_
    exact ((jet.step hb).congr_left (read b hb')).congr_right (read _ hb)
  · exact (Lp.squareBound (energyTransverse I (z a))).mono subset_rfl
      ((WithLp.norm_fst_le _ (z a).val).trans (bound a ha))

/-- **The gain on a ball, with values in the form space.** -/
theorem exists_ball_form_gain.{u, v} (m t : ℕ) (ht : t ≤ 1) {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ : ρ₀ < ρ₁)
    (hσ : σ₀ < σ₁) (c κ ζ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {I : F →L[ℝ] H} {N K K' : H →L[ℝ] H} {g : Euclid 6 → H} {w : energyGraph 6 I}
      {S : Set (Multiset (Fin 6))} {B : ℝ}, Function.Injective I → (∀ f, ‖I f‖ ≤ ‖f‖) →
      MaskStep I N K K' c → ColumnEquation I N (tagBall ρ₁ σ₁) κ ζ g w → 0 ≤ B →
      JetBound (tagBall ρ₁ σ₁) (tagOrder m (t + 1)) B (fun z => K' (energyValue I w z)) →
      JetBound (tagBall ρ₁ σ₁) S B (fun z => K (g z)) →
      (∀ a ∈ tagOrder m (t + 1), a ∈ S ∨ ∃ i b, a = i ::ₘ b ∧ b ∈ S) →
      ∃ v : Euclid 6 → F, JetBound (tagBall ρ₀ σ₀) (tagOrder m (t + 1)) (C * B) v ∧
        ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₀ σ₀ → I (v z) = K (energyValue I w z) := by
  obtain ⟨Ce, e, he⟩ := exists_unitField
  obtain ⟨Λ, χ, ψ, cut, one⟩ := exists_ball_cutoffs hρ hσ
  have hΛ := cut.slope_one
  refine ⟨2 + (∑ n ∈ Finset.range (m + t + 2), |stepConstant c Ce κ ζ n|) * Λ, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ I N K K' g w S B inj contractive mask eq hB h hG words
  obtain ⟨J, jet, start, bound⟩ := h
  obtain ⟨JG, jetG, startG, boundG⟩ := hG
  have agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ →
      K' (energyValue I w z) = J 0 z := .of_forall fun z _ => (congrFun start z).symm
  have agreeG : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ₁ σ₁ → K (g z) = JG 0 z :=
    .of_forall fun z _ => (congrFun startG z).symm
  have sub := tagBall_mono hρ.le hσ.le
  have lower := isLowerSet_tagOrder m (t + 1)
  have jetK := (jet.fibre mask.factor).mono sub lower subset_rfl
  have value (a) (ha : a ∈ tagOrder m (t + 1)) {z : energyGraph 6 I}
      (hz : energyValue I z = cutFunction χ fun x => mask.factor (J a x)) :
      ∀ᵐ x ∂(volume : Measure (Euclid 6)), x ∈ tagBall ρ₀ σ₀ →
        energyValue I z x = mask.factor (J a x) := by
    rw [hz]
    filter_upwards [cutFunction_ae ((jet.mem a ha).fibre mask.factor)
      (cut.nested.trans cut.inside)] with x h hx
    rw [h, one x hx, one_smul]
  have constant (a) (ha : a ∈ tagOrder m (t + 1)) :
      stepConstant c Ce κ ζ a.card * (Λ * B) ≤
        (∑ n ∈ Finset.range (m + t + 2), |stepConstant c Ce κ ζ n|) * Λ * B := by
    have card : a.card ∈ Finset.range (m + t + 2) := by
      rw [Finset.mem_range, ← orderX_add_orderY]
      have := ha.1
      have := ha.2
      omega
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun n => |stepConstant c Ce κ ζ n|) (fun _ _ => abs_nonneg _) card)) (by positivity)
  have energy (a) (ha : a ∈ tagOrder m (t + 1)) : ∃ z : energyGraph 6 I,
      ‖z‖ ≤ (2 + (∑ n ∈ Finset.range (m + t + 2), |stepConstant c Ce κ ζ n|) * Λ) * B ∧
      ∀ᵐ x ∂(volume : Measure (Euclid 6)), x ∈ tagBall ρ₀ σ₀ →
        energyValue I z x = mask.factor (J a x) := by
    have all (b) (hb : orderX b = orderX a) (hb' : orderY b ≤ t + 1) :
        SquareBound (tagBall ρ₁ σ₁) B (J b) := bound b ⟨hb.trans_le ha.1, hb'⟩
    have small {φ : Cutoff 6} (hφ : tsupport (⇑φ) ⊆ tagBall ρ₁ σ₁) (le : ∀ z, |φ z| ≤ 1) {b}
        (hb : b ∈ S) : ‖cutFunction φ (JG b)‖ ≤ B := by
      simpa using (boundG b hb).norm_cutFunction_le hφ zero_le_one le
    have root : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    obtain ⟨l, rfl⟩ := Quot.exists_rep a
    have last := constant _ ha
    rcases words _ ha with mem | ⟨i, b, split, hb⟩
    · obtain ⟨z, hz, le⟩ := two_tag_step_same inj contractive mask he ht (isOpen_tagBall ρ₁ σ₁) eq
        jet agree jetG agreeG (a := l) ha mem cut all
      refine ⟨z, le.trans ?_, value _ ha hz⟩
      have := small (cut.nested.trans cut.inside) cut.small mem
      change _ + stepConstant c Ce κ ζ (Multiset.card (l : Multiset (Fin 6))) * _ ≤ _
      refine (add_le_add this last).trans ?_
      linarith
    · obtain ⟨b, rfl⟩ := Quot.exists_rep b
      obtain ⟨z, hz, le⟩ := two_tag_step inj contractive mask he ht (isOpen_tagBall ρ₁ σ₁) eq
        jet agree jetG agreeG (a := l) ha (Multiset.coe_eq_coe.mp split) hb cut all
      refine ⟨z, le.trans ?_, value _ ha hz⟩
      have := mul_le_mul root (small cut.inside cut.small' hb) (norm_nonneg _) zero_le_two
      change _ + stepConstant c Ce κ ζ (Multiset.card (l : Multiset (Fin 6))) * _ ≤ _
      refine (add_le_add this last).trans ?_
      linarith
  obtain ⟨v, hv, read⟩ := form_jet inj jetK energy
  refine ⟨v, hv, ?_⟩
  filter_upwards [read (zero_mem_tagOrder m (t + 1)), agree] with z h h' hz
  rw [h hz, mask.split, h' (sub hz)]

/-- The derivatives of `f` given by one energy step: `p + 1` in the first tag and two in the second,
`p` in the first and three in the second, and `p` and two with values in the form space. -/
structure EnergyJets {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (I : F →L[ℝ] H)
    (U : Set (Euclid 6)) (p : ℕ) (B : ℝ) (f : Euclid 6 → H) : Prop where
  first : JetBound U (tagOrder (p + 1) 2) B f
  second : JetBound U (tagOrder p 3) B f
  form : ∃ v : Euclid 6 → F, JetBound U (tagOrder p 2) B v ∧
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → I (v z) = f z

theorem EnergyJets.mono {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : F →L[ℝ] H} {U U' : Set (Euclid 6)} {p : ℕ} {B B' : ℝ} {f : Euclid 6 → H}
    (h : EnergyJets I U p B f) (sub : U' ⊆ U) (le : B ≤ B') : EnergyJets I U' p B' f where
  first := h.first.mono sub (isLowerSet_tagOrder _ _) subset_rfl le
  second := h.second.mono sub (isLowerSet_tagOrder _ _) subset_rfl le
  form := by
    obtain ⟨v, hv, same⟩ := h.form
    exact ⟨v, hv.mono sub (isLowerSet_tagOrder _ _) subset_rfl le, same.mono fun z h hz => h (sub hz)⟩

theorem EnergyJets.congr {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : F →L[ℝ] H} {U : Set (Euclid 6)} {p : ℕ} {B : ℝ} {f g : Euclid 6 → H}
    (h : EnergyJets I U p B f) (openU : IsOpen U)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → g z = f z) : EnergyJets I U p B g where
  first := h.first.congr (zero_mem_tagOrder _ _) openU same
  second := h.second.congr (zero_mem_tagOrder _ _) openU same
  form := by
    obtain ⟨v, hv, value⟩ := h.form
    refine ⟨v, hv, ?_⟩
    filter_upwards [value, same] with z h₁ h₂ hz
    rw [h₁ hz, h₂ hz]

/-- **One energy step on a ball.** If the column under the next mask has `p + 1` derivatives in
the first tag and two in the second, and the source has `p` and two, then the masked column has
one derivative more in either tag, and the derivatives of the given orders exist with values in
the form space. -/
theorem exists_ball_step.{u, v} (p : ℕ) {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁)
    (c κ ζ : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {I : F →L[ℝ] H} {N K K' : H →L[ℝ] H} {g : Euclid 6 → H} {w : energyGraph 6 I} {B : ℝ},
      Function.Injective I → (∀ f, ‖I f‖ ≤ ‖f‖) → MaskStep I N K K' c →
      ColumnEquation I N (tagBall ρ₁ σ₁) κ ζ g w → 0 ≤ B →
      JetBound (tagBall ρ₁ σ₁) (tagOrder (p + 1) 2) B (fun z => K' (energyValue I w z)) →
      JetBound (tagBall ρ₁ σ₁) (tagOrder p 2) B (fun z => K (g z)) →
      EnergyJets I (tagBall ρ₀ σ₀) (p + 1) (C * B) fun z => K (energyValue I w z) := by
  obtain ⟨C₁, hC₁, gain⟩ := exists_ball_gain.{u, v} (p + 1) 1 le_rfl hρ hσ c κ ζ
  obtain ⟨C₂, hC₂, form⟩ := exists_ball_form_gain.{u, v} (p + 1) 1 le_rfl hρ hσ c κ ζ
  refine ⟨c + C₁ + C₂, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ I N K K' g w B inj contractive mask eq hB h hG
  have openU := isOpen_tagBall ρ₀ σ₀
  have le₁ : C₁ * B ≤ (c + C₁ + C₂) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  have le₂ : C₂ * B ≤ (c + C₁ + C₂) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  have old : JetBound (tagBall ρ₀ σ₀) (tagOrder (p + 1) 2) ((c + C₁ + C₂) * B)
      fun z => K (energyValue I w z) := by
    simp only [mask.split]
    exact (h.fibre mask.factor hc mask.factor_norm).mono (tagBall_mono hρ.le hσ.le)
      (isLowerSet_tagOrder _ _) subset_rfl (mul_le_mul_of_nonneg_right (by linarith) hB)
  have next (a) (ha : a ∈ tagOrder (p + 1) 2) (i b) (split : a = i ::ₘ b) (hb : b ∈ tagOrder p 2)
      (j) : ∃ v, HasWeakDerivative (tagBall ρ₀ σ₀) (j ::ₘ a) (fun z => K (energyValue I w z)) v ∧
        SquareBound (tagBall ρ₀ σ₀) ((c + C₁ + C₂) * B) v := by
    obtain ⟨v, weak, bound⟩ := gain inj contractive mask eq hB h hG a ha i b split hb j
    exact ⟨v, weak, bound.mono subset_rfl le₁⟩
  have top {a : Multiset (Fin 6)} (ha : orderX a = p + 1) (ha' : orderY a ≤ 2) :
      ∃ i b, a = i ::ₘ b ∧ b ∈ tagOrder p 2 := by
    obtain ⟨i, b, rfl⟩ := exists_letterX (c := a) (by omega)
    rw [orderX_cons_letterX] at ha
    rw [orderY_cons_letterX] at ha'
    exact ⟨_, b, rfl, by omega, ha'⟩
  refine ⟨old.grow openU fun a ha ha' => ?_, ?_, ?_⟩
  · obtain ⟨k, a, rfl⟩ := exists_letterX (c := a) (by omega)
    rw [orderX_cons_letterX] at ha
    rw [orderY_cons_letterX] at ha'
    obtain ⟨i, b, split, hb⟩ := top (a := a) (by omega) ha'
    exact next a ⟨by omega, ha'⟩ i b split hb _
  · refine .of_each openU (isLowerSet_tagOrder _ _) (old.locallyL2 (zero_mem_tagOrder _ _))
      fun a ha => ?_
    by_cases hy : orderY a ≤ 2
    · exact old.derivative ⟨ha.1, hy⟩
    obtain ⟨hx, hy'⟩ := ha
    obtain ⟨k, a, rfl⟩ := exists_letterY (c := a) (by omega)
    rw [orderX_cons_letterY] at hx
    rw [orderY_cons_letterY] at hy hy'
    by_cases hx' : orderX a = p + 1
    · obtain ⟨i, b, split, hb⟩ := top hx' (by omega)
      exact next a ⟨hx, by omega⟩ i b split hb _
    · obtain ⟨i, b, rfl⟩ := exists_letterY (c := a) (by omega)
      rw [orderX_cons_letterY] at hx hx'
      rw [orderY_cons_letterY] at hy hy'
      exact next _ ⟨by rw [orderX_cons_letterY]; omega, by rw [orderY_cons_letterY]; omega⟩ _ b rfl
        ⟨by omega, by omega⟩ _
  · obtain ⟨v, hv, same⟩ := form inj contractive mask eq hB h hG fun a ha => by
      by_cases hx : orderX a = p + 1
      · exact .inr (top hx ha.2)
      · exact .inl ⟨by have := ha.1; omega, ha.2⟩
    exact ⟨v, hv.mono subset_rfl (isLowerSet_tagOrder _ _) subset_rfl le₂, same⟩

end ThermalCrystals.Ground.LiftRegularity
