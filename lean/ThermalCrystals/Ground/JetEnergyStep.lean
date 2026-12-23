module

public import ThermalCrystals.Ground.WeakDerivativeExistence

/-!
# The energy step for local derivatives

Let a column of finite energy solve the column equation in an open set `U`, with a hole cutoff `K`
and localization error `E w`. If `K w`, `E w` and the source have a weak derivative of order `a`
in `U`, then `K w` has one more derivative in every coordinate, and `‖χ ∂ᵢ∂ᵃ K w‖ ≤ √2 (T + ‖χ ∂ᵃ
E w‖) + (1 + √2) ‖∇χ ∂ᵃ K w‖` for every cutoff `χ` supported in `U`, where `T` bounds the
contribution of the source.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {U : Set (Euclid n)} {S : Set (Multiset (Fin n))}

/-! ## From local to global derivatives -/

private theorem cutFunction_eq_zero_on {f : Euclid n → H} (hf : LocallyL2 U f) {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) {W : Set (Euclid n)} (zero : ∀ x ∈ W, φ x = 0) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ W → cutFunction φ f z = 0 :=
  (cutFunction_ae hf hφ).mono fun z hz hW => hz.trans (by
    change φ z • f z = 0
    rw [zero z hW, zero_smul])

private theorem cutDerivs_eq_zero_on {ψ : Cutoff n} {W : Set (Euclid n)} (openW : IsOpen W)
    (one : ∀ x ∈ W, ψ x = 1) (i : Fin n) (c : Multiset (Fin n)) :
    ∀ x ∈ W, cutDerivs (i ::ₘ c) ψ x = 0 := by
  have flat (φ : Cutoff n) (k : ℝ) (const : ∀ x ∈ W, φ x = k) (j : Fin n) :
      ∀ x ∈ W, cutDeriv j φ x = 0 := by
    intro x hx
    have ev : ⇑φ =ᶠ[𝓝 x] fun _ => k := by
      filter_upwards [openW.mem_nhds hx] with y hy using const y hy
    rw [cutDeriv_apply, ev.fderiv_eq]
    simp
  induction c using Multiset.induction_on generalizing i with
  | empty => rw [cutDerivs_cons, cutDerivs_zero]; exact flat ψ 1 one i
  | cons j c ih => rw [cutDerivs_cons]; exact flat _ 0 (ih j) i

private theorem cutFamily_eq_on {ψ : Cutoff n} {W : Set (Euclid n)} (openW : IsOpen W)
    (hψ : tsupport (⇑ψ) ⊆ U) (one : ∀ x ∈ W, ψ x = 1) (b : Multiset (Fin n))
    {J : Multiset (Fin n) → Euclid n → H} (mem : ∀ d ≤ b, LocallyL2 U (J d)) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ W → LocalJet.cutFamily ψ J b z = J b z := by
  induction b using Multiset.induction_on generalizing J with
  | empty =>
    have read : LocalJet.cutFamily ψ J 0 = cutFunction ψ (J 0) := by simp [LocalJet.cutFamily]
    rw [read]
    refine (cutFunction_ae (mem 0 le_rfl) hψ).mono fun z hz hW => hz.trans ?_
    change ψ z • J 0 z = J 0 z
    rw [one z hW, one_smul]
  | cons i b ih =>
    have split : LocalJet.cutFamily ψ J (i ::ₘ b) =
        LocalJet.cutFamily ψ (fun d => J (i ::ₘ d)) b +
          (b.antidiagonal.map fun p => cutFunction (cutDerivs (i ::ₘ p.1) ψ) (J p.2)).sum := by
      simp only [LocalJet.cutFamily, Multiset.antidiagonal_cons, Multiset.map_add,
        Multiset.map_map, Multiset.sum_add]
      rfl
    have zero : ∀ s : Multiset (Multiset (Fin n) × Multiset (Fin n)), (∀ p ∈ s, p.2 ≤ b) →
        ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ W →
          ((s.map fun p => cutFunction (cutDerivs (i ::ₘ p.1) ψ) (J p.2)).sum : Column n H) z =
            0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        simp only [Multiset.map_zero, Multiset.sum_zero]
        exact (Lp.coeFn_zero H 2 (volume : Measure (Euclid n))).mono fun z hz _ => hz
      | cons p s ihs =>
        intro hs
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have first := cutFunction_eq_zero_on
          (mem p.2 ((hs p (Multiset.mem_cons_self p s)).trans (Multiset.le_cons_self b i)))
          ((tsupport_cutDerivs (i ::ₘ p.1) ψ).trans hψ) (cutDerivs_eq_zero_on openW one i p.1)
        filter_upwards [first, ihs fun q hq => hs q (Multiset.mem_cons_of_mem hq),
          Lp.coeFn_add (cutFunction (cutDerivs (i ::ₘ p.1) ψ) (J p.2))
            (s.map fun p => cutFunction (cutDerivs (i ::ₘ p.1) ψ) (J p.2)).sum] with z h₁ h₂ h₃ hW
        rw [h₃, Pi.add_apply, h₁ hW, h₂ hW, add_zero]
    rw [split]
    filter_upwards [ih (J := fun d => J (i ::ₘ d)) fun d hd => mem _ (Multiset.cons_le_cons i hd),
      zero b.antidiagonal fun p hp =>
        Multiset.mem_antidiagonal.mp hp ▸ Multiset.le_add_left _ _,
      Lp.coeFn_add (LocalJet.cutFamily ψ (fun d => J (i ::ₘ d)) b)
        (b.antidiagonal.map fun p => cutFunction (cutDerivs (i ::ₘ p.1) ψ) (J p.2)).sum] with
      z h₁ h₂ h₃ hW
    rw [h₃, Pi.add_apply, h₁ hW, h₂ hW, add_zero]

/-- Near the support of a cutoff, local weak derivatives come from a family of derivatives on the
whole space. -/
theorem LocalJet.exists_global {J : Multiset (Fin n) → Euclid n → H} (openU : IsOpen U)
    (jet : LocalJet U S J) {a : Multiset (Fin n)} (ha : a ∈ S) {χ : Cutoff n}
    (hχ : tsupport (⇑χ) ⊆ U) {f : Column n H}
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → f z = J 0 z) :
    ∃ (g : Column n H) (Jg : Multiset (Fin n) → Column n H),
      AgreeNear (tsupport (⇑χ)) f g ∧ HasDerivativesBelow a g Jg ∧
      ∀ θ : Cutoff n, tsupport (⇑θ) ⊆ tsupport (⇑χ) →
        cutColumn θ (Jg a) = cutFunction θ (J a) := by
  obtain ⟨ψ, hψ, -, W, openW, sub, one⟩ := Cutoff.exists_plateau χ.hasCompactSupport openU hχ
  have mem : ∀ d ≤ a, LocallyL2 U (J d) := fun d hd => jet.mem d (jet.lower hd ha)
  refine ⟨cutFunction ψ (J 0), cutFamily ψ J, ⟨U ∩ W, openU.inter openW, subset_inter hχ sub, ?_⟩,
    jet.hasDerivativesBelow_cutFamily hψ ha, fun θ hθ => ?_⟩
  · filter_upwards [agree, cutFunction_ae (mem 0 (Multiset.zero_le a)) hψ] with z h₁ h₂ hz
    rw [h₁ hz.1, h₂]
    rw [one z hz.2, one_smul]
  · apply Lp.ext
    filter_upwards [cutColumn_ae θ (cutFamily ψ J a), cutFunction_ae (mem a le_rfl) (hθ.trans hχ),
      cutFamily_eq_on openW hψ one a mem] with z h₁ h₂ h₃
    rw [h₁, h₂]
    by_cases hz : z ∈ tsupport (⇑θ)
    · rw [h₃ (sub (hθ hz))]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, zero_smul]

/-! ## The energy step -/

section Step

variable {I : F →L[ℝ] H} {A : F →L[ℝ] F} {K : H →L[ℝ] H}
  {compat : I.comp A = K.comp I} {χ : Cutoff n} {a : List (Fin n)} {w : energyGraph n I}

/-- The contribution of a source with a derivative of the full order. -/
theorem SourceCost.of_jet (contractive : ∀ f, ‖I f‖ ≤ ‖f‖) {P : Column n H}
    {J : Multiset (Fin n) → Euclid n → H} (openU : IsOpen U)
    (jet : LocalJet U S J) (ha : (a : Multiset (Fin n)) ∈ S) (hχ : tsupport (⇑χ) ⊆ U)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → P z = J 0 z) :
    SourceCost I A K compat χ a w P ‖cutFunction χ (J a)‖ := by
  obtain ⟨g, Jg, near, der, read⟩ := jet.exists_global openU ha hχ agree
  rw [← read χ subset_rfl]
  exact .of_derivatives contractive near der

/-- The contribution of a source with one derivative fewer. -/
theorem SourceCost.of_jet_moved (small : ∀ x, |χ x| ≤ 1) {P : Column n H}
    {J : Multiset (Fin n) → Euclid n → H} (openU : IsOpen U)
    (jet : LocalJet U S J) {i : Fin n} {b : List (Fin n)} (perm : a.Perm (i :: b))
    (hb : (b : Multiset (Fin n)) ∈ S) {ψ : Cutoff n} (hψ : tsupport (⇑ψ) ⊆ U)
    {W : Set (Euclid n)} (openW : IsOpen W) (plateau : ∀ x ∈ W, ψ x = 1)
    (inside : tsupport (⇑χ) ⊆ W)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → P z = J 0 z) :
    SourceCost I A K compat χ a w P (Real.sqrt 2 * ‖cutFunction ψ (J b)‖) := by
  obtain ⟨g, Jg, near, der, read⟩ := jet.exists_global openU hb hψ agree
  rw [← read ψ subset_rfl]
  exact .of_moved small openW plateau inside perm near der

/-- The contribution of a source that is locally a sum of two functions with weak derivatives. The
cutoff `ψ` marks the region in which both terms are used. -/
theorem SourceCost.of_add {P : Column n H} {f g : Euclid n → H} (openU : IsOpen U)
    (hf : LocallyL2 U f) (hg : LocallyL2 U g) {ψ : Cutoff n} (hχ : tsupport (⇑χ) ⊆ tsupport (⇑ψ))
    (hψ : tsupport (⇑ψ) ⊆ U)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → P z = f z + g z) {T T' : ℝ}
    (costf : ∀ Q : Column n H, ∀ U' : Set (Euclid n), IsOpen U' → tsupport (⇑ψ) ⊆ U' → U' ⊆ U →
      (∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U' → Q z = f z) → SourceCost I A K compat χ a w Q T)
    (costg : ∀ Q : Column n H, ∀ U' : Set (Euclid n), IsOpen U' → tsupport (⇑ψ) ⊆ U' → U' ⊆ U →
      (∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U' → Q z = g z) →
        SourceCost I A K compat χ a w Q T') :
    SourceCost I A K compat χ a w P (T + T') := by
  obtain ⟨φ, hφ, -, W, openW, sub, one⟩ := Cutoff.exists_plateau ψ.hasCompactSupport openU hψ
  have read {f : Euclid n → H} (hf : LocallyL2 U f) : ∀ᵐ z ∂(volume : Measure (Euclid n)),
      z ∈ U ∩ W → cutFunction φ f z = f z := by
    filter_upwards [cutFunction_ae hf hφ] with z hz hW
    rw [hz, one z hW.2, one_smul]
  have inW := subset_inter hψ sub
  refine ((costf _ _ (openU.inter openW) inW inter_subset_left (read hf)).add
    (costg _ _ (openU.inter openW) inW inter_subset_left (read hg))).congr
      ⟨U ∩ W, openU.inter openW, hχ.trans inW, ?_⟩
  filter_upwards [agree, read hf, read hg, Lp.coeFn_add (cutFunction φ f) (cutFunction φ g)]
    with z h hf hg ha hz
  rw [ha, Pi.add_apply, hf hz, hg hz, h hz.1]

variable (χ) in
/-- The norm of `|∇χ| f`. -/
def cutLoss (f : Euclid n → H) : ℝ := Real.sqrt (∑ j, ‖cutFunction (cutDeriv j χ) f‖ ^ 2)

theorem cutDeriv_norm_le_cutLoss (f : Euclid n → H) (j : Fin n) :
    ‖cutFunction (cutDeriv j χ) f‖ ≤ cutLoss χ f :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => ‖cutFunction (cutDeriv j χ) f‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

variable (I A K compat) in
/-- **The energy step for local derivatives.** -/
theorem LocalJet.energy_step (E : H →L[ℝ] Y) (N : H →L[ℝ] H) (inj : Function.Injective I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖ ^ 2 ≤ inner ℝ f (A (A f)) + ‖E (I f)‖ ^ 2)
    (fixed : ∀ f, N (K f) = K f) (openU : IsOpen U)
    {J : Multiset (Fin n) → Euclid n → H} (jet : LocalJet U S J)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → K (energyValue I w z) = J 0 z)
    {L : Multiset (Fin n) → Euclid n → Y} (jetE : LocalJet U S L)
    (agreeE : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → E (energyValue I w z) = L 0 z)
    (ha : (a : Multiset (Fin n)) ∈ S) {G : Column n H}
    (law : ∀ θ : energyGraph n I, InteriorEnergyTest I U θ →
      (∀ᵐ z ∂(volume : Measure (Euclid n)), N (energyValue I θ z) = energyValue I θ z) →
      inner ℝ w θ = inner ℝ G (energyValue I θ))
    (hχ : tsupport (⇑χ) ⊆ U) {T : ℝ}
    (cost : SourceCost I A K compat χ a w (K.compLpL 2 volume G) T) :
    ∃ z : energyGraph n I, energyValue I z = cutFunction χ (J a) ∧
      ‖z‖ ≤ T + cutLoss χ (J a) + ‖cutFunction χ (L a)‖ := by
  obtain ⟨g, Jg, near, der, read⟩ := jet.exists_global openU ha hχ
    (f := K.compLpL 2 volume (energyValue I w)) (by
      filter_upwards [agree, K.coeFn_compLpL (energyValue I w)] with z h₁ h₂ hz
        using h₂.trans (h₁ hz))
  obtain ⟨g', Jg', near', der', read'⟩ := jetE.exists_global openU ha hχ
    (f := E.compLpL 2 volume (energyValue I w)) (by
      filter_upwards [agreeE, E.coeFn_compLpL (energyValue I w)] with z h₁ h₂ hz
        using h₂.trans (h₁ hz))
  have step := localized_energy_step I A K compat χ a w E N inj sym ims fixed openU hχ law cost
    near der near' der'
  rw [read χ subset_rfl, read' χ subset_rfl] at step
  have loss : cutoffLoss χ (Jg a) = cutLoss χ (J a) := by
    simp only [cutoffLoss, cutLoss, read _ (tsupport_cutDeriv _ χ)]
  rwa [loss] at step

/-- The gradient of a localized column of finite energy is a weak derivative. -/
theorem LocalJet.next_of_energy (openU : IsOpen U)
    {J : Multiset (Fin n) → Euclid n → H} (jet : LocalJet U S J) {b : Multiset (Fin n)} (hb : b ∈ S)
    (energy : ∀ χ : Cutoff n, tsupport (⇑χ) ⊆ U →
      ∃ z : energyGraph n I, energyValue I z = cutFunction χ (J b)) (i : Fin n) :
    ∃ g, LocallyL2 U g ∧ HasWeakDerivative U {i} (J b) g := by
  refine exists_hasWeakDerivative openU (jet.mem b hb) fun χ hχ => ?_
  obtain ⟨z, hz⟩ := energy χ hχ
  exact ⟨energyGradient I i z, hz ▸ .of_weakGradient (energyValue_gradient I z) i⟩

/-- The energy bounds the next derivative. -/
theorem LocalJet.next_norm_le {f g : Euclid n → H} (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    {i : Fin n} (weak : HasWeakDerivative U {i} f g) (hχ : tsupport (⇑χ) ⊆ U)
    {z : energyGraph n I} (hz : energyValue I z = cutFunction χ f) :
    ‖cutFunction χ g‖ ≤ Real.sqrt 2 * ‖z‖ + cutLoss χ f := by
  have same : energyGradient I i z = cutFunction (cutDeriv i χ) f + cutFunction χ g :=
    (HasCoordinateDerivative.of_weakGradient (energyValue_gradient I z) i).unique
      (hz ▸ weak.cut hf hg hχ)
  have eq : cutFunction χ g = energyGradient I i z - cutFunction (cutDeriv i χ) f := by
    rw [same, add_sub_cancel_left]
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (cutDeriv_norm_le_cutLoss f i))
  exact ((energyGradient I i).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (energyGradient_norm_le I i) (norm_nonneg _))

end Step

end ThermalCrystals.Ground.LiftRegularity
