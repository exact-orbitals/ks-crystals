import ThermalCrystals.Ground.TwoHoleInsertionKinetic

/-! # Symmetric potential readout after insertion into a vacant hole -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

variable {S : Lattice} {n : ℕ}

private theorem inner_indicator_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℂ 2 μ) {A : Set α} (hA : MeasurableSet A) (he : ⇑v =ᵐ[μ] A.indicator (⇑u)) :
    inner ℂ u v = ((∫ q in A, ‖u q‖^2 ∂μ : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_indicator hA, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [he] with q hq
  rw [hq]
  by_cases h : q ∈ A
  · simp [h, inner_self_eq_norm_sq_to_K]
  · simp [h]

private theorem creator_event_mass {C : Set (Cell × Fin 2)} (f : OneMode S) (u : FermionSpace S n)
    (vac : VacantSpinHole C u) (supp : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    {A : Set (Fin (n+1) → Cell × Fin 2)} (hA : MeasurableSet A)
    (sym : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ᵐ q ∂fermionConfigMeasure S (n+1), q ∘ σ ∈ A ↔ q ∈ A) :
    ∫ q in A, ‖(createMode f u).val q‖^2 ∂fermionConfigMeasure S (n+1) =
    ∫ q in A, ‖insertMode S n f u.val q‖^2 ∂fermionConfigMeasure S (n+1) := by
  classical
  let w := insertMode S n f u.val
  let P := (FermionSpace S (n+1)).orthogonalProjectionOnto
  let c : ℂ := Real.sqrt ((n:ℝ)+1)
  let Y := ((Lp.memLp w).indicator hA.nullMeasurableSet).toLp (A.indicator ⇑w)
  have hY : ⇑Y =ᵐ[fermionConfigMeasure S (n+1)] A.indicator ⇑w := MemLp.coeFn_toLp _
  let m (q : Fin (n+1) → Cell × Fin 2) : ℝ := if q ∈ A then 1 else 0
  have hm (σ : Equiv.Perm (Fin (n+1))) : ∀ᵐ q ∂fermionConfigMeasure S (n+1), m (q ∘ σ) = m q :=
    (sym σ).mono fun q h => by simp [m,h]
  have hY' : Y =ᵐ[fermionConfigMeasure S (n+1)] fun q => (m q : ℂ) * w q := by
    filter_upwards [hY] with q hq
    by_cases h : q ∈ A <;> simp [hq,h,m]
  have hhead : ∀ᵐ q ∂fermionConfigMeasure S (n+1), q 0 ∉ C → Y q = 0 := by
    have h := (Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) 0).quasiMeasurePreserving).ae supp
    filter_upwards [hY', insertMode_ae S f u.val, h] with q hq hw hf hmem
    rw [hq, show w q = _ from hw, show f (q 0) = 0 from hf hmem, zero_mul, mul_zero]
  have hP : ⇑(c • (P Y).val) =ᵐ[fermionConfigMeasure S (n+1)] A.indicator ⇑(createMode f u).val := by
    have hcreate : (createMode f u).val = c • (P w).val := rfl
    rw [hcreate]
    filter_upwards [Lp.coeFn_smul c (P Y).val, Lp.coeFn_smul c (P w).val,
      projection_mul_ae m hm w Y hY'] with q hy hw hq
    change (P Y).val q = (m q : ℂ) * (P w).val q at hq
    by_cases h : q ∈ A <;> simp [h, hy, hw, hq, m]
  have h := inner_creator_projection_of_vacancy f u vac Y hhead
  have he := (inner_indicator_eq (createMode f u).val (c • (P Y).val) hA hP).symm.trans
    (h.trans (inner_indicator_eq w Y hA hY))
  exact Complex.ofReal_injective he

/-- Physical configuration measure weighted by the squared modulus of a sector vector. Its
total mass is the squared norm, including for unnormalized or zero spectator slices. -/
def twoHoleKetLaw (S : Lattice) {n : ℕ} (u : SpaceSpinL2 S n) : Measure (Fin n → Cell × Fin 2) :=
  (fermionConfigMeasure S n).withDensity (fun q => ENNReal.ofReal (‖u q‖^2))

theorem twoHoleKetLaw_apply (u : SpaceSpinL2 S n) {A : Set (Fin n → Cell × Fin 2)} (hA : MeasurableSet A) :
    twoHoleKetLaw S u A = ENNReal.ofReal (∫ q in A, ‖u q‖^2 ∂fermionConfigMeasure S n) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [twoHoleKetLaw, withDensity_apply _ hA,
    ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun q => sq_nonneg _)]

/-- Every measurable permutation-invariant observable has the same law under the physical
creator as under labelled tensor insertion. This includes signed unbounded potentials. The
symmetry may hold almost everywhere independently for each permutation. -/
theorem map_twoHoleKetLaw_create {α : Type*} [MeasurableSpace α]
    {C : Set (Cell × Fin 2)} (f : OneMode S) (u : FermionSpace S n) (vac : VacantSpinHole C u)
    (supp : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0)
    (T : (Fin (n+1) → Cell × Fin 2) → α) (hT : Measurable T)
    (sym : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ᵐ q ∂fermionConfigMeasure S (n+1), T (q ∘ σ) = T q) :
    Measure.map T (twoHoleKetLaw S (createMode f u).val) =
      Measure.map T (twoHoleKetLaw S (insertMode S n f u.val)) := by
  ext B hB
  rw [Measure.map_apply hT hB, Measure.map_apply hT hB,
    twoHoleKetLaw_apply _ (hT hB), twoHoleKetLaw_apply _ (hT hB)]
  apply congrArg ENNReal.ofReal
  exact creator_event_mass f u vac supp (hT hB) (fun σ => (sym σ).mono fun q he => by
    change T (q ∘ σ) ∈ B ↔ T q ∈ B
    rw [he])

/-- The normalized physical one-orbital measure, with its actual spin retained. -/
def twoHoleOrbitalLaw (S : Lattice) (f : OneMode S) : Measure (Cell × Fin 2) :=
  (spaceSpinMeasure S).withDensity (fun p => ENNReal.ofReal (‖f p‖^2))

instance (u : SpaceSpinL2 S n) : IsFiniteMeasure (twoHoleKetLaw S u) :=
  ⟨by rw [twoHoleKetLaw_apply u MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

instance (f : OneMode S) : IsFiniteMeasure (twoHoleOrbitalLaw S f) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  refine ⟨?_⟩
  rw [twoHoleOrbitalLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Under labelled insertion, the head position and spin have the orbital law and are
independent of the full spectator configuration. This identity applies to arbitrary masses. -/
theorem measurePreserving_twoHoleInsert (f : OneMode S) (u : SpaceSpinL2 S n) :
    MeasurePreserving (tagJoin (n := n) rfl) ((twoHoleOrbitalLaw S f).prod (twoHoleKetLaw S u))
      (twoHoleKetLaw S (insertMode S n f u)) := by
  let J := tagJoin (n := n) rfl
  let w := insertMode S n f u
  have hJ := measurePreserving_tagJoin S (n := n) rfl
  have hf := ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal
  have hu := ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have hw := ((Lp.stronglyMeasurable w).measurable.norm.pow_const 2).ennreal_ofReal
  refine ⟨J.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply J.measurable hA, twoHoleOrbitalLaw, twoHoleKetLaw, twoHoleKetLaw,
    prod_withDensity hf hu, withDensity_apply _ (J.measurable hA), withDensity_apply _ hA,
    ← (hJ.restrict_preimage hA).lintegral_comp hw]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (hJ.quasiMeasurePreserving.ae (insertMode_ae S f u))] with p he
  have head : J p 0 = p.1 := tagJoin_tagSlot rfl p
  have tail : J p ∘ Fin.succ = p.2 := by
    funext i
    change tagJoin (n := n) rfl p i.succ = p.2 i
    rw [tagJoin_apply]; exact Fin.cons_succ _ _ _
  change w (J p) = f (J p 0) * u (J p ∘ Fin.succ) at he
  rw [head,tail] at he
  change _ = ENNReal.ofReal (‖w (J p)‖^2)
  rw [he, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]

/-- One physical creator against a symmetric observable, expressed directly as the pushforward
of independently sampled orbital and spectator variables. -/
theorem map_twoHoleKetLaw_create_prod {α : Type*} [MeasurableSpace α]
    {C : Set (Cell × Fin 2)} (f : OneMode S) (u : FermionSpace S n) (vac : VacantSpinHole C u)
    (supp : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C → f p = 0) (T : (Fin (n+1) → Cell × Fin 2) → α)
    (hT : Measurable T)
    (sym : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ᵐ q ∂fermionConfigMeasure S (n+1), T (q ∘ σ) = T q) :
    Measure.map T (twoHoleKetLaw S (createMode f u).val) =
    Measure.map (T ∘ tagJoin (n := n) rfl) ((twoHoleOrbitalLaw S f).prod (twoHoleKetLaw S u.val)) := by
  rw [map_twoHoleKetLaw_create f u vac supp T hT sym, ← Measure.map_map hT (tagJoin (n := n) rfl).measurable,
    (measurePreserving_twoHoleInsert f u.val).map_eq]

private theorem tagJoin_perm (z : Cell × Fin 2) (q : Fin n → Cell × Fin 2) (σ : Equiv.Perm (Fin n)) :
    tagJoin (n := n) rfl (z,q ∘ σ) =
    tagJoin (n := n) rfl (z,q) ∘ Equiv.Perm.decomposeFin.symm (0,σ) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Function.comp_apply,tagJoin_apply]
  | succ j => simp [Function.comp_apply,tagJoin_apply]

/-- The two actual creators have exactly the labelled product distribution for every
measurable symmetric observable. Both inserted spins, the entire spectator state, and
both normalization factors are retained. -/
theorem map_twoHoleKetLaw_doubleCreate {α : Type*} [MeasurableSpace α]
    {C₁ C₂ : Set (Cell × Fin 2)} (hdis : Disjoint C₁ C₂) (f₁ f₂ : OneMode S)
    (u : FermionSpace S n) (vac₁ : VacantSpinHole C₁ u) (vac₂ : VacantSpinHole C₂ u)
    (supp₁ : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C₁ → f₁ p = 0)
    (supp₂ : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ C₂ → f₂ p = 0)
    (T : (Fin (n+2) → Cell × Fin 2) → α) (hT : Measurable T)
    (sym : ∀ (σ : Equiv.Perm (Fin (n+2))) q, T (q ∘ σ) = T q) :
    Measure.map T (twoHoleKetLaw S (createMode f₁ (createMode f₂ u)).val) =
      Measure.map (fun p => T (tagJoin (n := n+1) rfl (p.1,tagJoin (n := n) rfl p.2)))
        ((twoHoleOrbitalLaw S f₁).prod ((twoHoleOrbitalLaw S f₂).prod (twoHoleKetLaw S u.val))) := by
  let J := tagJoin (n := n+1) rfl
  let I := tagJoin (n := n) rfl
  have vac := vac₁.createMode f₂ (supp₂.mono (fun p hp h => hp (fun h' => Set.disjoint_left.mp hdis h h')))
  rw [map_twoHoleKetLaw_create_prod f₁ (createMode f₂ u) vac supp₁ T hT
    (fun σ => ae_of_all _ (sym σ))]
  have hleft := hT.comp J.measurable
  have hright : Measurable (fun p : (Cell × Fin 2) × (Cell × Fin 2) × (Fin n → Cell × Fin 2) =>
      T (tagJoin (n := n+1) rfl (p.1,tagJoin (n := n) rfl p.2))) :=
    hT.comp (J.measurable.comp (measurable_fst.prodMk (I.measurable.comp measurable_snd)))
  ext B hB
  rw [Measure.map_apply hleft hB, Measure.map_apply hright hB, Measure.prod_apply (hleft hB),
    Measure.prod_apply (hright hB)]
  apply lintegral_congr
  intro z
  let V (q : Fin (n+1) → Cell × Fin 2) := T (J (z,q))
  have hV : Measurable V := hleft.comp measurable_prodMk_left
  have hsym (σ : Equiv.Perm (Fin (n+1))) : ∀ᵐ q ∂fermionConfigMeasure S (n+1), V (q ∘ σ) = V q := by
    refine ae_of_all _ fun q => ?_
    change T (tagJoin (n := n+1) rfl (z,q ∘ σ)) = T (tagJoin (n := n+1) rfl (z,q))
    rw [tagJoin_perm, sym]
  have he := congrArg (fun μ : Measure α => μ B)
    (map_twoHoleKetLaw_create_prod f₂ u vac₂ supp₂ V hV hsym)
  change Measure.map V _ B = Measure.map (V ∘ tagJoin (n := n) rfl) _ B at he
  rw [Measure.map_apply hV hB, Measure.map_apply (hV.comp (tagJoin (n := n) rfl).measurable) hB] at he
  exact he

end ThermalCrystals.Ground
