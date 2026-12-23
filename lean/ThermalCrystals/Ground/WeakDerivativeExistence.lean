module

public import ThermalCrystals.Ground.LocalJetRules

/-! # Weak derivatives from cutoffs

If `χ f` has a square-integrable derivative along a coordinate for every cutoff `χ` supported in an
open set `U`, then `f` has a weak derivative in `U` that is square integrable on compact subsets.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : Set (Euclid n)}

theorem LocallyL2.locallyIntegrableOn (openU : IsOpen U) {f : Euclid n → H} (h : LocallyL2 U f) :
    LocallyIntegrableOn f U volume := by
  intro x hx
  obtain ⟨φ, hφ, -, W, openW, sub, one⟩ :=
    Cutoff.exists_plateau isCompact_singleton openU (singleton_subset_iff.mpr hx)
  refine ⟨W, mem_nhdsWithin_of_mem_nhds (openW.mem_nhds (sub rfl)), ?_⟩
  refine (h.integrable hφ).integrableOn.congr_fun (fun z hz => ?_) openW.measurableSet
  change φ z • f z = f z
  rw [one z hz, one_smul]

/-- Weak derivatives are unique almost everywhere on the open set. -/
theorem HasWeakDerivative.unique (openU : IsOpen U) {b : Multiset (Fin n)} {f g g' : Euclid n → H}
    (hg : LocallyL2 U g) (hg' : LocallyL2 U g') (h : HasWeakDerivative U b f g)
    (h' : HasWeakDerivative U b f g') : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → g z = g' z := by
  have int := (hg.locallyIntegrableOn openU).sub (hg'.locallyIntegrableOn openU)
  have zero := openU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) int
    fun φ smooth compact sub => by
      let ψ : Cutoff n := ⟨φ, smooth, compact, fun _ _ => trivial⟩
      have one := (h ψ sub).symm.trans (h' ψ sub)
      have eq := smul_right_injective H (pow_ne_zero b.card (by norm_num : (-1:ℝ) ≠ 0)) one
      calc ∫ z, φ z • (g - g') z = ∫ z, (ψ z • g z - ψ z • g' z) :=
            integral_congr_ae (.of_forall fun z => smul_sub _ _ _)
        _ = 0 := by
            rw [integral_sub (hg.integrable sub) (hg'.integrable sub)]
            exact sub_eq_zero.mpr eq
  exact zero.mono fun z hz hU => sub_eq_zero.mp (hz hU)

/-- An open set is exhausted by compact sets that absorb every compact subset. -/
private theorem exists_exhaustion (openU : IsOpen U) : ∃ K : ℕ → Set (Euclid n),
    (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ U) ∧ ∀ C, IsCompact C → C ⊆ U → ∃ k, C ⊆ K k := by
  have : LocallyCompactSpace U := openU.locallyCompactSpace
  let E : CompactExhaustion U := default
  refine ⟨fun k => (↑) '' E k, fun k => (E.isCompact k).image continuous_subtype_val,
    fun k => by rintro _ ⟨x, -, rfl⟩; exact x.2, fun C hC sub => ?_⟩
  obtain ⟨k, hk⟩ := E.exists_superset_of_isCompact
    (Subtype.isCompact_iff.mpr (by rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right
        sub]) :
      IsCompact ((↑) ⁻¹' C : Set U))
  exact ⟨k, fun x hx => ⟨⟨x, sub hx⟩, hk hx, rfl⟩⟩

theorem exists_hasWeakDerivative (openU : IsOpen U) {i : Fin n} {f : Euclid n → H}
    (hf : LocallyL2 U f) (cut : ∀ χ : Cutoff n, tsupport (⇑χ) ⊆ U →
      ∃ v : Column n H, HasCoordinateDerivative i (cutFunction χ f) v) :
    ∃ g : Euclid n → H, LocallyL2 U g ∧ HasWeakDerivative U {i} f g := by
  classical
  obtain ⟨K, compact, inside, absorb⟩ := exists_exhaustion openU
  choose χ hχ _ W openW sub one using fun k => Cutoff.exists_plateau (compact k) openU (inside k)
  choose v hv using fun k => cut (χ k) (hχ k)
  -- the derivative of `χ k • f` is a weak derivative of `f` where `χ k = 1`
  have weak (k : ℕ) : HasWeakDerivative (W k) {i} f (v k) := by
    refine hasWeakDerivative_single.mpr fun φ hφ => ?_
    rw [← (hv k).weak φ]
    refine integral_congr_ae ((cutFunction_ae hf (hχ k)).mono fun z hz => ?_)
    change cutDeriv i φ z • f z = cutDeriv i φ z • cutFunction (χ k) f z
    rw [hz]
    change _ = _ • χ k z • f z
    by_cases h : z ∈ tsupport (⇑φ)
    · rw [one k z (hφ h), one_smul]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_cutDeriv i φ h'), zero_smul,
        zero_smul]
  have agree : ∀ᵐ z ∂(volume : Measure (Euclid n)), ∀ k l, z ∈ W k → z ∈ W l → v k z = v l z := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun l => ?_
    have := HasWeakDerivative.unique ((openW k).inter (openW l)) (Lp.locallyL2 _) (Lp.locallyL2 _)
      ((weak k).mono inter_subset_left) ((weak l).mono inter_subset_right)
    exact this.mono fun z hz hk hl => hz ⟨hk, hl⟩
  let g (z : Euclid n) : H := if h : ∃ k, z ∈ K k then v (Nat.find h) z else 0
  have read (k : ℕ) : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ K k → g z = v k z := by
    filter_upwards [agree] with z hz hk
    have h : ∃ k, z ∈ K k := ⟨k, hk⟩
    rw [show g z = v (Nat.find h) z from dite_eq_left h]
    exact hz _ _ (sub _ (Nat.find_spec h)) (sub _ hk)
  have local_eq (φ : Cutoff n) (hφ : tsupport (⇑φ) ⊆ U) : ∃ k, tsupport (⇑φ) ⊆ K k ∧
      (fun z => φ z • v k z) =ᵐ[volume] fun z => φ z • g z := by
    obtain ⟨k, hk⟩ := absorb _ φ.hasCompactSupport hφ
    refine ⟨k, hk, (read k).mono fun z hz => ?_⟩
    by_cases h : z ∈ tsupport (⇑φ)
    · simp only [hz (hk h)]
    · simp only [image_eq_zero_of_notMem_tsupport h, zero_smul]
  refine ⟨g, fun φ hφ => ?_, hasWeakDerivative_single.mpr fun φ hφ => ?_⟩
  · obtain ⟨k, -, eq⟩ := local_eq φ hφ
    exact (Lp.locallyL2 (U := U) (v k) φ hφ).ae_eq eq
  · obtain ⟨k, hk, eq⟩ := local_eq φ hφ
    rw [← integral_congr_ae eq]
    exact hasWeakDerivative_single.mp (weak k) φ (hk.trans (sub k))

end ThermalCrystals.Ground.LiftRegularity
