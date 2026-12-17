import ThermalCrystals.Defs
import Common.C2WeakGradient

/-!
# Shared local H² interface for scalar Euclidean readouts

Weak coordinate derivatives on open subsets of physical three-space. The scalar may be real or complex. Every derivative in
the data is in L² of the same restricted volume measure. The norm includes
the function, all three first derivatives and all nine second derivatives.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
namespace ThermalCrystals

variable {𝕜 : Type*} [RCLike 𝕜]

/-- An L² weak coordinate derivative, tested by real compact smooth functions.
The support condition and the two L² hypotheses make both integrals honest. -/
def HasWeakPartialOn (f g : Phys → 𝕜) (U : Set Phys) (i : Fin 3) : Prop :=
  MemLp f 2 (volume.restrict U) ∧ MemLp g 2 (volume.restrict U) ∧
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) • f x) =
        -(∫ x, φ x • g x)

/-- Actual local H² data, rather than formal derivatives evaluated at a
nondifferentiable representative. -/
structure H2Data (f : Phys → 𝕜) (U : Set Phys) where
  isOpen : IsOpen U
  first : Fin 3 → Phys → 𝕜
  second : Fin 3 → Fin 3 → Phys → 𝕜
  memL2 : MemLp f 2 (volume.restrict U)
  firstL2 : ∀ i, MemLp (first i) 2 (volume.restrict U)
  secondL2 : ∀ i j, MemLp (second i j) 2 (volume.restrict U)
  weak_first : ∀ i, HasWeakPartialOn f (first i) U i
  weak_second : ∀ i j, HasWeakPartialOn (first i) (second i j) U j

/-- The sum version of the H² norm, using actual L² quotient norms. -/
def H2Data.norm {f : Phys → 𝕜} {U : Set Phys} (d : H2Data f U) : ℝ :=
  ‖d.memL2.toLp f‖ + (∑ i, ‖(d.firstL2 i).toLp (d.first i)‖) +
    (∑ i, ∑ j, ‖(d.secondL2 i j).toLp (d.second i j)‖)

/-- Local H² on an open set, shared by the adjoint and smoothing nodes. -/
def MemH2On (f : Phys → 𝕜) (U : Set Phys) : Prop := Nonempty (H2Data f U)

/-- Local H² norm as the infimum over genuine derivative witnesses. Use only
with MemH2On: without a witness the real empty infimum is a junk value. On an
open set weak derivatives are a.e. unique, so all data have the same norm. -/
def h2NormOn (f : Phys → 𝕜) (U : Set Phys) : ℝ := sInf (Set.range (H2Data.norm (f := f) (U := U)))

theorem H2Data.norm_nonneg {f : Phys → 𝕜} {U : Set Phys} (d : H2Data f U) :
    0 ≤ d.norm := by
  unfold H2Data.norm
  positivity

theorem MemH2On.memLp {f : Phys → 𝕜} {U : Set Phys} (h : MemH2On f U) :
    MemLp f 2 (volume.restrict U) := h.some.memL2

theorem h2NormOn_nonneg {f : Phys → 𝕜} {U : Set Phys} (h : MemH2On f U) :
    0 ≤ h2NormOn f U := by
  apply le_csInf (Set.range_nonempty_iff_nonempty.mpr h)
  rintro t ⟨d, rfl⟩
  exact d.norm_nonneg

theorem h2NormOn_le {f : Phys → 𝕜} {U : Set Phys} (d : H2Data f U) :
    h2NormOn f U ≤ d.norm := by
  apply csInf_le
  · exact ⟨0, by rintro t ⟨e, rfl⟩; exact e.norm_nonneg⟩
  · exact ⟨d, rfl⟩

/-- The zeroth derivative is controlled by the chosen local H² norm. -/
theorem l2Norm_le_h2NormOn {f : Phys → 𝕜} {U : Set Phys} (h : MemH2On f U) :
    ‖h.memLp.toLp f‖ ≤ h2NormOn f U := by
  apply le_csInf (Set.range_nonempty_iff_nonempty.mpr h)
  rintro t ⟨d, rfl⟩
  change ‖d.memL2.toLp f‖ ≤ d.norm
  unfold H2Data.norm
  have h1 : 0 ≤ ∑ i, ‖(d.firstL2 i).toLp (d.first i)‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h2 : 0 ≤ ∑ i, ∑ j, ‖(d.secondL2 i j).toLp (d.second i j)‖ :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  linarith


/-- Constants have zero weak partials, including for complex scalars. -/
theorem HasWeakPartialOn.const (c : 𝕜) {U : Set Phys}
    (hc : MemLp (fun _ : Phys => c) 2 (volume.restrict U)) (i : Fin 3) :
    HasWeakPartialOn (fun _ => c) (fun _ => 0) U i := by
  refine ⟨hc, MemLp.zero, ?_⟩
  intro φ hφ hcs _
  have hz : (∫ x, fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) = 0 := by
    have hh := RealAnalysis.C2WeakGradient.classical_hasWeakGradient
      (f := fun _ : Phys => (1 : ℝ)) contDiff_const φ hφ hcs
      (EuclideanSpace.basisFun (Fin 3) ℝ i)
    simpa using hh
  rw [integral_smul_const, hz]
  simp

/-- Genuine constant H² data on any open set where the constant is square integrable. -/
def H2Data.const (c : 𝕜) {U : Set Phys} (hU : IsOpen U)
    (hc : MemLp (fun _ : Phys => c) 2 (volume.restrict U)) :
    H2Data (fun _ => c) U where
  isOpen := hU
  first := fun _ _ => 0
  second := fun _ _ _ => 0
  memL2 := hc
  firstL2 := fun _ => MemLp.zero
  secondL2 := fun _ _ => MemLp.zero
  weak_first := HasWeakPartialOn.const c hc
  weak_second := fun _ => HasWeakPartialOn.const 0 MemLp.zero

/-- The constant-data norm contains exactly its nonzero zeroth-order term. -/
theorem H2Data.const_norm (c : 𝕜) {U : Set Phys} (hU : IsOpen U)
    (hc : MemLp (fun _ : Phys => c) 2 (volume.restrict U)) :
    (H2Data.const c hU hc).norm = ‖hc.toLp (fun _ => c)‖ := by
  simp [H2Data.norm, H2Data.const]

/-- The infimum norm agrees with the actual constant data, so the norm does not
collapse to zero merely because an infimum was used. -/
theorem h2NormOn_const (c : 𝕜) {U : Set Phys} (hU : IsOpen U)
    (hc : MemLp (fun _ : Phys => c) 2 (volume.restrict U)) :
    h2NormOn (fun _ : Phys => c) U = ‖hc.toLp (fun _ => c)‖ := by
  have hh : MemH2On (fun _ : Phys => c) U := ⟨H2Data.const c hU hc⟩
  apply le_antisymm
  · exact (h2NormOn_le (H2Data.const c hU hc)).trans_eq (H2Data.const_norm c hU hc)
  · exact l2Norm_le_h2NormOn hh


/-- Restricted-a.e. changes preserve local weak partials. The test and its
derivative vanish outside U, so no values outside the local domain enter. -/
theorem HasWeakPartialOn.congr_ae {f f' g g' : Phys → 𝕜} {U : Set Phys} {i : Fin 3}
    (h : HasWeakPartialOn f g U i) (hU : IsOpen U)
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g') :
    HasWeakPartialOn f' g' U i := by
  refine ⟨MemLp.ae_eq hf h.1, MemLp.ae_eq hg h.2.1, ?_⟩
  intro φ hφ hc hs
  have hf0 : ∀ᵐ x ∂volume, x ∈ U → f x = f' x := (ae_restrict_iff' hU.measurableSet).mp hf
  have hg0 : ∀ᵐ x ∂volume, x ∈ U → g x = g' x := (ae_restrict_iff' hU.measurableSet).mp hg
  have hl : (fun x => fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) • f x) =ᵐ[volume]
      (fun x => fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) • f' x) := by
    filter_upwards [hf0] with x hx
    by_cases hxU : x ∈ U
    · rw [hx hxU]
    · have hn : x ∉ tsupport φ := fun hx => hxU (hs hx)
      have hd : x ∉ tsupport (fun y : Phys => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
        fun hx => hn (tsupport_fderiv_apply_subset ℝ _ hx)
      have hz : fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (f := fun y : Phys => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 3) ℝ i)) (x := x) hd
      rw [hz, zero_smul, zero_smul]
  have hr : (fun x => φ x • g x) =ᵐ[volume] (fun x => φ x • g' x) := by
    filter_upwards [hg0] with x hx
    by_cases hxU : x ∈ U
    · rw [hx hxU]
    · rw [image_eq_zero_of_notMem_tsupport (fun hx => hxU (hs hx)), zero_smul, zero_smul]
  rw [← integral_congr_ae hl, ← integral_congr_ae hr]
  exact h.2.2 φ hφ hc hs

/-- Restriction to a smaller open set preserves a local weak partial. -/
theorem HasWeakPartialOn.restrict {f g : Phys → 𝕜} {U V : Set Phys} {i : Fin 3}
    (h : HasWeakPartialOn f g U i) (hVU : V ⊆ U) : HasWeakPartialOn f g V i := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono_set _ hVU),
    h.2.1.mono_measure (Measure.restrict_mono_set _ hVU), ?_⟩
  intro φ hφ hc hs
  exact h.2.2 φ hφ hc (hs.trans hVU)

/-- Transport only the original function to an a.e.-equal representative. -/
def H2Data.congr_ae {f f' : Phys → 𝕜} {U : Set Phys} (d : H2Data f U)
    (hf : f =ᵐ[volume.restrict U] f') : H2Data f' U where
  isOpen := d.isOpen
  first := d.first
  second := d.second
  memL2 := MemLp.ae_eq hf d.memL2
  firstL2 := d.firstL2
  secondL2 := d.secondL2
  weak_first := fun i => (d.weak_first i).congr_ae d.isOpen hf Filter.EventuallyEq.rfl
  weak_second := d.weak_second

theorem H2Data.congr_ae_norm {f f' : Phys → 𝕜} {U : Set Phys} (d : H2Data f U)
    (hf : f =ᵐ[volume.restrict U] f') : (d.congr_ae hf).norm = d.norm := by
  simp only [H2Data.norm, H2Data.congr_ae, Lp.norm_toLp]
  rw [eLpNorm_congr_ae hf]

/-- Restrict actual H² derivative data to a smaller open set. -/
def H2Data.restrict {f : Phys → 𝕜} {U V : Set Phys} (d : H2Data f U)
    (hV : IsOpen V) (hVU : V ⊆ U) : H2Data f V where
  isOpen := hV
  first := d.first
  second := d.second
  memL2 := d.memL2.mono_measure (Measure.restrict_mono_set _ hVU)
  firstL2 := fun i => (d.firstL2 i).mono_measure (Measure.restrict_mono_set _ hVU)
  secondL2 := fun i j => (d.secondL2 i j).mono_measure (Measure.restrict_mono_set _ hVU)
  weak_first := fun i => (d.weak_first i).restrict hVU
  weak_second := fun i j => (d.weak_second i j).restrict hVU

/-- The L² norm of one function decreases under measure restriction. -/
theorem norm_toLp_mono_measure {μ ν : Measure Phys} {f : Phys → 𝕜}
    (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) (hμν : μ ≤ ν) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_measure f hμν)

theorem H2Data.restrict_norm_le {f : Phys → 𝕜} {U V : Set Phys} (d : H2Data f U)
    (hV : IsOpen V) (hVU : V ⊆ U) : (d.restrict hV hVU).norm ≤ d.norm := by
  unfold H2Data.norm
  apply add_le_add
  · apply add_le_add
    · exact norm_toLp_mono_measure _ d.memL2 (Measure.restrict_mono_set _ hVU)
    · exact Finset.sum_le_sum (fun i _ =>
        norm_toLp_mono_measure _ (d.firstL2 i) (Measure.restrict_mono_set _ hVU))
  · exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      norm_toLp_mono_measure _ (d.secondL2 i j) (Measure.restrict_mono_set _ hVU)))

end ThermalCrystals
