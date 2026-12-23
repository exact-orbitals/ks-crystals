module

public import ThermalCrystals.Defs
public import Common.WeakGradient

/-!
# The Sobolev space `H²` of an open set in `ℝ³`

Weak partial derivatives of real or complex functions on an open set, and the `H²` norm as the sum
of the `L²` norms of the function, its three first derivatives and its nine second derivatives.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The function `g ∈ L²(U)` is the weak partial derivative of `f ∈ L²(U)` in the direction `i`.
-/
def HasWeakPartialOn (f g : Phys → 𝕜) (U : Set Phys) (i : Fin 3) : Prop :=
  MemLp f 2 (volume.restrict U) ∧ MemLp g 2 (volume.restrict U) ∧
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) • f x) =
        -(∫ x, φ x • g x)

/-- Weak first and second partial derivatives of `f` in `L²(U)`. -/
structure H2Data (f : Phys → 𝕜) (U : Set Phys) where
  isOpen : IsOpen U
  first : Fin 3 → Phys → 𝕜
  second : Fin 3 → Fin 3 → Phys → 𝕜
  memL2 : MemLp f 2 (volume.restrict U)
  firstL2 : ∀ i, MemLp (first i) 2 (volume.restrict U)
  secondL2 : ∀ i j, MemLp (second i j) 2 (volume.restrict U)
  weak_first : ∀ i, HasWeakPartialOn f (first i) U i
  weak_second : ∀ i j, HasWeakPartialOn (first i) (second i j) U j

/-- The sum of the `L²(U)` norms of the function and of these first and second derivatives. -/
def H2Data.norm {f : Phys → 𝕜} {U : Set Phys} (d : H2Data f U) : ℝ :=
  ‖d.memL2.toLp f‖ + (∑ i, ‖(d.firstL2 i).toLp (d.first i)‖) +
    (∑ i, ∑ j, ‖(d.secondL2 i j).toLp (d.second i j)‖)

/-- The function `f` belongs to `H²(U)`. -/
def MemH2On (f : Phys → 𝕜) (U : Set Phys) : Prop := Nonempty (H2Data f U)

/-- The `H²(U)` norm of `f`. It is meaningful for `f ∈ H²(U)`. -/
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

/-- The `L²` norm is at most the `H²` norm. -/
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

/-- Weak partial derivatives do not change on null sets. -/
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

/-- The same derivatives for a function that agrees with `f` almost everywhere on `U`. -/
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

end ThermalCrystals
