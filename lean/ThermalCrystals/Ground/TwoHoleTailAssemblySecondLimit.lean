import ThermalCrystals.Ground.TwoHoleTailAssemblyYLayer
import ThermalCrystals.Ground.TwoHoleTailAssemblyExport
import ThermalCrystals.Ground.TwoHoleTailAssemblyWeakClosed
import ThermalCrystals.Ground.GenericAngularTransverseDomain
import Mathlib.Topology.Bases

/-!
# Identifying the second y-limit

The first y-derivative, realized as a column in the full transverse graph, already
has a y-gradient. DifferenceQuotientBound pays for its plain second difference quotient. The checked
first-order weak limit then identifies it with the chosen y-slot of that gradient.

The energy transfer is per column and per pad. It is therefore enough to take the
subsequence for that column: all the quotient bounds are valid at every step.
The only shift hypothesis is the actual equality of kinetic quotient columns
with the plain shifts. Nothing here asserts that equality for the physical cuts.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

section Identify

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [TopologicalSpace.SeparableSpace B]

private abbrev SmoothYTest :=
  {φ : Phys → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}

private def smoothYPair (φ : SmoothYTest) : Lp B 2 μ →L[ℂ] B :=
  let hf : MemLp φ.val 2 μ := φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2
  (ContinuousLinearMap.lsmul ℂ ℂ (E := B)).lpPairing μ 2 2
    ((Complex.ofRealCLM.comp_memLp' hf).toLp (Complex.ofRealCLM ∘ φ.val))

private theorem smoothYPair_apply (φ : SmoothYTest) (u : Lp B 2 μ) :
    smoothYPair φ u = ∫ y, φ.val y • u y := by
  rw [smoothYPair, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(Complex.ofRealCLM.comp_memLp'
    (φ.property.1.continuous.memLp_of_hasCompactSupport φ.property.2 : MemLp φ.val 2 μ)).coeFn_toLp] with y hy
  rw [hy]
  exact Complex.coe_smul ..

/-- Equality tested by every smooth compactly supported y-test, with an exceptional
x-set allowed to depend on the test, determines the iterated L² column. -/
theorem eq_of_ae_smoothY_tests (V W : Lp (Lp B 2 μ) 2 μ)
    (h : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ᵐ x ∂μ, (∫ y, φ y • V x y) = ∫ y, φ y • W x y) : V = W := by
  have hFact : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Lp B 2 μ) := Lp.SecondCountableTopology
  let U (φ : SmoothYTest) : Set (Lp B 2 μ) := {w | smoothYPair φ w ≠ 0}
  have hU (φ : SmoothYTest) : IsOpen (U φ) :=
    (isClosed_singleton.preimage (smoothYPair (B := B) φ).continuous).isOpen_compl
  obtain ⟨S, hS, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  letI : Countable S := hS.to_subtype
  have hpair (φ : S) : ∀ᵐ x ∂μ, smoothYPair φ.val (V x) = smoothYPair φ.val (W x) := by
    simpa only [smoothYPair_apply] using h φ.val.val φ.val.property.1 φ.val.property.2
  apply Lp.ext
  filter_upwards [ae_all_iff.2 hpair] with x hx
  by_contra hne
  have hsep : V x - W x ∈ ⋃ φ, U φ := by
    by_contra hn
    have hall (φ : SmoothYTest) : smoothYPair φ (V x) = smoothYPair φ (W x) := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      by_contra hp
      exact hn (mem_iUnion.mpr ⟨φ, hp⟩)
    apply hne
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (V x)).locallyIntegrable (by norm_num))
      ((Lp.memLp (W x)).locallyIntegrable (by norm_num))
    intro φ hd hc
    simpa only [smoothYPair_apply] using hall ⟨φ, hd, hc⟩
  rw [← hcover] at hsep
  obtain ⟨φ, hφ⟩ := mem_iUnion.mp hsep
  obtain ⟨hφS, hφneq⟩ := mem_iUnion.mp hφ
  exact hφneq (by rw [map_sub, hx ⟨φ, hφS⟩, sub_self])

/-- DifferenceQuotientBound and the generic first-order limit, with the weak limit identified from a
prescribed slicewise weak y-derivative. -/
theorem yQuot_weakTo_of_slice_derivative (W D : Lp (Lp B 2 μ) 2 μ) (i : Fin 3)
    (hw : ∀ᵐ x ∂μ, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • W x y = -∫ y, φ y • D x y)
    (step : ℕ → ℝ) (hstep : ∀ m, step m ≠ 0) (hstep₁ : ∀ m, |step m| ≤ 1)
    (hlim : Tendsto step atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ WeakTo (fun m => (yQuot i (step (ψ m))).compLp W) D := by
  have hM (m : ℕ) : (∫ x, ‖yQuot i (step m) (W x)‖^2) ≤ ∫ x, ‖D x‖^2 := by
    simpa only [yQuot_apply] using slice_diffQuot_le W D i hw (step m) (hstep m)
  obtain ⟨D', _, hD', ψ, hψ, hWeak⟩ := yQuot_weakTo W i
    (integral_nonneg fun _ => sq_nonneg _) step hstep hstep₁ hlim hM
  have he : D' = D := by
    apply eq_of_ae_smoothY_tests
    intro φ hφ hc
    filter_upwards [hD' φ hφ hc, hw] with x hx hx'
    exact neg_injective (hx.symm.trans (hx' φ hφ hc))
  exact ⟨ψ, hψ, he ▸ hWeak⟩

end Identify

namespace TransverseDomain

variable {B Q : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [TopologicalSpace.SeparableSpace B] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]

/-- A coordinate test picks the corresponding derivative, without unfolding a chart. -/
private theorem single_axis_sum {K : Type*} [AddCommMonoid K] [Module ℝ K]
    (i : Fin 3) (g : Fin 3 → K) :
    (∑ j, (EuclideanSpace.single i (1 : ℝ)) j • g j) = g i := by
  have coord (j : Fin 3) : (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
    simp only [EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [coord j, if_neg hji, zero_smul])
    (by simp)]
  rw [coord i, if_pos rfl, one_smul]

/-- Pass an arbitrary Hilbert-valued y-gradient through two L² fibre maps. -/
private theorem slice_axis_compLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : F →L[ℂ] Lp B 2 μ) (D : Fin 3 → F →L[ℂ] Lp B 2 μ)
    (hweak : ∀ f, HasHilbertWeakGradient (fun y => V f y) (fun j y => D j f y))
    (W : Lp F 2 μ) (i : Fin 3) :
    ∀ᵐ x ∂μ, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • V.compLp W x y) =
        -∫ y, φ y • (D i).compLp W x y := by
  filter_upwards [V.coeFn_compLp' W, (D i).coeFn_compLp' W] with x hx hy
  intro φ hφ hc
  rw [hx, hy]
  have hw : (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • V (W x) y) =
      -∫ y, φ y • ∑ j, (EuclideanSpace.single i (1 : ℝ)) j • D j (W x) y :=
    hweak (W x) φ hφ hc (EuclideanSpace.single i 1)
  rw [hw]
  exact congrArg Neg.neg (integral_congr_ae (.of_forall fun y =>
    congrArg (fun b : B => φ y • b) (single_axis_sum i (fun j => D j (W x) y))))

/-- The next plain quotient of a full chart-graph column converges weakly along a
subsequence to its actual transverse derivative slot. Apply to the first derivative
column for the second-order route B. -/
theorem chart_yQuot_weakTo {E : Q →L[ℂ] Lp B 2 μ} (hinj : Function.Injective E)
    (W : Lp (graph E) 2 μ) (i : Fin 3) (step : ℕ → ℝ) (hstep : ∀ m, step m ≠ 0)
    (hstep₁ : ∀ m, |step m| ≤ 1) (hlim : Tendsto step atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      WeakTo (fun m => (yQuot i (step (ψ m))).compLp ((chart E hinj).kinetic.compLp W))
        (((chart E hinj).dy i).compLp W) := by
  let V : graph E →L[ℂ] Lp B 2 μ := (chart E hinj).kinetic
  let D : Fin 3 → graph E →L[ℂ] Lp B 2 μ := (chart E hinj).dy
  have weak : ∀ f : graph E, HasHilbertWeakGradient (fun y => V f y) (fun j y => D j f y) := by
    intro f
    have hkin : V f = E ((chart E hinj).spectator f) := rfl
    rw [hkin]
    exact chart_weak E hinj f
  have hslice := slice_axis_compLp V D weak W i
  exact yQuot_weakTo_of_slice_derivative (V.compLp W) ((D i).compLp W) i
    hslice step hstep hstep₁ hlim

end TransverseDomain

end ThermalCrystals.Ground.ColumnEngine
