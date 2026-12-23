module

public import ThermalCrystals.Ground.IncrementBound
public import ThermalCrystals.Ground.CoordinateFamily
public import ThermalCrystals.Ground.TwoHoleTailDomination

/-!
# Multiplication by functions on the set outside the holes

Let `J` be a continuous function of the configuration that vanishes if an electron is in one of
the holes. For a continuous function `F` on the set of the other configurations, `J F` is a
continuous function of all configurations. Multiplication by it is a bounded operator that depends
linearly on `F` (`exteriorMult`).
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

section Extension

set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {s : Set X} [CompactSpace s]

open Classical in
/-- The product of `J` with a function on `s`, extended by zero. -/
def zeroExtend (J : C(X, ℝ)) (F : C(s, ℝ)) (x : X) : ℝ := if h : x ∈ s then J x * F ⟨x, h⟩ else 0

private theorem zeroExtend_of_mem (J : C(X, ℝ)) (F : C(s, ℝ)) {x : X} (h : x ∈ s) :
    zeroExtend J F x = J x * F ⟨x, h⟩ := dite_eq_left h

private theorem abs_zeroExtend_le (J : C(X, ℝ)) (F : C(s, ℝ)) (x : X) :
    |zeroExtend J F x| ≤ |J x| * ‖F‖ := by
  by_cases h : x ∈ s
  · rw [zeroExtend_of_mem J F h, abs_mul]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)
  · rw [zeroExtend, dite_eq_right h, abs_zero]
    positivity

theorem continuous_zeroExtend {J : C(X, ℝ)} (hJ : ∀ x ∉ s, J x = 0) (F : C(s, ℝ)) :
    Continuous (zeroExtend J F) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : J x = 0
  · have zero : zeroExtend J F x = 0 := by
      have := abs_zeroExtend_le J F x
      rw [hx, abs_zero, zero_mul] at this
      exact abs_nonpos_iff.mp this
    rw [ContinuousAt, zero]
    refine squeeze_zero_norm (fun y => abs_zeroExtend_le J F y) ?_
    have h : Continuous fun y => |J y| * ‖F‖ := by fun_prop
    simpa [hx] using h.tendsto x
  · have openO : IsOpen {y | J y ≠ 0} := isOpen_ne_fun J.continuous continuous_const
    have inside (y : {y | J y ≠ 0}) : y.val ∈ s := by_contra fun h => y.property (hJ _ h)
    refine ContinuousOn.continuousAt ?_ (openO.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : ({y | J y ≠ 0}.domRestrict (zeroExtend J F)) = fun y => J y.val * F
        ⟨y.val, inside y⟩ :=
      funext fun y => zeroExtend_of_mem J F (inside y)
    rw [eq]
    exact (J.continuous.comp continuous_subtype_val).mul
      (F.continuous.comp (continuous_subtype_val.subtype_mk _))

/-- The map `F ↦ J F`, with the value zero outside `s`. -/
def zeroExtension {J : C(X, ℝ)} (hJ : ∀ x ∉ s, J x = 0) : C(s, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun F => ⟨zeroExtend J F, continuous_zeroExtend hJ F⟩
      map_add' := fun F G => by
        ext x
        by_cases h : x ∈ s <;> simp [zeroExtend, h, mul_add]
      map_smul' := fun a F => by
        ext x
        by_cases h : x ∈ s <;> simp [zeroExtend, h, mul_left_comm] } ‖J‖ fun F => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    exact (abs_zeroExtend_le J F x).trans
      (mul_le_mul_of_nonneg_right (J.norm_coe_le_norm x) (norm_nonneg _))

theorem zeroExtension_of_mem {J : C(X, ℝ)} (hJ : ∀ x ∉ s, J x = 0) (F : C(s, ℝ)) {x : X}
    (h : x ∈ s) : zeroExtension hJ F x = J x * F ⟨x, h⟩ := zeroExtend_of_mem J F h

theorem zeroExtension_of_notMem {J : C(X, ℝ)} (hJ : ∀ x ∉ s, J x = 0) (F : C(s, ℝ)) {x : X}
    (h : x ∉ s) : zeroExtension hJ F x = 0 := dite_eq_right h

end Extension

section Column

attribute [local instance] InnerProductSpace.complexToReal

variable (S : Lattice) {n : ℕ}

/-- Multiplication by a function `g` of the configuration, as a real linear operator. -/
def symbolMult (g : Rep n) : ColumnSpace' S n →L[ℝ] ColumnSpace' S n :=
  (twoHoleColumnMult S g).restrictScalars ℝ

variable {S}

theorem symbolMult_ae (g : Rep n) (v : ColumnSpace' S n) :
    ⇑(symbolMult S g v) =ᵐ[twoTagColumnMeasure S n] fun p => (g p.2.2.2 : ℂ) * v p :=
  twoHoleColumnMult_ae g v

theorem norm_symbolMult_le {g : Rep n} {B : ℝ} (hB : 0 ≤ B) (bound : ∀ q, |g q| ≤ B) :
    ‖symbolMult S g‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [symbolMult_ae g v] with p h
  rw [h, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)

theorem symbolMult_mul (g h : Rep n) (v : ColumnSpace' S n) :
    symbolMult S (g * h) v = symbolMult S g (symbolMult S h v) :=
  congrArg (fun T => T v) (GroundCell.twoHoleColumnMult_mul S g h)

/-- The multiplication operator depends linearly on the function. -/
def symbolMultL (S : Lattice) (n : ℕ) :
    Rep n →L[ℝ] ColumnSpace' S n →L[ℝ] ColumnSpace' S n :=
  LinearMap.mkContinuous
    { toFun := symbolMult S
      map_add' := fun g h => by
        ext1 v
        refine Lp.ext ?_
        filter_upwards [symbolMult_ae (g + h) v, symbolMult_ae g v, symbolMult_ae h v,
          Lp.coeFn_add (symbolMult S g v) (symbolMult S h v)] with p a b c d
        refine a.trans (Eq.trans ?_ d.symm)
        rw [Pi.add_apply, b, c]
        simp [add_mul]
      map_smul' := fun r g => by
        ext1 v
        refine Lp.ext ?_
        filter_upwards [symbolMult_ae (r • g) v, symbolMult_ae g v,
          Lp.coeFn_smul (r : ℂ) (symbolMult S g v)] with p a b d
        refine a.trans (Eq.trans ?_ d.symm)
        rw [Pi.smul_apply, b]
        simp [mul_assoc] } 1 fun g => by
    rw [one_mul]
    exact norm_symbolMult_le (norm_nonneg g) g.norm_coe_le_norm

variable {s : Set (SectorConfig n)} [CompactSpace s] {J : Rep n}

/-- Multiplication by `J F` for a function `F` on the set outside the holes. -/
def exteriorMult (S : Lattice) (hJ : ∀ q ∉ s, J q = 0) :
    C(s, ℝ) →L[ℝ] ColumnSpace' S n →L[ℝ] ColumnSpace' S n :=
  (symbolMultL S n).comp (zeroExtension hJ)

theorem exteriorMult_apply (hJ : ∀ q ∉ s, J q = 0) (F : C(s, ℝ)) :
    exteriorMult S hJ F = symbolMult S (zeroExtension hJ F) := rfl

theorem norm_exteriorMult_le (hJ : ∀ q ∉ s, J q = 0) (F : C(s, ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ q : s, |J q.val * F q| ≤ B) : ‖exteriorMult S hJ F‖ ≤ B := by
  refine norm_symbolMult_le (g := zeroExtension hJ F) hB fun q => ?_
  by_cases h : q ∈ s
  · rw [zeroExtension_of_mem hJ F h]
    exact bound ⟨q, h⟩
  · rwa [zeroExtension_of_notMem hJ F h, abs_zero]

/-- If `g J = J' g'` outside the holes, then multiplication by `g` after `J F` is multiplication
by `J' F` after `g'`. -/
theorem symbolMult_exteriorMult {g g' J' : Rep n} (hJ : ∀ q ∉ s, J q = 0) (hJ' : ∀ q ∉ s, J' q = 0)
    (eq : ∀ q ∈ s, g q * J q = J' q * g' q) (F : C(s, ℝ)) (v : ColumnSpace' S n) :
    symbolMult S g (exteriorMult S hJ F v) = exteriorMult S hJ' F (symbolMult S g' v) := by
  rw [exteriorMult_apply, exteriorMult_apply, ← symbolMult_mul, ← symbolMult_mul]
  have same : g * zeroExtension hJ F = zeroExtension hJ' F * g' := by
    ext q
    by_cases h : q ∈ s
    · rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, zeroExtension_of_mem hJ F h,
        zeroExtension_of_mem hJ' F h, ← mul_assoc, eq q h]
      ring
    · rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, zeroExtension_of_notMem hJ F h,
        zeroExtension_of_notMem hJ' F h, mul_zero, zero_mul]
  rw [same]

end Column

end ThermalCrystals.Ground
