module

public import ThermalCrystals.ForceBalanceGibbsStressSum
public import ThermalCrystals.ForceBalanceTagSquareLaw
public import ThermalCrystals.TagFold
public import ThermalCrystals.ForceBalanceModeEquation
public import ThermalCrystals.GibbsShortRangeSlices
public import ThermalCrystals.QuotientCovGradient
public import ThermalCrystals.FourierCoefficients
public import ThermalCrystals.L2Norm

/-!
# The force identity for a weighted family of eigenfunctions

A state is given by weights `p t` of the levels and, for each level `t` and electron `i`, a
function `φ t i`: the eigenfunction itself, or its part in which electron `i` has a given spin.
These functions need no exchange symmetry. `IsFoldedDensity p φ d U` says that the electrons of
this state, folded into a primitive cell, have density `d ≤ U`. Then every Fourier coefficient of
the force identity holds with the nuclear force moved to the left (`family_force_identity`).

The nuclear potential is only square integrable. Its force is a sum over the levels because the
current of the state is a bounded functional on `L²` of the cell, known from its values on the
Fourier modes, where it is the gradient of the density. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance

/-! ## The folded density of a weighted family -/

variable {L : Lattice} {M : NeutralMotif L} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "Sl" => L.supercell l hl
local notation "H" => SpaceSpinL2 (L.supercell l hl) (M.q*l^3)
local notation "μN" => fermionConfigMeasure (L.supercell l hl) (M.q*l^3)

/-- An integral against the folded law of `|u|²` is an integral over configurations. -/
theorem tagSquareLaw_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (i : Fin N) (u : H) {f : Cell → X} (hf : AEStronglyMeasurable f μcell) :
    (Integrable f (tagSquareLaw L hl i u) ↔ Integrable (fun x => ‖u x‖^2 • f (l • (x i).1)) μN) ∧
      ∫ y, f y ∂tagSquareLaw L hl i u = ∫ x, ‖u x‖^2 • f (l • (x i).1) ∂μN := by
  have mu : Measurable fun x => ENNReal.ofReal (‖u x‖^2) :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have mt : Measurable fun x : SectorConfig N => l • (x i).1 := by fun_prop
  have ac : tagSquareLaw L hl i u ≪ μcell := by
    rw [(tagSquareLaw_data L hl i u).1]
    exact withDensity_absolutelyContinuous _ _
  have hf' := hf.mono_ac ac
  have fin : ∀ᵐ x ∂μN, ENNReal.ofReal (‖u x‖^2) < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  unfold tagSquareLaw at hf' ⊢
  let F (x : SectorConfig N) := f (l • (x i).1)
  constructor
  · refine (integrable_map_measure hf' mt.aemeasurable).trans ?_
    refine (integrable_withDensity_iff_integrable_smul' (g := F) mu fin).trans ?_
    simp only [F, ENNReal.toReal_ofReal (sq_nonneg _)]
  · refine (integral_map mt.aemeasurable hf').trans ?_
    refine (integral_withDensity_eq_integral_toReal_smul mu fin F).trans ?_
    simp only [F, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The folded law of weighted levels `ψ t`, where electron `i` is counted on the set `A i`, is that
of the family of the parts `φ t i` of the levels on these sets. -/
theorem folded_law_levels {c : ℝ} (hc : 0 ≤ c) (p : ℕ → ℝ) {ψ : ℕ → H} {φ : ℕ → Fin N → H}
    {A : Fin N → Set (SectorConfig N)} (hA : ∀ i, MeasurableSet (A i))
    (part : ∀ t i, φ t i =ᵐ[μN] (A i).indicator (ψ t)) :
    ENNReal.ofReal c • ∑ i : Fin N, Measure.map (fun x => l • (x i).1)
        ((Measure.sum fun t => ENNReal.ofReal (p t) • (fermionConfigMeasure (L.supercell l hl) N).withDensity
          (fun x => ENNReal.ofReal (‖ψ t x‖^2))).restrict (A i)) =
      Measure.sum fun t => ENNReal.ofReal (c * p t) • ∑ i : Fin N, tagSquareLaw L hl i (φ t i) := by
  have fold (i : Fin N) : Measurable (fun x : SectorConfig N => l • (x i).1) := by fun_prop
  have one (t : ℕ) (i : Fin N) : tagSquareLaw L hl i (φ t i) =
      Measure.map (fun x => l • (x i).1)
        (((fermionConfigMeasure (L.supercell l hl) N).withDensity
          (fun x => ENNReal.ofReal (‖ψ t x‖^2))).restrict (A i)) := by
    rw [tagSquareLaw, restrict_withDensity (hA i), ← withDensity_indicator (hA i)]
    congr 1
    refine withDensity_congr_ae ((part t i).mono fun x hx => ?_)
    by_cases h : x ∈ A i <;> simp [hx, h]
  ext s hs
  rw [Measure.sum_apply _ hs, smul_apply, sum_apply]
  simp only [one, Measure.restrict_sum _ (hA _), Measure.restrict_smul, Measure.map_apply (fold _) hs,
    Measure.sum_apply _ (fold _ hs), smul_apply, sum_apply, smul_eq_mul]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [ENNReal.ofReal_mul hc, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

/-- The electrons of the state with weights `p t` and columns `φ t i`, folded into a primitive cell,
have the density `d` per physical volume, and `d ≤ U`. -/
structure IsFoldedDensity (p : ℕ → ℝ) (φ : ℕ → Fin (M.q*l^3) → SpaceSpinL2 (L.supercell l hl) (M.q*l^3))
    (d : Cell → ℝ) (U : ℝ) : Prop where
  weight_nonneg : ∀ t, 0 ≤ p t
  measurable : Measurable d
  nonneg : ∀ y, 0 ≤ d y
  le : ∀ᵐ y ∂μcell, d y ≤ U
  law : (cellMeasure L).withDensity (fun y => ENNReal.ofReal (d y)) =
    Measure.sum fun t => ENNReal.ofReal (p t) • ∑ i, tagSquareLaw L hl i (φ t i)

/-- The integral against the density, as a sum over the levels. -/
theorem IsFoldedDensity.observable {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : Cell → X} (hf : Integrable f μcell) :
    (∀ t, p t ≠ 0 → ∀ i, Integrable (fun x => ‖φ t i x‖^2 • f (l • (x i).1)) μN) ∧
      HasSum (fun t => p t • ∑ i : Fin N, ∫ x, ‖φ t i x‖^2 • f (l • (x i).1) ∂μN)
        (L.vol • ∫ y, d y • f y ∂μcell) := by
  let P (t : ℕ) := ENNReal.ofReal (p t) • ∑ i : Fin N, tagSquareLaw L hl i (φ t i)
  have le : (cellMeasure L).withDensity (fun y => ENNReal.ofReal (d y)) ≤
      (ENNReal.ofReal U * ENNReal.ofReal L.vol) • μcell := by
    refine (withDensity_mono (g := fun _ => ENNReal.ofReal U) ?_).trans ?_
    · exact Measure.ae_smul_measure (h.le.mono fun y hy => ENNReal.ofReal_le_ofReal hy) _
    · rw [withDensity_const, cellMeasure, smul_smul]
  have value : ∫ y, f y ∂(cellMeasure L).withDensity (fun y => ENNReal.ofReal (d y)) =
      L.vol • ∫ y, d y • f y ∂μcell := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ h.measurable.ennreal_ofReal.aemeasurable
        (.of_forall fun _ => ENNReal.ofReal_lt_top), cellMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (vol_pos L).le]
    simp only [ENNReal.toReal_ofReal (h.nonneg _)]
  have hi := (hf.smul_measure (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).mono_measure le
  rw [h.law] at hi
  have each t (ht : p t ≠ 0) : ∀ i ∈ Finset.univ, Integrable f (tagSquareLaw L hl i (φ t i)) :=
    integrable_finsetSum_measure.mp ((integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr ((h.weight_nonneg t).lt_of_ne' ht)) ENNReal.ofReal_ne_top).mp
        (hi.mono_measure (Measure.le_sum P t)))
  refine ⟨fun t ht i => (tagSquareLaw_integral i _ hf.1).1.mp (each t ht i (Finset.mem_univ i)), ?_⟩
  rw [← value, h.law]
  refine (hasSum_integral_measure hi).congr_fun fun t => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h.weight_nonneg t)]
  rcases eq_or_ne (p t) 0 with ht | ht
  · simp [ht]
  rw [integral_finsetSum_measure (each t ht)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (tagSquareLaw_integral i _ hf.1).2.symm)

/-! ## The current of a weighted family -/

theorem cell_norm_square (F : Lp ℂ 2 μcell) : ∫ y, ‖F y‖^2 ∂μcell = ‖F‖^2 := calc
  _ = ∫ y, (inner ℂ (F y) (F y)).re ∂μcell :=
    integral_congr_ae (.of_forall fun _ => (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm)
  _ = (inner ℂ F F).re := integral_re (L2.integrable_inner (𝕜 := ℂ) F F)
  _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) F

/-- The first variation of the folded density of a weighted family of columns, tested against
`f`. Here `D t i` is the derivative of the column `φ t i`. -/
def foldedCurrent (p : ℕ → ℝ) (φ D : ℕ → Fin N → H) (f : Cell → ℂ) (t : ℕ) : ℂ :=
  p t * ∑ i : Fin N, ∫ x, f (l • (x i).1) * (conj (D t i x)*φ t i x + conj (φ t i x)*D t i x) ∂μN

/-- The current of a family with bounded density is defined and bounded for every `L²` test. -/
theorem IsFoldedDensity.current_le {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) (D : ℕ → Fin N → H) {f : Cell → ℂ} (hf : MemLp f 2 μcell) (t : ℕ) :
    (p t ≠ 0 → ∀ i, Integrable (fun x => f (l • (x i).1) *
      (conj (D t i x)*φ t i x + conj (φ t i x)*D t i x)) μN) ∧
    ‖foldedCurrent p φ D f t‖ ≤
      p t • ∑ i : Fin N, ∫ x, ‖φ t i x‖^2 • ‖f (l • (x i).1)‖^2 ∂μN + p t * ∑ i, ‖D t i‖^2 := by
  rcases eq_or_ne (p t) 0 with ht | ht
  · simp [foldedCurrent, ht]
  have energy : ∀ i, Integrable (fun x => ‖φ t i x‖^2 • ‖f (l • (x i).1)‖^2) μN :=
    (h.observable (f := fun y => ‖f y‖^2)
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)).1 t ht
  have sq (i : Fin N) : Integrable (fun x => ‖D t i x‖^2) μN :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have bound (i : Fin N) (x : SectorConfig N) :
      ‖f (l • (x i).1) * (conj (D t i x)*φ t i x + conj (φ t i x)*D t i x)‖ ≤
        ‖φ t i x‖^2 • ‖f (l • (x i).1)‖^2 + ‖D t i x‖^2 := by
    have := norm_add_le (conj (D t i x)*φ t i x) (conj (φ t i x)*D t i x)
    simp only [norm_mul, RCLike.norm_conj] at this
    simp only [norm_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg (f (l • (x i).1))),
      sq_nonneg (‖φ t i x‖*‖f (l • (x i).1)‖ - ‖D t i x‖)]
  constructor
  · intro _ i
    exact ((energy i).add (sq i)).mono'
      ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving (tag_fold_qmp (L := L) (M := M) (hl := hl) i)).mul
        (((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)).add
          ((Lp.aestronglyMeasurable _).star.mul (Lp.aestronglyMeasurable _)))) (.of_forall (bound i))
  · have each (i : Fin N) :
        ‖∫ x, f (l • (x i).1) * (conj (D t i x)*φ t i x + conj (φ t i x)*D t i x) ∂μN‖ ≤
          ∫ x, ‖φ t i x‖^2 • ‖f (l • (x i).1)‖^2 ∂μN + ‖D t i‖^2 := by
      rw [← integral_norm_sq_Lp, ← integral_add (energy i) (sq i)]
      exact norm_integral_le_of_norm_le ((energy i).add (sq i)) (.of_forall (bound i))
    rw [foldedCurrent, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.weight_nonneg t), smul_eq_mul, ← mul_add,
      ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ => each i) (h.weight_nonneg t)

theorem foldedCurrent_congr {p : ℕ → ℝ} {φ D : ℕ → Fin N → H} {f f' : Cell → ℂ} (h : f =ᵐ[μcell] f') :
    foldedCurrent p φ D f = foldedCurrent p φ D f' := by
  funext t
  unfold foldedCurrent
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  apply integral_congr_ae
  filter_upwards [(tag_fold_qmp (L := L) (M := M) (hl := hl) i).ae h] with x hx
  rw [hx]

/-- A bounded linear functional on `L²` of the cell is known from its values on the characters. -/
theorem functional_of_characters {J : Cell → ℂ} (hJ : MemLp J 2 μcell) (T : Lp ℂ 2 μcell →ₗ[ℂ] ℂ)
    {A : ℝ} (hA : ∀ F ∈ Metric.ball (0 : Lp ℂ 2 μcell) 1, ‖T F‖ ≤ A)
    (modes : ∀ n (F : Lp ℂ 2 μcell), F =ᵐ[μcell] UnitAddTorus.mFourier n →
      T F = ∫ y, UnitAddTorus.mFourier n y * J y ∂μcell) (F : Lp ℂ 2 μcell) :
    T F = ∫ y, F y * J y ∂μcell := by
  obtain ⟨C, hC⟩ := LinearMap.bound_of_ball_bound one_pos A T hA
  let R : Lp ℂ 2 μcell →L[ℂ] ℂ := innerSL ℂ (hJ.star.toLp _)
  have hR (F : Lp ℂ 2 μcell) : R F = ∫ y, F y * J y ∂μcell := by
    change inner ℂ _ F = _
    rw [L2.inner_def]
    refine integral_congr_ae (hJ.star.coeFn_toLp.mono fun y hy => ?_)
    simp only [RCLike.inner_apply, hy, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
  have same : T.mkContinuous C hC = R := by
    refine ContinuousLinearMap.ext_on (s := Set.range (UnitAddTorus.mFourierBasis (d := Fin 3)))
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (HilbertBasis.dense_span _)) ?_
    rintro _ ⟨n, rfl⟩
    have e : UnitAddTorus.mFourierBasis (d := Fin 3) n =ᵐ[μcell] UnitAddTorus.mFourier n := by
      rw [UnitAddTorus.coe_mFourierBasis]
      exact UnitAddTorus.coeFn_mFourierLp 2 n
    refine Eq.trans ?_ (hR _).symm
    exact (modes n _ e).trans (integral_congr_ae (e.mono fun y hy => (congrArg (· * J y) hy).symm))
  exact (congrArg (fun K : Lp ℂ 2 μcell →L[ℂ] ℂ => K F) same).trans (hR F)

/-- If the density of a weighted family is bounded and the family of derivatives has finite total
mass, then the current against every `L²` test is determined by its values on the Fourier
characters. -/
theorem IsFoldedDensity.hasSum_current {p : ℕ → ℝ} {φ D : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) (cost : Summable fun t => p t * ∑ i, ‖D t i‖^2)
    {J : Cell → ℂ} (hJ : MemLp J 2 μcell)
    (modes : ∀ n : Fin 3 → ℤ, HasSum (foldedCurrent p φ D (UnitAddTorus.mFourier n))
      (∫ y, UnitAddTorus.mFourier n y * J y ∂μcell))
    {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    HasSum (foldedCurrent p φ D f) (∫ y, f y * J y ∂μcell) := by
  have energy {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
      HasSum (fun t => p t • ∑ i : Fin N, ∫ x, ‖φ t i x‖^2 • ‖f (l • (x i).1)‖^2 ∂μN)
        (L.vol • ∫ y, d y • ‖f y‖^2 ∂μcell) :=
    (h.observable (f := fun y => ‖f y‖^2)
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)).2
  have summ {f : Cell → ℂ} (hf : MemLp f 2 μcell) : Summable (foldedCurrent p φ D f) :=
    .of_norm_bounded ((energy hf).summable.add cost) fun t => (h.current_le D hf t).2
  let T : Lp ℂ 2 μcell →ₗ[ℂ] ℂ := {
    toFun := fun F => ∑' t, foldedCurrent p φ D F t
    map_add' := fun F G => by
      rw [← (summ (Lp.memLp F)).tsum_add (summ (Lp.memLp G)), foldedCurrent_congr (Lp.coeFn_add F G)]
      refine tsum_congr fun t => ?_
      rcases eq_or_ne (p t) 0 with ht | ht
      · simp [foldedCurrent, ht]
      rw [foldedCurrent, foldedCurrent, foldedCurrent, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_add ((h.current_le D (Lp.memLp F) t).1 ht i) ((h.current_le D (Lp.memLp G) t).1 ht i)]
      exact integral_congr_ae (.of_forall fun x => add_mul _ _ _)
    map_smul' := fun c F => by
      rw [foldedCurrent_congr (Lp.coeFn_smul c F), RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun t => ?_
      rw [foldedCurrent, foldedCurrent, mul_left_comm c]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => mul_assoc _ _ _) }
  have read : ∀ F, T F = ∫ y, F y * J y ∂μcell := by
    refine functional_of_characters hJ T (A := L.vol * |U| + ∑' t, p t * ∑ i, ‖D t i‖^2)
      (fun F hF => ?_) fun n F hF => (congrArg tsum (foldedCurrent_congr hF)).trans (modes n).tsum_eq
    refine (tsum_of_norm_bounded ((energy (Lp.memLp F)).add cost.hasSum)
      fun t => (h.current_le D (Lp.memLp F) t).2).trans (add_le_add_left ?_ _)
    refine mul_le_mul_of_nonneg_left ?_ (vol_pos L).le
    have small : ‖F‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hF).le
    have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
    calc (∫ y, d y • ‖F y‖^2 ∂μcell) ≤ ∫ y, |U| * ‖F y‖^2 ∂μcell :=
          integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (h.nonneg y) (sq_nonneg _))
            (i.const_mul _) (h.le.mono fun y hy =>
              mul_le_mul_of_nonneg_right (hy.trans (le_abs_self U)) (sq_nonneg _))
      _ = |U| * ‖F‖^2 := by rw [integral_const_mul, cell_norm_square F]
      _ ≤ |U| := mul_le_of_le_one_right (abs_nonneg U) small
  have hF := hf.coeFn_toLp
  have value := (read (hf.toLp f)).trans (integral_congr_ae (hF.mono fun y hy => congrArg (· * J y) hy))
  change ∑' t, foldedCurrent p φ D (hf.toLp f) t = _ at value
  rw [foldedCurrent_congr hF] at value
  exact value ▸ (summ hf).hasSum

/-! ## The force identity -/

/-- The force on electron `i`, along `j` and on the Fourier mode `m` of the primitive cell, of the
multiplier `V` in the wave function `u`. -/
def tagForce (m : Fin 3 → ℤ) (j : Fin 3) (i : Fin N) (u : H) (V : SectorConfig N → ℝ) : ℂ :=
  let D := WeightedDerivatives.first Sl u i j
  ∫ x, (V x:ℂ) * tagMode i (l • (-m)) x *
    (I*(L.momentum 0 (-m) j:ℂ)*(conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x) ∂μN

/-- The Fourier modes of the product of the density with a square integrable function. -/
theorem IsFoldedDensity.product_mode {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) {V : Cell → ℝ} (hV : MemLp V 2 μcell) (m : Fin 3 → ℤ) :
    (∀ t, p t ≠ 0 → ∀ i, Integrable (fun x => ‖φ t i x‖^2 •
      (UnitAddTorus.mFourier (-m) (l • (x i).1) * (V (l • (x i).1):ℂ))) μN) ∧
    HasSum (fun t => p t • ∑ i : Fin N, ∫ x, ‖φ t i x‖^2 •
        (UnitAddTorus.mFourier (-m) (l • (x i).1) * (V (l • (x i).1):ℂ)) ∂μN)
      ((L.vol:ℂ)*coeff (fun y => ((V y*d y:ℝ):ℂ)) m) := by
  have o := h.observable (f := fun y => UnitAddTorus.mFourier (-m) y * (V y:ℂ))
    ((hV.integrable (by norm_num)).ofReal.bdd_mul (UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable
      (.of_forall fun x => (norm_mFourier_apply _ x).le))
  refine ⟨o.1, ?_⟩
  convert o.2 using 1
  rw [Complex.real_smul]
  unfold coeff
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The Fourier modes of the density. -/
theorem IsFoldedDensity.density_mode {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) (m : Fin 3 → ℤ) :
    HasSum (fun t => (p t:ℂ) * ∑ i, tagCross Sl i (l • (-m)) (φ t i) (φ t i))
      ((L.vol:ℂ) * coeff (fun y => (d y:ℂ)) m) := by
  have o := (h.product_mode (V := fun _ => 1) (memLp_const 1) m).2
  simp only [one_mul] at o
  refine o.congr_fun fun t => ?_
  rw [Complex.real_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tagCross_integral]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [folded_tag_mode, Complex.conj_mul', Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_one]
  ring

/-- The current of a weighted family is the gradient of its density. -/
theorem IsFoldedDensity.current {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) (graph : ∀ t i, sectorMemH2 Sl (φ t i))
    (cost : Summable fun t => p t * ∑ i, ∑ a, ‖WeightedDerivatives.first Sl (φ t i) i a‖^2)
    (hd : MemH1 (fun y => (d y:ℂ))) (j : Fin 3) {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    HasSum (foldedCurrent p φ (fun t i => WeightedDerivatives.first Sl (φ t i) i j) f)
      ((L.vol:ℂ) * ∫ y, f y * Quotient.covGrad L 0 hd j y ∂μcell) := by
  let D t i := WeightedDerivatives.first Sl (φ t i) i j
  let G := Quotient.covGrad L 0 hd j
  have costj : Summable fun t => p t * ∑ i, ‖D t i‖^2 :=
    .of_nonneg_of_le (fun t => mul_nonneg (h.weight_nonneg t) (Finset.sum_nonneg fun i _ => sq_nonneg _))
      (fun t => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (f := fun a => ‖WeightedDerivatives.first Sl (φ t i) i a‖^2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)) (h.weight_nonneg t)) cost
  have hJ : MemLp (fun y => (L.vol:ℂ) * G y) 2 μcell := (Lp.memLp G).const_mul _
  have modes (n : Fin 3 → ℤ) : HasSum (foldedCurrent p φ D (UnitAddTorus.mFourier n))
      (∫ y, UnitAddTorus.mFourier n y * ((L.vol:ℂ) * G y) ∂μcell) := by
    have value : (∫ y, UnitAddTorus.mFourier n y * ((L.vol:ℂ) * G y) ∂μcell) =
        -(I*(L.momentum 0 n j:ℂ)) * ((L.vol:ℂ) * coeff (fun y => (d y:ℂ)) (-n)) := by
      have c := Quotient.coeff_covGrad L 0 hd j (-n)
      rw [momentum_zero_neg] at c
      calc _ = (L.vol:ℂ) * coeff G (-n) := by
            unfold coeff
            rw [← integral_const_mul, neg_neg]
            exact integral_congr_ae (.of_forall fun y => by ring)
        _ = _ := by
            rw [show coeff G (-n) = _ from c]
            simp only [Pi.neg_apply, Complex.ofReal_neg]
            ring
    rw [value]
    have dist := h.density_mode (-n)
    rw [neg_neg] at dist
    refine (dist.mul_left _).congr_fun fun t => ?_
    rw [foldedCurrent, mul_left_comm, Finset.mul_sum _ _ (-(I*(L.momentum 0 n j:ℂ)))]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := tag_density_derivative Sl i j (l • n) (φ t i) (graph t i).memH1
    simp only [folded_tag_momentum L l hl n] at e
    rw [← e, tagCross_integral, tagCross_integral,
      ← integral_add (tag_product_integrable _ _ _ _ _) (tag_product_integrable _ _ _ _ _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [folded_tag_mode, D]
    ring
  have value : (∫ y, f y * ((L.vol:ℂ) * G y) ∂μcell) = (L.vol:ℂ) * ∫ y, f y * G y ∂μcell := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => mul_left_comm _ _ _)
  exact value ▸ h.hasSum_current costj hJ modes hf

/-- The force of a square integrable nuclear potential `V` of the primitive cell. -/
theorem IsFoldedDensity.nuclear_force {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) (graph : ∀ t i, sectorMemH2 Sl (φ t i))
    (cost : Summable fun t => p t * ∑ i, ∑ a, ‖WeightedDerivatives.first Sl (φ t i) i a‖^2)
    (hd : MemH1 (fun y => (d y:ℂ))) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (m : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => (p t:ℂ) * ∑ i : Fin N, tagForce m j i (φ t i) (fun x => V (l • (x i).1)))
      (I*(L.momentum 0 (-m) j:ℂ)*((L.vol:ℂ)*coeff (fun y => ((V y*d y:ℝ):ℂ)) m) +
        (L.vol:ℂ)*coeff (fun y => (V y:ℂ)*Quotient.covGrad L 0 hd j y) m) := by
  let D t i := WeightedDerivatives.first Sl (φ t i) i j
  let G := Quotient.covGrad L 0 hd j
  let χ := UnitAddTorus.mFourier (-m)
  let f (y : Cell) := χ y*(V y:ℂ)
  have hχ : MemLp (χ : Cell → ℂ) ∞ μcell := χ.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hf : MemLp f 2 μcell := hχ.fun_mul (r:=2) hV.ofReal
  have mass := h.product_mode hV m
  have current := h.current graph cost hd j hf
  have cid : (∫ y, f y * G y ∂μcell) = coeff (fun y => (V y:ℂ)*G y) m := by
    unfold coeff
    exact integral_congr_ae (.of_forall fun y => by simp only [f, χ]; ring)
  rw [← cid]
  refine ((mass.2.mul_left _).add current).congr_fun fun t => ?_
  rcases eq_or_ne (p t) 0 with ht | ht
  · simp [foldedCurrent, ht]
  rw [foldedCurrent, Complex.real_smul, mul_left_comm (I*_), ← mul_add,
    Finset.mul_sum _ _ (I*(L.momentum 0 (-m) j:ℂ)), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul, ← integral_add ((mass.1 t ht i).const_mul _)
    ((h.current_le D hf t).1 ht i)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [folded_tag_mode, f, χ, D, Complex.conj_mul', Complex.real_smul, Complex.ofReal_pow]
  ring

/-- The force of the potential `W` of the Hamiltonian balances the stress and the third derivative
of the density. -/
theorem IsFoldedDensity.potential_force {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) (graph : ∀ t i, sectorMemH2 Sl (φ t i))
    {W : SectorConfig N → ℝ} {E : ℕ → ℝ} (eigen : ∀ t i, ∀ᵐ x ∂μN,
      sectorKinOp Sl (φ t i) (graph t i) x + (W x:ℂ)*φ t i x = (E t:ℂ)*φ t i x)
    (cost : Summable fun t => p t * ∑ i, ∑ a, ‖WeightedDerivatives.first Sl (φ t i) i a‖^2)
    (m : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => (p t:ℂ) * ∑ i : Fin N, tagForce m j i (φ t i) W)
      ((∑ a, -(I*(L.momentum 0 (-m) a:ℂ)) *
          ∑' t, (p t:ℂ) * ∑ i, tagStress Sl i (l • (-m)) (φ t i) j a) -
        (I*(L.momentum 0 (-m) j:ℂ)*(L.kin 0 (-m):ℂ)/2) *
          ((L.vol:ℂ)*coeff (fun y => (d y:ℂ)) m)) := by
  let k := l • (-m)
  have moment : (L.supercell l hl).momentum 0 k = L.momentum 0 (-m) := folded_tag_momentum L l hl (-m)
  have kinetic : (L.supercell l hl).kin 0 k = L.kin 0 (-m) := by simp only [Lattice.kin, moment]
  have stress (a : Fin 3) : Summable fun t => (p t:ℂ) * ∑ i, tagStress Sl i k (φ t i) j a :=
    .of_norm_bounded cost fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.weight_nonneg t)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ => norm_tagStress_le _ _ _ _ _ _) (h.weight_nonneg t)
  refine ((hasSum_sum fun a (_ : a ∈ Finset.univ) => (stress a).hasSum.mul_left
    (-(I*(L.momentum 0 (-m) a:ℂ)))).sub ((h.density_mode m).mul_left _)).congr_fun fun t => ?_
  have one (i : Fin N) := eigenfunction_force_stress Sl (φ t i) (graph t i) W (E t) (eigen t i) i j k
  simp only [moment, kinetic] at one
  simp only [tagForce, k] at one ⊢
  simp only [one, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg₂ (·-·) (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_) <;> ring

/-- **The force identity.** Moving the nuclear force to the left leaves the stress and the
electronic force on the right. -/
theorem family_force_identity {p : ℕ → ℝ} {φ : ℕ → Fin N → H} {d : Cell → ℝ} {U : ℝ}
    (h : IsFoldedDensity p φ d U) (graph : ∀ t i, sectorMemH2 Sl (φ t i))
    {W : SectorConfig N → ℝ} {E : ℕ → ℝ} (eigen : ∀ t i, ∀ᵐ x ∂μN,
      sectorKinOp Sl (φ t i) (graph t i) x + (W x:ℂ)*φ t i x = (E t:ℂ)*φ t i x)
    (cost : Summable fun t => p t * ∑ i, ∑ a, ‖WeightedDerivatives.first Sl (φ t i) i a‖^2)
    (hd : MemH1 (fun y => (d y:ℂ))) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (m : Fin 3 → ℤ) (j : Fin 3) (stress electronic : Cell → ℂ)
    (hs : (∑ a, -(I*(L.momentum 0 (-m) a:ℂ)) *
      ∑' t, (p t:ℂ) * ∑ i, tagStress Sl i (l • (-m)) (φ t i) j a) = (L.vol:ℂ)*coeff stress m)
    (he : HasSum (fun t => (p t:ℂ) * ∑ i : Fin N, tagForce m j i (φ t i) W +
        (p t:ℂ) * ∑ i : Fin N, tagForce m j i (φ t i) (fun x => V (l • (x i).1)))
      (-((L.vol:ℂ)*coeff electronic m))) :
    (I*(L.momentum 0 m j:ℂ))*forceMode L V d m =
      4*(coeff stress m + coeff electronic m +
        coeff (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) m) := by
  have both := ((h.potential_force graph eigen cost m j).add
    (h.nuclear_force graph cost hd hV m j)).unique he
  rw [hs, momentum_zero_neg] at both
  have kn : L.kin 0 (-m) = L.kin 0 m := by
    simp only [Lattice.kin, momentum_zero_neg, Pi.neg_apply, neg_sq]
  rw [kn, Pi.neg_apply, Complex.ofReal_neg] at both
  rw [forceMode_four, Lattice.lapSymbol, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (vol_pos L).ne')
  linear_combination -4*both

end ThermalCrystals.Interacting
