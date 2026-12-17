import ThermalCrystals.LocalBlobCellWindow

/-! # Joint measurability of physical Fourier columns in the old configuration -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.BlobBudget

/-- Periodizing a jointly measurable family preserves joint measurability.
The measurable representative is used only to evaluate a lattice-invariant sum. -/
theorem measurable_periodized_family {X : Type*} [MeasurableSpace X] (S : Lattice)
    {g : X → Phys → ℝ} (hg : Measurable (Function.uncurry g))
    {θ : X → Cell} (hθ : Measurable θ) :
    Measurable (fun t => periodizedSmear S (g t) (θ t)) := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (0:ℝ))
  let v := fun t => (e (θ t)).val
  have hv : Measurable v := measurable_subtype_coe.comp (e.measurable.comp hθ)
  have repr (t) : toCell (v t) = θ t := e.symm_apply_apply (θ t)
  change Measurable (fun t => periodizedSmear S (g t) (θ t))
  have eqn (t) := (congrArg (periodizedSmear S (g t)) (repr t).symm).trans (periodizedSmear_toCell S (g t) (v t))
  simp_rw [eqn]
  apply Measurable.tsum
  intro m
  exact hg.comp (measurable_id.prodMk ((continuous_fromCoord S).measurable.comp (hv.add measurable_const)))

/-- The two real columns are jointly Borel in scale, center, observation,
and local cube side, including configurations with repeated centers. -/
theorem measurable_cellWindowPair {X : Type*} [MeasurableSpace X] (S : Lattice)
    {u : Phys → ℝ} (hu : Measurable u) {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b)
    {y : X → Phys} (hy : Measurable y) {θ : X → Cell} (hθ : Measurable θ) (k : Fin 3 → ℤ) :
    Measurable (fun t => cellWindowPair S u (a t) (b t) (y t) k (θ t)) := by
  let r := fun t : X × Phys => blobRoot u (a t.1) (y t.1) t.2
  have hr : Measurable r := by
    unfold r blobRoot
    exact (Real.continuous_sqrt.measurable.comp ((ha.comp measurable_fst).pow_const 3).inv).mul
      (hu.comp (((ha.comp measurable_fst).inv).smul (measurable_snd.sub (hy.comp measurable_fst))))
  let p := fun t : X × Phys => cellWindowPhase (b t.1) (y t.1) k t.2
  have hp : Measurable p := by
    unfold p cellWindowPhase
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    have hi := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Phys →L[ℝ] ℝ).continuous.measurable
    exact (((hi.comp measurable_snd).sub (hi.comp (hy.comp measurable_fst))).div
      (hb.comp measurable_fst)).const_mul _
  exact (measurable_periodized_family S (hr.mul (Real.continuous_cos.measurable.comp hp)) hθ).prodMk
    (measurable_periodized_family S (hr.mul (Real.continuous_sin.measurable.comp hp)) hθ)


/-- Every entry of the physical one-spin Gram matrix is Borel in the old
configuration, with arbitrary measurable scales and positions. -/
theorem measurable_window_gram {X : Type*} [MeasurableSpace X] (S : Lattice)
    {n : ℕ} {w : Fin n → X → Cell → ℝ}
    (hw : ∀ i, Measurable (Function.uncurry (w i))) (i j : Fin n) :
    Measurable (fun t => ∫ θ, w i t θ * w j t θ ∂cellMeasure S) := by
  exact (((hw i).mul (hw j)).stronglyMeasurable.integral_prod_right' (ν:=cellMeasure S)).measurable

end ThermalCrystals.BlobBudget
