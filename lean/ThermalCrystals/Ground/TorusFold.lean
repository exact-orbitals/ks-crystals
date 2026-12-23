module

public import ThermalCrystals.Ground.TaggedColumn
public import ThermalCrystals.ClampedChargePeriodicity

/-!
# Unfolding a periodic density on the reduced torus

A density invariant under the kernel of the `l`-fold covering of `Cell` is determined by
its pushforward under that covering.  The proof averages test functions over the finite
kernel and uses a measurable section of the covering.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

/-- The points of the torus with `l • t = 0`. -/
private def foldPeriods (l : ℕ) : AddSubgroup Cell where
  carrier := {t | l • t = 0}
  zero_mem' := nsmul_zero _
  add_mem' {a b} ha hb := by change l • (a + b) = 0; rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by change l • -a = 0; rw [smul_neg, ha, neg_zero]

private theorem finite_foldPeriods {l : ℕ} (hl : 1 ≤ l) :
    (foldPeriods l : Set Cell).Finite := by
  apply (Set.Finite.pi' (t := fun _ : Fin 3 => {u : UnitAddCircle | l • u = 0})
    (fun _ => AddCircle.finite_torsion (1 : ℝ) (by omega))).subset
  intro x hx i
  exact congrFun hx i

/-- A measurable section of `x ↦ l • x`. -/
private noncomputable def foldSection (l : ℕ) (x : Cell) : Cell :=
  fun i => DivisibleBy.div (x i) (l : ℤ)

private theorem measurable_foldSection (l : ℕ) : Measurable (foldSection l) := by
  apply Measurable.of_eval
  intro i
  change Measurable fun x : Cell =>
    (((((l : ℤ) : ℝ))⁻¹ * (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ) : ℝ) : UnitAddCircle)
  exact AddCircle.measurable_mk'.comp <| measurable_const.mul <|
    measurable_subtype_coe.comp <|
      (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable.comp (measurable_pi_apply i)

private theorem nsmul_foldSection {l : ℕ} (hl : 1 ≤ l) (x : Cell) :
    l • foldSection l x = x := by
  funext i
  change l • DivisibleBy.div (x i) (l : ℤ) = x i
  simpa only [natCast_zsmul] using
    DivisibleBy.div_cancel (x i) (show (l : ℤ) ≠ 0 by exact_mod_cast (show l ≠ 0 by omega))

/-- The sum of `g` over the translates by the points with `l • t = 0`. -/
private noncomputable def foldAverage (l : ℕ) [Fintype (foldPeriods l)]
    (g : Cell → ℝ≥0∞) (x : Cell) : ℝ≥0∞ :=
  ∑ t : foldPeriods l, g (x + (t : Cell))

private theorem measurable_foldAverage (l : ℕ) [Fintype (foldPeriods l)]
    {g : Cell → ℝ≥0∞} (hg : Measurable g) : Measurable (foldAverage l g) := by
  apply Finset.measurable_fun_sum
  intro t _
  exact hg.comp (measurable_id.add measurable_const)

private theorem foldAverage_translate (l : ℕ) [Fintype (foldPeriods l)]
    (g : Cell → ℝ≥0∞) (t : foldPeriods l) (x : Cell) :
    foldAverage l g (x + (t : Cell)) = foldAverage l g x := by
  let a := fun u : foldPeriods l => g (x + (u : Cell))
  have heq (u : foldPeriods l) : g ((x + (t : Cell)) + (u : Cell)) = a (u + t) := by
    change g ((x + (t : Cell)) + (u : Cell)) = g (x + ((u : Cell) + (t : Cell)))
    congr 1
    abel
  change (∑ u : foldPeriods l, g ((x + (t : Cell)) + (u : Cell))) = ∑ u, a u
  simp_rw [heq]
  exact Equiv.sum_comp (Equiv.addRight t) a

/-- The function on the torus whose value at `l • x` is the sum of `g` over the translates of `x`.
-/
private noncomputable def foldDescent (l : ℕ) [Fintype (foldPeriods l)]
    (g : Cell → ℝ≥0∞) (θ : Cell) : ℝ≥0∞ :=
  foldAverage l g (foldSection l θ)

private theorem measurable_foldDescent (l : ℕ) [Fintype (foldPeriods l)]
    {g : Cell → ℝ≥0∞} (hg : Measurable g) : Measurable (foldDescent l g) :=
  (measurable_foldAverage l hg).comp (measurable_foldSection l)

private theorem foldDescent_nsmul {l : ℕ} (hl : 1 ≤ l) [Fintype (foldPeriods l)]
    (g : Cell → ℝ≥0∞) (x : Cell) :
    foldDescent l g (l • x) = foldAverage l g x := by
  let t : foldPeriods l := ⟨foldSection l (l • x) - x, by
    change l • (foldSection l (l • x) - x) = 0
    rw [nsmul_sub, nsmul_foldSection hl, sub_self]⟩
  change foldAverage l g (foldSection l (l • x)) = foldAverage l g x
  have hxt : foldSection l (l • x) = x + (t : Cell) := by
    change foldSection l (l • x) = x + (foldSection l (l • x) - x)
    abel
  rw [hxt, foldAverage_translate]

private theorem lintegral_withDensity_mul_comm {μ : Measure Cell} {f g : Cell → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, g x ∂μ.withDensity f = ∫⁻ x, g x * f x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
  exact lintegral_congr fun x => mul_comm _ _

private theorem lintegral_foldAverage_mul (l : ℕ) [Fintype (foldPeriods l)]
    {g w : Cell → ℝ≥0∞} (hg : Measurable g) (hw : Measurable w)
    (hper : ∀ t : foldPeriods l,
      (∫⁻ x, g (x + (t : Cell)) * w x ∂μcell) = ∫⁻ x, g x * w x ∂μcell) :
    (∫⁻ x, foldAverage l g x * w x ∂μcell) =
      (Fintype.card (foldPeriods l) : ℝ≥0∞) * ∫⁻ x, g x * w x ∂μcell := by
  simp_rw [foldAverage, Finset.sum_mul]
  rw [lintegral_finsetSum (μ := μcell) Finset.univ
    (f := fun (t : foldPeriods l) (x : Cell) => g (x + (t : Cell)) * w x)
    (fun t _ => (hg.comp (measurable_id.add measurable_const)).mul hw)]
  simp_rw [hper]
  simp [nsmul_eq_mul]

private theorem map_fold_withDensity {l : ℕ} (hl : 1 ≤ l) {v : Cell → ℝ≥0∞}
    (hv : Measurable v) :
    Measure.map (fun x : Cell => l • x) (μcell.withDensity fun x => v (l • x)) =
      μcell.withDensity v := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hq : Measurable fun x : Cell => l • x := (cellFold_preserving l hl).measurable
  have hvq : Measurable (fun x : Cell => v (l • x)) := hv.comp hq
  have hgq : Measurable (fun x : Cell => g (l • x)) := hg.comp hq
  rw [lintegral_map hg hq]
  calc
    _ = ∫⁻ x, g (l • x) * v (l • x) ∂μcell :=
      lintegral_withDensity_mul_comm hvq hgq
    _ = ∫⁻ θ, g θ * v θ ∂μcell := (cellFold_preserving l hl).lintegral_comp (hg.mul hv)
    _ = _ := (lintegral_withDensity_mul_comm hv hg).symm

/-- A kernel-periodic density on the reduced torus is determined by its `l`-fold pushforward. -/
theorem torus_fold_density {l : ℕ} (hl : 1 ≤ l) {ρ v : Cell → ℝ≥0∞}
    (hρ : Measurable ρ) (hv : Measurable v)
    (hperiod : ∀ t : Cell, l • t = 0 → ∀ g : Cell → ℝ≥0∞, Measurable g →
      (∫⁻ x, g (x + t) * ρ x ∂μcell) = ∫⁻ x, g x * ρ x ∂μcell)
    (hmap : Measure.map (fun x : Cell => l • x) (μcell.withDensity ρ) = μcell.withDensity v) :
    ρ =ᵐ[μcell] fun x => v (l • x) := by
  classical
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let _ : Finite (foldPeriods l) := (finite_foldPeriods hl).to_subtype
  let _ : Fintype (foldPeriods l) := Fintype.ofFinite _
  have hq : Measurable fun x : Cell => l • x := (cellFold_preserving l hl).measurable
  have hvq : Measurable (fun x : Cell => v (l • x)) := hv.comp hq
  refine (withDensity_eq_iff_of_sigmaFinite (μ := μcell) (f := ρ)
    (g := fun x => v (l • x)) hρ.aemeasurable hvq.aemeasurable).mp ?_
  apply Measure.ext_of_lintegral
  intro g hg
  have hvper (t : foldPeriods l) :
      (∫⁻ x, g (x + (t : Cell)) * v (l • x) ∂μcell) = ∫⁻ x, g x * v (l • x) ∂μcell := by
    have ht : l • (t : Cell) = 0 := t.property
    simpa only [nsmul_add, ht, add_zero] using
      (lintegral_add_right_eq_self (μ := μcell) (fun x : Cell => g x * v (l • x)) (t : Cell))
  have hleft : (∫⁻ x, foldAverage l g x ∂μcell.withDensity ρ) =
      (Fintype.card (foldPeriods l) : ℝ≥0∞) * ∫⁻ x, g x ∂μcell.withDensity ρ := by
    rw [lintegral_withDensity_mul_comm hρ (measurable_foldAverage l hg),
      lintegral_foldAverage_mul l hg hρ (fun t => hperiod t t.property g hg),
      lintegral_withDensity_mul_comm hρ hg]
  have hright : (∫⁻ x, foldAverage l g x ∂μcell.withDensity fun x => v (l • x)) =
      (Fintype.card (foldPeriods l) : ℝ≥0∞) *
        ∫⁻ x, g x ∂μcell.withDensity (fun x => v (l • x)) := by
    rw [lintegral_withDensity_mul_comm hvq (measurable_foldAverage l hg),
      lintegral_foldAverage_mul l hg hvq hvper,
      lintegral_withDensity_mul_comm hvq hg]
  have havg : (∫⁻ x, foldAverage l g x ∂μcell.withDensity ρ) =
      ∫⁻ x, foldAverage l g x ∂μcell.withDensity (fun x => v (l • x)) := by
    have hD : Measurable (foldDescent l g) := measurable_foldDescent l hg
    have hAD (x : Cell) : foldDescent l g (l • x) = foldAverage l g x :=
      foldDescent_nsmul hl g x
    calc
      _ = ∫⁻ x, foldDescent l g (l • x) ∂μcell.withDensity ρ :=
        lintegral_congr fun x => (hAD x).symm ▸ rfl
      _ = ∫⁻ θ, foldDescent l g θ ∂Measure.map (fun x : Cell => l • x)
          (μcell.withDensity ρ) := (lintegral_map hD hq).symm
      _ = ∫⁻ θ, foldDescent l g θ ∂μcell.withDensity v := by rw [hmap]
      _ = ∫⁻ θ, foldDescent l g θ ∂Measure.map (fun x : Cell => l • x)
          (μcell.withDensity fun x => v (l • x)) := by rw [map_fold_withDensity hl hv]
      _ = ∫⁻ x, foldDescent l g (l • x) ∂μcell.withDensity (fun x => v (l • x)) :=
        lintegral_map hD hq
      _ = _ := lintegral_congr fun x => hAD x ▸ rfl
  have hcard : ((Fintype.card (foldPeriods l) : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hcardtop : ((Fintype.card (foldPeriods l) : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_right_inj hcard hcardtop).mp
  rw [← hleft, ← hright]
  exact havg

end ThermalCrystals.Ground
