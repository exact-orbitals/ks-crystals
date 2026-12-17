import ThermalCrystals.Ground.TwoHoleTailYShiftedRow

/-!
# The row of the y-difference quotient

For a bounded operator `S` on the energy domain with kinetic adjoint `S'` and kinetic image
`E ∘ S = L ∘ E` (the cut-off y-shift: `L = cutShift`), and a column `u` with an `L²` weak
x-gradient, the difference quotient `q = c • (S u − u)` has the weak x-gradient `c • (L du − du)`
and satisfies, at every test `a` at which the homogeneous row of `u` holds at `a` and at `S' a`,

`row q (a) = c • (∫ φ · Fm (a, S u) − ∫ φ · Fm (S' a, u))`.

* `weakGradient_map`: a bounded linear map carries an `L²` weak gradient.
* `tagFormRow_congr_ae`: the row only sees the almost-everywhere class of the column.
* `quotient_weak`: the weak gradient of the quotient.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
/-- A bounded linear map carries an `L²` weak gradient. -/
theorem weakGradient_map {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (L : H →L[ℂ] B) {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 μ) (hg : ∀ j, MemLp (g j) 2 μ) (hw : HasHilbertWeakGradient u g) :
    HasHilbertWeakGradient (fun x => L (u x)) (fun j x => L (g j x)) := by
  intro φ hφ hc e
  have h₁ : Integrable (fun x : Phys => fderiv ℝ φ x e • u x) μ :=
    (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ.continuous_fderiv (by simp))) (hc.fderiv_apply ℝ e)
  have hm : MemLp (fun x => ∑ j, e j • g j x) 2 μ :=
    memLp_finsetSum _ fun j _ => (hg j).const_smul (e j)
  have h₂ := (hm.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have h := congrArg L (hw φ hφ hc e)
  rw [← L.integral_comp_comm h₁, map_neg, ← L.integral_comp_comm h₂] at h
  simpa only [ContinuousLinearMap.map_smul_of_tower, map_sum] using h

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] in
/-- The row only sees the almost-everywhere class of the column. -/
theorem tagFormRow_congr_ae (E : F →L[ℂ] H) (Z : ℝ) (Fm : Phys → F →L⋆[ℂ] F →L[ℂ] ℂ) {u v : Phys → F}
    (same : u =ᵐ[μ] v) (φ : Phys → ℝ) (a : F) : tagFormRow E Z Fm u φ a = tagFormRow E Z Fm v φ a := by
  unfold tagFormRow
  apply congrArg₂ (·+·) <;> apply integral_congr_ae <;> filter_upwards [same] with x hx <;> rw [hx]

omit [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H] [CompleteSpace F] in
/-- **The weak gradient of the difference quotient.** -/
theorem quotient_weak (E : F →L[ℂ] H) (S : F →L[ℂ] F) (L : H →L[ℂ] H) (hES : ∀ w, E (S w) = L (E w))
    (c : ℝ) (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (fun x => E (u x)) (fun j x => du j x)) :
    HasHilbertWeakGradient (fun x => E ((c • (S.compLp u - u) : Lp F 2 μ) x))
      (fun j x => ((c • (L.compLp (du j) - du j) : Lp H 2 μ)) x) := by
  have wl := weakGradient_map L (E.comp_memLp' (Lp.memLp u)) (fun j => Lp.memLp (du j)) weak
  -- `c • (L ∘ f − f)` has the weak gradient `c • (L ∘ g − g)`
  have lin : HasHilbertWeakGradient (fun x => (c : ℂ) • (L (E (u x)) - E (u x)))
      (fun j x => (c : ℂ) • (L (du j x) - du j x)) := by
    intro φ hφ hc e
    have i1 : Integrable (fun x : Phys => fderiv ℝ φ x e • E (u x)) μ :=
      ((E.comp_memLp' (Lp.memLp u)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ.continuous_fderiv (by simp))) (hc.fderiv_apply ℝ e)
    have i2 : Integrable (fun x : Phys => fderiv ℝ φ x e • L (E (u x))) μ :=
      (((L.comp E).comp_memLp' (Lp.memLp u)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hφ.continuous_fderiv (by simp))) (hc.fderiv_apply ℝ e)
    have m1 : MemLp (fun x => ∑ j, e j • du j x) 2 μ := memLp_finsetSum _ fun j _ => (Lp.memLp (du j)).const_smul (e j)
    have m2 : MemLp (fun x => ∑ j, e j • L (du j x)) 2 μ :=
      memLp_finsetSum _ fun j _ => (L.comp_memLp' (Lp.memLp (du j))).const_smul (e j)
    have j1 := (m1.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have j2 := (m2.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have w0 := weak φ hφ hc e
    have w1 := wl φ hφ hc e
    beta_reduce at w0 w1
    simp only [Function.comp_apply] at w1
    have lhs : (∫ x, fderiv ℝ φ x e • ((c : ℂ) • (L (E (u x)) - E (u x)))) =
        (c : ℂ) • ((∫ x, fderiv ℝ φ x e • L (E (u x))) - ∫ x, fderiv ℝ φ x e • E (u x)) := by
      rw [← integral_sub i2 i1, ← integral_smul]
      exact integral_congr_ae (.of_forall fun x => by simp only [smul_sub, smul_comm (fderiv ℝ φ x e) (c : ℂ)])
    have rhs : (∫ x, φ x • ∑ j, e j • ((c : ℂ) • (L (du j x) - du j x))) =
        (c : ℂ) • ((∫ x, φ x • ∑ j, e j • L (du j x)) - ∫ x, φ x • ∑ j, e j • du j x) := by
      rw [← integral_sub j2 j1, ← integral_smul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> rw [smul_comm (e j) (c : ℂ), smul_comm (φ x) (c : ℂ)]
    rw [lhs, rhs, w0, w1]
    simp only [smul_sub, smul_neg]
    abel
  refine TransverseDomain.hasHilbertWeakGradient_congr_ae lin ?_ ?_
  · filter_upwards [E.coeFn_compLp (c • (S.compLp u - u)), Lp.coeFn_smul c (S.compLp u - u),
      Lp.coeFn_sub (S.compLp u) u, S.coeFn_compLp u] with x h0 h1 h2 h3
    rw [Pi.smul_apply] at h1
    rw [Pi.sub_apply, h3] at h2
    simp only [h1, h2, ← Complex.coe_smul, map_smul, map_sub, hES]
  · intro j
    filter_upwards [Lp.coeFn_smul c (L.compLp (du j) - du j), Lp.coeFn_sub (L.compLp (du j)) (du j),
      L.coeFn_compLp (du j)] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Complex.coe_smul]
