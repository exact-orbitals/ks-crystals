import ThermalCrystals.Ground.TwoHoleTailAssemblyPadPays

/-! One weighted section pays the full annulus at its own regularizer.
The fibre norm includes all of the second tag. Only the x cutoff
needs a plateau, and only on the requested annulus. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

private theorem annulus_scale {a t : ℝ} (ht : 0 < t) :
    4*t^2 * (5*t^2)^a = 4*(5:ℝ)^a * t^3 * t^(2*(a-1/2)) := by
  have split : t^2 * (t^2)^a = t^3 * t^(2*(a-1/2)) := by
    rw [← Real.rpow_natCast_mul ht.le 2 a, ← Real.rpow_natCast t 2, ← Real.rpow_natCast t 3,
      ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) (sq_nonneg t)]
  calc
    _ = 4*(5:ℝ)^a * (t^2 * (t^2)^a) := by ring
    _ = _ := by rw [split, mul_assoc (4*(5:ℝ)^a)]

private theorem annulus_denominator {a r t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hr : 0 < r) (upper : r ≤ 2*t) :
    r^2 * (r^2+t^2)^a ≤ 4*(5:ℝ)^a * t^3 * t^(2*(a-1/2)) := by
  have sq : r^2 ≤ 4*t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ 2*t+r by positivity)]
  have sum : r^2+t^2 ≤ 5*t^2 := by linarith only [sq]
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ r^2+t^2) sum ha
  exact (mul_le_mul sq hp (by positivity) (by positivity)).trans_eq (annulus_scale (a := a) ht)

private theorem annulus_cancel {a r t : ℝ} (hr : 0 < r) (p : ℝ) :
    p = r^2 * (r^2+t^2)^a * ((angularWeight a t r)^2 * p / r^2) := by
  have pos : 0 < r^2+t^2 := by positivity
  have weight : (angularWeight a t r)^2 = ((r^2+t^2)^a)⁻¹ := by
    unfold angularWeight
    rw [← Real.rpow_mul_natCast pos.le (-a/2) 2, ← Real.rpow_neg pos.le]
    congr 1
    push_cast
    ring
  have nz : (r^2+t^2)^a ≠ 0 := (Real.rpow_pos_of_pos pos _).ne'
  rw [weight]
  field_simp <;> ring

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny k : ℕ} {A : AngularEnergyFibre H Q ny}
    {a t E : ℝ}

private theorem annulus_point (D : AngularEnergySection A k a t) (ha : 0 ≤ a)
    (ht : 0 < t) {x : Phys} (hr : 0 < ‖x‖) (upper : ‖x‖ ≤ 2*t)
    (core : D.χ ‖x‖ = 1) :
    ‖D.J.compLp (angularTail k D.u) x‖^2 ≤
      (4*(5:ℝ)^a * t^3 * t^(2*(a-1/2))) * (‖D.weighted x‖^2 / ‖x‖^2) := by
  have bare : D.bare x = D.J.compLp (angularTail k D.u) x := by
    simp only [AngularEnergySection.bare, localizedTail, core, Complex.ofReal_one, one_smul]
  rw [D.weighted_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (angularWeight_pos a ht _),
    mul_pow, bare]
  refine le_trans (le_of_eq (annulus_cancel (a := a) (t := t) hr _)) ?_
  exact mul_le_mul_of_nonneg_right (annulus_denominator ha ht hr upper) (by positivity)

/-- The energy and the cutoff come from the same paid section. In
particular no estimate on a different y gate is needed. -/
theorem physical_section_annulus [TopologicalSpace.SeparableSpace H]
    (D : AngularEnergySection A k a t) (ha : 0 ≤ a) (ht : 0 < t)
    (core : ∀ r : ℝ, t/2 < r → r < 2*t → D.χ r = 1) (paid : D.energy ≤ E) :
    (∫ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, ‖D.J.compLp (angularTail k D.u) x‖^2) ≤
      4*(5:ℝ)^a * E * t^3 * t^(2*(a-1/2)) := by
  let S := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
  have ms : MeasurableSet S := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  let c := 4*(5:ℝ)^a * t^3 * t^(2*(a-1/2))
  have hc : 0 ≤ c := by
    unfold c
    positivity
  let f := fun x : Phys => ‖D.weighted x‖^2 / ‖x‖^2
  have hi : Integrable f (volume : Measure Phys) :=
    (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  have hn : 0 ≤ᵐ[(volume : Measure Phys)] f :=
    ae_of_all _ fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)
  let v := D.J.compLp (angularTail k D.u)
  have hv : Integrable (fun x : Phys => ‖v x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  calc
    _ ≤ ∫ x in S, c * f x := by
      apply setIntegral_mono_on hv.integrableOn (hi.const_mul c).integrableOn ms
      intro x hx
      exact annulus_point D ha ht (lt_trans (half_pos ht) hx.1) hx.2.le (core _ hx.1 hx.2)
    _ = c * ∫ x in S, f x := integral_const_mul _ _
    _ ≤ c * D.invEnergy := mul_le_mul_of_nonneg_left (setIntegral_le_integral hi hn) hc
    _ ≤ c * E := mul_le_mul_of_nonneg_left ((invEnergy_le_energy D).trans paid) hc
    _ = _ := by
      unfold c
      ring

end ThermalCrystals.Ground.ColumnEngine
