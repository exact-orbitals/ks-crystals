import ThermalCrystals.Ground.TwoHoleTailPadEnergy

/-! # Shell masses of angular energy sections (T2)

A section regularized at the width `t` controls the bare local mass on the shell
`t/2 < ‖x‖ < 2t`: the regularized weight `(r² + t²)^(-a/2)` is comparable to `t^(-a)` there.
With the angular exponent `a = d + 1/2 − ε` this is the conormal tail estimate (T2) on the
shell of radius `t`, read off at the single width `t`, so no limit `δ → 0` is needed.

* `AngularEnergySection.shell_mass_le`: the shell mass at width `t` is at most
  `(5t²)^a · 4t²` times the inverse-radius energy.
* `shell_mass_le_of_secEnergy`: the same bound by the per-pad energy (an infimum over
  sections), for the column, mask and cutoff of the pad.
-/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

namespace AngularEnergySection

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ} {A : AngularEnergyFibre H Q ny} {k : ℕ} {a t : ℝ}

/-- **Shell mass of a section at regularization width `t`.** On the shell `t/2 < ‖x‖ < 2t`,
the bare local mass of a section regularized at width `t` is at most `(5t²)^a · 4t²` times its
inverse-radius energy. -/
theorem shell_mass_le [TopologicalSpace.SeparableSpace H] (D : AngularEnergySection A k a t)
    (ha : 0 ≤ a) (ht : 0 < t) :
    ∫ x in {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}, ‖D.bare x‖ ^ 2 ≤
      (5 * t ^ 2) ^ a * (4 * t ^ 2) * D.invEnergy := by
  have hi := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  change Integrable (fun x : Phys => ‖D.weighted x‖ ^ 2 / ‖x‖ ^ 2) at hi
  have hb := (memLp_two_iff_integrable_sq_norm D.bare_mem.aestronglyMeasurable).mp D.bare_mem
  change Integrable (fun x : Phys => ‖D.bare x‖ ^ 2) at hb
  have hmeas : MeasurableSet {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have pt : ∀ x ∈ {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}, ‖D.bare x‖ ^ 2 ≤
      (5 * t ^ 2) ^ a * (4 * t ^ 2) * (‖D.weighted x‖ ^ 2 / ‖x‖ ^ 2) := by
    rintro x ⟨h1, h2⟩
    have hr : 0 < ‖x‖ := by linarith
    have hw : ‖D.weighted x‖ ^ 2 = (‖x‖ ^ 2 + t ^ 2) ^ (-a) * ‖D.bare x‖ ^ 2 := by
      rw [D.weighted_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (angularWeight_pos a ht _), mul_pow,
        angularWeight, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hpos : 0 < ‖x‖ ^ 2 + t ^ 2 := by positivity
    have e1 : (‖x‖ ^ 2 + t ^ 2) ^ a ≤ (5 * t ^ 2) ^ a :=
      Real.rpow_le_rpow hpos.le (by nlinarith) ha
    have e2 : ‖x‖ ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have key : ‖D.bare x‖ ^ 2 = (‖x‖ ^ 2 + t ^ 2) ^ a * ‖x‖ ^ 2 *
        ((‖x‖ ^ 2 + t ^ 2) ^ (-a) * ‖D.bare x‖ ^ 2 / ‖x‖ ^ 2) := by
      rw [Real.rpow_neg hpos.le]
      field_simp
    rw [hw]
    calc ‖D.bare x‖ ^ 2 = (‖x‖ ^ 2 + t ^ 2) ^ a * ‖x‖ ^ 2 *
          ((‖x‖ ^ 2 + t ^ 2) ^ (-a) * ‖D.bare x‖ ^ 2 / ‖x‖ ^ 2) := key
      _ ≤ _ := by gcongr
  calc ∫ x in {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}, ‖D.bare x‖ ^ 2
      ≤ ∫ x in {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t},
          (5 * t ^ 2) ^ a * (4 * t ^ 2) * (‖D.weighted x‖ ^ 2 / ‖x‖ ^ 2) :=
        setIntegral_mono_on hb.integrableOn (hi.const_mul _).integrableOn hmeas pt
    _ ≤ ∫ x, (5 * t ^ 2) ^ a * (4 * t ^ 2) * (‖D.weighted x‖ ^ 2 / ‖x‖ ^ 2) :=
        setIntegral_le_integral (hi.const_mul _)
          (Filter.Eventually.of_forall fun x => by positivity)
    _ = (5 * t ^ 2) ^ a * (4 * t ^ 2) * D.invEnergy := by
        rw [integral_const_mul]; rfl

end AngularEnergySection

/-- **Shell mass from a per-pad energy.** If the sections with column `u`, mask `J`, cutoff `χ`
and form representative `form` at width `t` exist and their infimal energy is at most `B`, the
bare local mass `‖χ J E_k u‖²` on the shell `t/2 < ‖x‖ < 2t` is at most `(5t²)^a · 4t² · B`. -/
theorem shell_mass_le_of_secEnergy {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {ny : ℕ} {A : AngularEnergyFibre H Q ny} {k : ℕ} {a t B : ℝ} {u : Lp H 2 μ} {J : H →L[ℂ] H}
    {χ : ℝ → ℝ} {form : Phys → Q} (ha : 0 ≤ a) (ht : 0 < t)
    (ne : (secEnergySet A k a t u J χ form).Nonempty) (hB : secEnergy A k a t u J χ form ≤ B) :
    ∫ x in {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}, ‖localizedTail k u J χ x‖ ^ 2 ≤
      (5 * t ^ 2) ^ a * (4 * t ^ 2) * B := by
  have hc : 0 ≤ (5 * t ^ 2) ^ a * (4 * t ^ 2) := by positivity
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨η', hη', hηη⟩ : ∃ η', 0 < η' ∧ (5 * t ^ 2) ^ a * (4 * t ^ 2) * η' < η := by
    refine ⟨η / ((5 * t ^ 2) ^ a * (4 * t ^ 2) + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨D, hu, hJ, hχ, -, hlt⟩ := exists_secEnergy_lt ne hη'
  have hie : D.invEnergy ≤ D.energy := by
    have h1 : 0 ≤ D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : 0 ≤ D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h4 : 0 ≤ D.formEnergy := integral_nonneg fun _ => sq_nonneg _
    unfold AngularEnergySection.energy; linarith
  have h := D.shell_mass_le ha ht
  have hbare : D.bare = localizedTail k u J χ := by
    simp only [AngularEnergySection.bare, hu, hJ, hχ]
  rw [hbare] at h
  calc _ ≤ (5 * t ^ 2) ^ a * (4 * t ^ 2) * D.invEnergy := h
    _ ≤ (5 * t ^ 2) ^ a * (4 * t ^ 2) * (B + η') :=
        mul_le_mul_of_nonneg_left ((hie.trans hlt.le).trans (by linarith)) hc
    _ < (5 * t ^ 2) ^ a * (4 * t ^ 2) * B + η := by nlinarith

end ThermalCrystals.Ground.ColumnEngine
