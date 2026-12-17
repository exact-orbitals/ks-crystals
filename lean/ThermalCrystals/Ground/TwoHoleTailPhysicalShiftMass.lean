import ThermalCrystals.Ground.TwoHoleTailYWordStep
import ThermalCrystals.Ground.TwoHoleTailLadder

/-!
# Wider-pad payment for the physical y-source mass

A bound between the two masked full graph norms pays both the target tail
of the root and all its lower angular modes. The latter cost uses the
existing projection-to-tail inequality. Each wider-pad full graph mass is
the sum of the form and transverse energies of the corresponding section.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

set_option maxHeartbeats 400000 in
/-- A localized mass is paid by the wider section of the same column,
mode and exponent. The dominated map may land in the graph space (full
mask) or in the kinetic space (value projection). -/
theorem physical_fullMass_le_wider_section {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (G : AngularChartDomain F Q H n) (J : G.Mask)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ i, ‖G.dy i f‖ ^ 2)
    (J₂ : F →L[ℂ] V) (u : Lp F 2 μ) (χ ψ : ℝ → ℝ)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ∞ μ) {B : ℝ} (hB : 0 ≤ B)
    (dom : ∀ r f, ‖χ r • J₂ f‖ ^ 2 ≤ B * ‖ψ r • J.full f‖ ^ 2)
    {k : ℕ} {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (D : AngularEnergySection G.fibre k a δ) (hu : D.u = G.kinetic.compLp u)
    (hJ : D.J = J.value) (hcut : D.χ = ψ)
    (hform : D.formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * D.χ ‖x‖) •
      J.form (G.spectator (angularTail k u x))) :
    (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ ‖x‖) • J₂ (angularTail k u x)‖ ^ 2) ≤
      B * D.energy := by
  have masked : MemLp (fun x : Phys => ψ ‖x‖ • J.full (angularTail k u x)) 2 μ :=
    hψ.smul (r := 2) (J.full.comp_memLp (angularTail k u))
  have weight : MemLp (fun x : Phys => angularWeight a δ ‖x‖) ∞ μ := memLp_top_physicalAngularWeight ha hδ
  have m : MemLp (fun x : Phys => (angularWeight a δ ‖x‖ * ψ ‖x‖) • J.full (angularTail k u x)) 2 μ := by
    have nested : MemLp (fun x : Phys => angularWeight a δ ‖x‖ • (ψ ‖x‖ • J.full (angularTail k u x))) 2 μ :=
      weight.smul (r := 2) masked
    simpa only [smul_smul] using nested
  have intg := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  have full := ConormalChartColumns.fullMass_eq G J norming D u hu hJ hform
  rw [hcut] at full
  have sub : D.formEnergy + D.yEnergy ≤ D.energy := by
    change _ ≤ D.xEnergy + D.invEnergy + D.yEnergy + D.formEnergy
    linarith [D.xEnergy_nonneg, D.invEnergy_nonneg]
  calc
    _ ≤ ∫ x : Phys, B * ‖(angularWeight a δ ‖x‖ * ψ ‖x‖) • J.full (angularTail k u x)‖ ^ 2 := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (intg.const_mul B)
      filter_upwards with x
      have d := mul_le_mul_of_nonneg_left (dom ‖x‖ (angularTail k u x))
        (sq_nonneg (angularWeight a δ ‖x‖))
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at d ⊢
      simpa only [mul_assoc, mul_left_comm, mul_comm] using d
    _ = B * (D.formEnergy + D.yEnergy) := by rw [integral_const_mul, full]
    _ ≤ _ := mul_le_mul_of_nonneg_left sub hB

/-- A shifted root mask dominated by the wider physical mask charges exactly
the matching wider tail section and the wider lower slots. -/
theorem physical_yMass_le_wider_sections (G : AngularChartDomain F Q H n) (J : G.Mask)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ i, ‖G.dy i f‖ ^ 2)
    (J₂ : F →L[ℂ] F) (u : Lp F 2 μ) (χ ψ : ℝ → ℝ)
    (hm : Measurable χ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ∞ μ)
    (hψ : MemLp (fun x : Phys => ψ ‖x‖) ∞ μ) {B : ℝ} (hB : 0 ≤ B)
    (dom : ∀ r f, ‖χ r • J₂ f‖ ^ 2 ≤ B * ‖ψ r • J.full f‖ ^ 2)
    {k : ℕ} {a δ ε : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (he : ε < 1 / 4)
    (D : AngularEnergySection G.fibre k a δ) (hu : D.u = G.kinetic.compLp u)
    (hJ : D.J = J.value) (hcut : D.χ = ψ)
    (hform : D.formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * D.χ ‖x‖) •
      J.form (G.spectator (angularTail k u x)))
    (L : ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ)
    (hLu : ∀ d, (L d).u = G.kinetic.compLp u) (hLJ : ∀ d, (L d).J = J.value)
    (hLcut : ∀ d, (L d).χ = ψ)
    (hLform : ∀ d, (L d).formRep =ᵐ[μ] fun x =>
      (angularWeight (angularExponent d ε) δ ‖x‖ * (L d).χ ‖x‖) •
        J.form (G.spectator (angularTail d u x))) :
    ConormalChartColumns.yMass J₂ χ a δ ε k u ≤ B * (D.energy + ∑ d : Fin k, (L d).energy) := by
  have top := physical_fullMass_le_wider_section G J norming J₂ u χ ψ hψ hB dom ha hδ D hu hJ hcut hform
  have proj := ConormalChartColumns.lower_le_fullMass J₂ u χ hm hχ he hδ k
  have each (d : Fin k) :
      (∫ x : Phys, ‖(angularWeight (angularExponent d ε) δ ‖x‖ * χ ‖x‖) •
        J₂ (angularTail d u x)‖ ^ 2) ≤ B * (L d).energy := by
    have pos : 0 ≤ angularExponent d.val ε := by
      unfold angularExponent
      have hd : 0 ≤ (d.val : ℝ) := d.val.cast_nonneg
      linarith
    exact physical_fullMass_le_wider_section G J norming J₂ u χ ψ hψ hB dom pos hδ
      (L d) (hLu d) (hLJ d) (hLcut d) (hLform d)
  unfold ConormalChartColumns.yMass
  calc
    _ ≤ (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ ‖x‖) • J₂ (angularTail k u x)‖ ^ 2) +
        ∑ d : Fin k, ∫ x : Phys, ‖(angularWeight (angularExponent d ε) δ ‖x‖ * χ ‖x‖) •
          J₂ (angularTail d u x)‖ ^ 2 := add_le_add (le_refl _) proj
    _ ≤ B * D.energy + ∑ d : Fin k, B * (L d).energy :=
      add_le_add top (Finset.sum_le_sum fun d _ => each d)
    _ = _ := by rw [mul_add, Finset.mul_sum]

end ThermalCrystals.Ground.ColumnEngine
