import ThermalCrystals.Ground.TwoHoleTailAssemblyWeakClosed

/-!
# Projected second-y readout on a fixed pad

For one word and one regularizer, pass the paid sections to the identified
kinetic limit and expose its localized kinetic and statement-scale form
representatives. No target in the unmasked column graph is needed.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H Q Qstat : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup Qstat] [NormedSpace ℂ Qstat]
  {ny : ℕ}

/-- `hlim` identifies the kinetic quotient limit for the chosen second y-word.
`hread` identifies its regularized and masked projection with the requested
field, so no commutation with a physical y mask is asserted. The form transport
and its evaluation identity are inputs at the statement scale. -/
theorem projected_second_y_of_paid_sections (A : AngularEnergyFibre H Q ny) (hA : A.JetClosed)
    {k : ℕ} {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (J : H →L[ℂ] H) (χ : ℝ → ℝ) (hχ : Measurable χ)
    {Cχ : ℝ} (hCχ : ∀ r, |χ r| ≤ Cχ)
    {s : ℕ → Lp H 2 μ} (u₂ : Lp H 2 μ) (hlim : WeakTo s u₂)
    (D : ℕ → AngularEnergySection A k a δ)
    (hu : ∀ m, (D m).u = s m) (hJ : ∀ m, (D m).J = J) (hχD : ∀ m, (D m).χ = χ)
    {K : ℝ} (hpaid : ∀ m, (D m).energy ≤ K)
    (target : Phys → H)
    (hread : localizedTail k u₂ J (fun r => angularWeight a δ r * χ r) =ᵐ[μ] target)
    (evaluation : Qstat →L[ℂ] H) (lift : Q →L[ℂ] Qstat)
    (hevaluation : ∀ q, evaluation (lift q) = A.embed q) :
    ∃ d : AngularEnergySection A k a δ,
      d.u = u₂ ∧ d.J = J ∧ d.χ = χ ∧ d.energy ≤ 5 * K ∧
      MemLp target 2 μ ∧ MemLp (fun x => lift (d.formRep x)) 2 μ ∧
      (∀ᵐ x ∂μ, evaluation (lift (d.formRep x)) = target x) ∧
      ∀ x, ‖lift (d.formRep x)‖ ≤ ‖lift‖ * ‖d.formRep x‖ := by
  obtain ⟨d, hud, hJd, hχd, hd⟩ :=
    section_of_weak_columns_closed A hA ha hδ J χ hχ hCχ hlim D hu hJ hχD hpaid
  have hkin : MemLp (localizedTail k u₂ J (fun r => angularWeight a δ r * χ r)) 2 μ := by
    simpa only [hud, hJd, hχd] using d.weighted_mem
  have hform : ∀ᵐ x ∂μ,
      A.embed (d.formRep x) = localizedTail k u₂ J (fun r => angularWeight a δ r * χ r) x := by
    simpa only [hud, hJd, hχd] using d.form_coe
  have hlift : MemLp (fun x => lift (d.formRep x)) 2 μ :=
    lift.comp_memLp' d.form_mem
  refine ⟨d, hud, hJd, hχd, hd, MemLp.ae_eq hread hkin, hlift, ?_, fun x => lift.le_opNorm _⟩
  filter_upwards [hform, hread] with x hx hr
  exact (hevaluation (d.formRep x)).trans (hx.trans hr)

end ThermalCrystals.Ground.ColumnEngine
