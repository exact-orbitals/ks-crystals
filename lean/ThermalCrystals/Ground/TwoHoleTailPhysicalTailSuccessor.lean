import ThermalCrystals.Ground.TwoHoleTailPhysicalGeneratorGradient
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootTailDilation

/-! Index the original chart step by the entire prefix and the
next conormal generator. Only this step needs the Cartesian weak
gradient. Transverse limits carry the compact test identity. -/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground.ColumnEngine

open private projected_radius from ThermalCrystals.Ground.TwoHoleTailPhysicalRootTailDilation

local notation "μ" => (volume : Measure Phys)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem generator_step (X : ConormalGenerator) (k : ℕ)
    (u v : Lp H 2 μ) (g : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient u (fun i => ⇑(g i)))
    (step : ⇑v =ᵐ[μ] X.ofGradient (fun i => ⇑(g i))) (Ω : Set Phys) :
    X.WeakDerivativeOn Ω (angularTail k u) (angularTail k v) := by
  have mem : u ∈ physicalH1 H := ⟨g, weak⟩
  obtain ⟨h, dh⟩ := angularTail_mem_physicalH1 k mem
  have read : ∀ᵐ x ∂μ, v x = ‖x‖ • physicalGeneratorGradient g X x := by
    filter_upwards [step, physical_generator_gradient_read X g] with x hx hy
    exact hx.trans hy
  have result := projected_radius k v (physicalGeneratorGradient g X) read
  rw [← physical_generator_gradient_tail X k u g h weak dh] at result
  intro φ sm cp inside
  refine (X.weakDerivative_ofGradient Ω (Lp.memLp (angularTail k u))
    (fun i => Lp.memLp (h i)) dh φ sm cp inside).trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [result, physical_generator_gradient_read X h] with x hx hy
  rw [hy, hx]

theorem physical_tail_successor {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {E : F →L[ℂ] H} {Ncol : ℕ} (Cr : ConormalChartColumns E Ncol)
    (σ : List ConormalGenerator) (hσ : σ.length < Ncol) (X : ConormalGenerator) (k : ℕ)
    (Ω : Set Phys) :
    X.WeakDerivativeOn Ω (angularTail k (E.compLp (Cr.column σ)))
      (angularTail k (E.compLp (Cr.column (X :: σ)))) := by
  have weak : HasHilbertWeakGradient ⇑(E.compLp (Cr.column σ)) (fun i => ⇑(Cr.dx σ i)) :=
    chartWeakGradient_congr_ae (Cr.weak σ hσ) (Filter.EventuallyEq.symm (E.coeFn_compLp _))
      (fun _ => .rfl)
  have read : ⇑(E.compLp (Cr.column (X :: σ))) =ᵐ[μ] fun x => E (Cr.column (X :: σ) x) :=
    E.coeFn_compLp (Cr.column (X :: σ))
  exact generator_step X k _ _ (Cr.dx σ) weak
    (Filter.EventuallyEq.trans read (Cr.successor X σ hσ)) Ω

end ThermalCrystals.Ground.ColumnEngine
