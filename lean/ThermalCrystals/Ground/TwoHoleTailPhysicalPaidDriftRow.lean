import ThermalCrystals.Ground.TwoHoleTailPhysicalPaidDrift
import ThermalCrystals.Ground.GenericConormalInteriorStep

/-! The quotient equation and its single paid graph term use the same test. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

open TransverseDomain ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

variable {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} {G : AngularChartDomain F Q H n}

/-- A single pad. The input agreement is the twice-masked physical
agreement with the normalized constant. The reverse zero is supplied on
the same plateau. No additional Leibniz source occurs in the row. -/
theorem physical_paid_drift_row (s : ConormalInteriorStep G) {N : ℕ}
    (Cr : ConormalChartColumns G.kinetic N) (c : ℝ) (S S' : F →L[ℂ] F) (Lk : H →L[ℂ] H)
    (hES : ∀ w, G.kinetic (S w) = Lk (G.kinetic w))
    (hk : ∀ a w, ⟪G.kinetic a, G.kinetic (S w)⟫_ℂ = ⟪G.kinetic (S' a), G.kinetic w⟫_ℂ)
    (row : s.Row (Cr.column []))
    (reverse : ∀ f (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s.U →
      tagFormRow G.kinetic s.Z s.fullForm.val (Cr.column []) φ (S' (s.J.full (s.J.full f))) = 0)
    (Gy : ConormalChartForm F s.U) (Bf : F →L⋆[ℂ] F →L[ℂ] ℂ)
    (agree : ∀ f y z, (yQuotientChartForm s.openU s.fullForm c S S').val y (s.J.full (s.J.full f)) z =
      (Gy.addConstant s.openU Bf).val y (s.J.full (s.J.full f)) z)
    (J₂ : F →L[ℂ] F) (wide : G.Mask) {ζmax Cη B : ℝ}
    (paid : DriftPayment H Bf s.J.full J₂ (wide.value.comp G.kinetic) ζmax Cη B)
    (hn : 0 ≤ physicalDriftCost ζmax Cη B)
    (χ : ℝ → ℝ) (sm : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖))
    (cp : HasCompactSupport (fun x : Phys => χ ‖x‖)) {radius : ℝ}
    (vanish : ∀ r > radius, χ r = 0) (inside : closedBall (0:Phys) radius ⊆ s.U) :
    let C := Cr.quotient c S Lk hES
    ∃ corr : List ConormalGenerator → (ProductChartGraph 3 F H →L⋆[ℂ] ℂ),
      (∀ (word : List ConormalGenerator) (k : ℕ) (a δ : ℝ), 0 < δ → ∀ t : ProductChartGraph 3 F H,
        (⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖ * χ ‖x‖)^2 •
          s.J.full (s.J.full (angularTail k (C.column word) x))) →
        ‖corr word t‖ ≤ physicalDriftCost ζmax Cη B *
          Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖ * χ ‖x‖) •
            s.J.full (angularTail k (C.column word) x)‖^2) *
          Real.sqrt (driftMass J₂ (wide.value.comp G.kinetic) χ a δ k (Cr.column word))) ∧
      ∀ word : List ConormalGenerator, word.length < N →
        ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ s.U → ∀ f,
        tagFormRow G.kinetic s.Z s.fullForm.val (C.column word) φ (s.J.full (s.J.full f)) =
          ((conormalWordSources word).map (fun t =>
            C.term s.F₀ s.Z t φ (s.J.full (s.J.full f)))).sum +
          ((ySources word).map (fun t => Cr.term Gy s.Z t φ (s.J.full (s.J.full f)))).sum +
          corr word (realChartTensor G.kinetic hs hc (s.J.full (s.J.full f))) := by
  classical
  intro C
  let T := angularTransverseForm G.kinetic G.dy s.vel.derivative s.ζ s.κ
  let Glit := yQuotientChartForm s.openU s.fullForm c S S'
  have decomp (word : List ConormalGenerator) (hw : word.length < N) :=
    masked_ySource_graph Cr C s.openU s.bounded s.F₀ Gy Glit T Bf s.J.full agree s.Z word hw
  let corr : List ConormalGenerator → (ProductChartGraph 3 F H →L⋆[ℂ] ℂ) :=
    fun w => if hw : w.length < N then (decomp w hw).choose else 0
  refine ⟨corr, ?_, ?_⟩
  · intro w k a δ hδ t test
    by_cases hw : w.length < N
    · simp only [corr, dif_pos hw]
      exact physical_paid_drift_test paid (Cr.column w) _ (decomp w hw).choose_spec.2.1
        χ sm cp vanish inside (C.column w) k a δ hδ t test
    · simp only [corr, dif_neg hw, ContinuousLinearMap.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  · intro w hw φ hs hc hu f
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hw
    have lit := yquotient_word_row (G.embed_inj.comp G.spec_inj : Function.Injective G.kinetic)
      Cr s.openU s.bounded s.Z c s.fullForm S S' Lk hES hk hN
      (fun ψ a => tagFormRow G.kinetic s.Z s.fullForm.val (Cr.column []) ψ a)
      (fun _ _ _ _ _ => rfl) w hw.le (s.J.full (s.J.full f))
      (fun ψ hψ hcp hv => row ψ hψ hcp hv f) (reverse f) φ hs hc hu
    simp only [corr, dif_pos hw]
    exact lit.trans ((decomp w hw).choose_spec.2.2 φ hs hc hu f)

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep
