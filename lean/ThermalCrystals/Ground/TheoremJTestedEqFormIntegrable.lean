import ThermalCrystals.Ground.TheoremJTestedEqFormSlice

/-! # Integrability of the tested form term on the chart ball

Let `W` be a carrier section of the masked chart column on the chart ball of radius `ρ`, and let
`t(y) = (u_R(y; ·) + p(0, y)) Θ` be the receiver multiplier
tests for `y` in the ball of radius `ρ`. Almost everywhere on the chart ball,
`q_{(0,y)}[Θ, J₀ F(x, y)] = ⟨θ, W⟩ − C ⟨Θ, ev W⟩ + ⟨t(y), ev W⟩`. When `t` is bounded and
measurable on the ball, the right side is bounded by a multiple of `‖W‖`, which is integrable on
the bounded ball; so the tested form term is integrable there.

* `GroundCell.testedPair_chart_integrableOn`: the a.e. formula and integrability, for a given
  bounded measurable family of tests.

`TheoremJTestedEqFormTests.lean` builds measurable tests from uniform bounds alone.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private greenProjection_openQuotient greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

/-- **Integrability of the right side.** For a contraction `I`, an `L²` field `W` on
`Phys × Phys` and a family `t` bounded and a.e. strongly measurable on the ball of radius `ρ`,
`z ↦ ⟨θ, W z⟩ − C ⟨Θ, I (W z)⟩ + ⟨t z.2, I (W z)⟩` is integrable on the chart ball. -/
theorem integrableOn_testedForm_rhs {K Car : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup Car] [InnerProductSpace ℂ Car] (I : Car →L[ℂ] K) (hI : ‖I‖ ≤ 1)
    (θ : Car) (Θ : K) (C : ℝ) {ρ : ℝ} (W : Lp Car 2 (volume : Measure (Phys × Phys)))
    (t : Phys → K) (htm : AEStronglyMeasurable t (volume.restrict (ball (0 : Phys) ρ))) {Bt : ℝ}
    (htb : ∀ y ∈ ball (0 : Phys) ρ, ‖t y‖ ≤ Bt) :
    IntegrableOn (fun z : Phys × Phys => inner ℂ θ (W z) - C * inner ℂ Θ (I (W z)) +
      inner ℂ (t z.2) (I (W z))) (ball (0 : Phys × Phys) ρ) := by
  have hy (z : Phys × Phys) (hz : z ∈ ball (0 : Phys × Phys) ρ) : z.2 ∈ ball (0 : Phys) ρ :=
    mem_ball_zero_iff.2 ((norm_snd_le z).trans_lt (mem_ball_zero_iff.1 hz))
  have : IsFiniteMeasure ((volume : Measure (Phys × Phys)).restrict (ball (0 : Phys × Phys) ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hμ : (volume : Measure (Phys × Phys)).restrict (ball (0 : Phys × Phys) ρ) =
      ((volume : Measure Phys).restrict (ball (0 : Phys) ρ)).prod
        ((volume : Measure Phys).restrict (ball (0 : Phys) ρ)) := by
    rw [Measure.prod_restrict, ball_prod_same, Measure.volume_eq_prod]
    rfl
  have hWm : AEStronglyMeasurable (fun z => W z)
      ((volume : Measure (Phys × Phys)).restrict (ball (0 : Phys × Phys) ρ)) :=
    (Lp.aestronglyMeasurable W).restrict
  have hIW : AEStronglyMeasurable (fun z => I (W z))
      ((volume : Measure (Phys × Phys)).restrict (ball (0 : Phys × Phys) ρ)) :=
    I.continuous.comp_aestronglyMeasurable hWm
  have htz : AEStronglyMeasurable (fun z : Phys × Phys => t z.2)
      ((volume : Measure (Phys × Phys)).restrict (ball (0 : Phys × Phys) ρ)) := by
    rw [hμ]
    exact htm.comp_snd
  have hWi : Integrable (fun z => ‖W z‖)
      ((volume : Measure (Phys × Phys)).restrict (ball (0 : Phys × Phys) ρ)) :=
    (((Lp.memLp W).restrict (ball (0 : Phys × Phys) ρ)).integrable one_le_two).norm
  have hev (w : Car) : ‖I w‖ ≤ ‖w‖ :=
    (I.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) hI)
  refine (hWi.const_mul (‖θ‖ + |C| * ‖Θ‖ + Bt)).mono'
    (((aestronglyMeasurable_const.inner hWm).sub
      (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.inner hIW))).add
      (htz.inner hIW)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hmem
  have h1 : ‖inner ℂ θ (W z)‖ ≤ ‖θ‖ * ‖W z‖ := norm_inner_le_norm _ _
  have h2 : ‖(C : ℂ) * inner ℂ Θ (I (W z))‖ ≤ |C| * ‖Θ‖ * ‖W z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hev _) (norm_nonneg _))) (abs_nonneg _)
  have h3 : ‖inner ℂ (t z.2) (I (W z))‖ ≤ Bt * ‖W z‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (htb z.2 (hy z hmem)) (hev _) (norm_nonneg _)
      ((norm_nonneg _).trans (htb z.2 (hy z hmem))))
  calc _ ≤ ‖inner ℂ θ (W z) - (C : ℂ) * inner ℂ Θ (I (W z))‖ + ‖inner ℂ (t z.2) (I (W z))‖ :=
        norm_add_le _ _
    _ ≤ ‖inner ℂ θ (W z)‖ + ‖(C : ℂ) * inner ℂ Θ (I (W z))‖ + ‖inner ℂ (t z.2) (I (W z))‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ _ := by nlinarith [norm_nonneg (W z)]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- **Integrability of the tested form term (4c)** for a given family of receiver tests `t`,
bounded by `Bt` and almost everywhere strongly measurable on the ball of radius `ρ`. -/
theorem testedPair_chart_integrableOn (hN : 2 ≤ M.q * l ^ 3)
    {hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
    {g g' : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (c R : Phys) {δJ C : ℝ}
    (hcR : cellPoint (Λ.supercell l hl) R - cellPoint (Λ.supercell l hl) c ≠ 0) (hδ : 0 < δJ)
    (Q : Γ.NormingExteriorForm hN' g' (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) δJ C) (θ : Q.Carrier) {ρ : ℝ}
    (W : Lp Q.Carrier 2 (volume : Measure (Phys × Phys)))
    (hW : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys × Phys) ρ)),
      Q.evaluation (W z) =
        twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R z))
    (t : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (htm : AEStronglyMeasurable t (volume.restrict (ball (0 : Phys) ρ))) {Bt : ℝ}
    (htb : ∀ y ∈ ball (0 : Phys) ρ, ‖t y‖ ≤ Bt)
    (hB : ∀ y ∈ ball (0 : Phys) ρ, ∃ Bd : ℝ,
      ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2), Q.evaluation θ p ≠ 0 →
        |twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) y p.2.2.2| ≤ Bd)
    (ht : ∀ y ∈ ball (0 : Phys) ρ,
      t y =ᵐ[columnMeasure' (Λ.supercell l hl) (M.q * l ^ 3 - 2)] fun p =>
        ((twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) R) y p.2.2.2 +
          twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) 0 y : ℝ) : ℂ) * Q.evaluation θ p) :
    (∀ᵐ z ∂(volume.restrict (ball (0 : Phys × Phys) ρ)),
      Γ.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
          (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 z.2 (Q.evaluation θ)
          (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R z)) =
        inner ℂ θ (W z) - C * inner ℂ (Q.evaluation θ) (Q.evaluation (W z)) +
          inner ℂ (t z.2) (Q.evaluation (W z))) ∧
    IntegrableOn (fun z : Phys × Phys =>
      Γ.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
          (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 z.2 (Q.evaluation θ)
          (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R z)))
      (ball (0 : Phys × Phys) ρ) := by
  have hy (z : Phys × Phys) (hz : z ∈ ball (0 : Phys × Phys) ρ) : z.2 ∈ ball (0 : Phys) ρ :=
    mem_ball_zero_iff.2 ((norm_snd_le z).trans_lt (mem_ball_zero_iff.1 hz))
  have hform : ∀ᵐ z ∂(volume.restrict (ball (0 : Phys × Phys) ρ)),
      Γ.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
          (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 z.2 (Q.evaluation θ)
          (twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) δJ (Γ.twoHoleChartColumn hN c R z)) =
        inner ℂ θ (W z) - C * inner ℂ (Q.evaluation θ) (Q.evaluation (W z)) +
          inner ℂ (t z.2) (Q.evaluation (W z)) := by
    filter_upwards [hW, ae_restrict_mem measurableSet_ball] with z hz hmem
    obtain ⟨Bd, hBd⟩ := hB z.2 (hy z hmem)
    have h := Γ.testedPair_eq hcR hδ Q θ (W z) 1 z.2 hBd (t z.2) (ht z.2 (hy z hmem))
    rw [Complex.ofReal_one, one_smul, one_mul] at h
    exact (congrArg (fun v => Γ.twoHoleRegularFormPair hN' g (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) c))
      (twoHoleSiteCharge M l hl (cellPoint (Λ.supercell l hl) R)) 0 z.2 (Q.evaluation θ) v)
      hz.symm).trans h
  exact ⟨hform, (integrableOn_testedForm_rhs Q.evaluation Q.contractive θ (Q.evaluation θ) C W t
    htm htb).congr_fun_ae (hform.mono fun z h => h.symm)⟩

end GroundCell
end ThermalCrystals.Ground
