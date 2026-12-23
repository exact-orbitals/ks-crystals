module

public import ThermalCrystals.Ground.OneHoleResidualAnnularTest

/-! # Bounds on the ambient terms of the annular residual row -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The lifted kinetic, bounded radial drift and scalar terms of the one-hole row. -/
def oneHoleResidualJetBase {k : ℕ} (κ b : ℝ)
    (J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k → H) (X : MixedSobolev.PartialWaveSpace k) : H :=
  (1 / 2 : ℝ) • (∑ j, J [j, j] X) -
    κ • (∑ j, (‖X‖⁻¹ * X j) • J [j] X) + b • J [] X

private theorem oneHoleResidualJetBase_le {k : ℕ} (κ b : ℝ)
    (J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k → H) (X : MixedSobolev.PartialWaveSpace k)
    {A : ℝ} (hA : ∀ w : List (Fin (2 * k + 3)), w.length ≤ 2 → ‖J w X‖ ≤ A) :
    ‖oneHoleResidualJetBase κ b J X‖ ≤
      ((2 * (k : ℝ) + 3) * (1 / 2 + |κ|) + |b|) * A := by
  have hv (j : Fin (2 * k + 3)) : |‖X‖⁻¹ * X j| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases hz : ‖X‖ = 0
    · simp [hz]
    have h := PiLp.norm_apply_le X j
    calc
      _ ≤ ‖X‖⁻¹ * ‖X‖ := mul_le_mul_of_nonneg_left (by simpa using h) (inv_nonneg.mpr (norm_nonneg _))
      _ = 1 := inv_mul_cancel₀ hz
  have hLap : ‖∑ j, J [j, j] X‖ ≤ (2 * (k : ℝ) + 3) * A := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (2 * k + 3), A := Finset.sum_le_sum fun j _ => hA [j, j] (by simp)
      _ = _ := by simp [nsmul_eq_mul]
  have hDrift : ‖∑ j, (‖X‖⁻¹ * X j) • J [j] X‖ ≤ (2 * (k : ℝ) + 3) * A := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin (2 * k + 3), A := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hA [j] (by simp))
      _ = _ := by simp [nsmul_eq_mul]
  unfold oneHoleResidualJetBase
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  calc
    _ ≤ (1 / 2 : ℝ) * ((2 * (k : ℝ) + 3) * A) + |κ| * ((2 * (k : ℝ) + 3) * A) + |b| * A :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hLap (by norm_num))
        (mul_le_mul_of_nonneg_left hDrift (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (hA [] (by simp)) (abs_nonneg _))
    _ = _ := by ring

private theorem oneHoleResidualJetBase_measurable {k : ℕ} (κ b : ℝ)
    (J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k → H)
    (hM : ∀ w, w.length ≤ 2 → AEStronglyMeasurable (J w) volume) :
    AEStronglyMeasurable (oneHoleResidualJetBase κ b J) volume := by
  have hCoef (j : Fin (2 * k + 3)) : Measurable fun X : MixedSobolev.PartialWaveSpace k => ‖X‖⁻¹ * X j :=
    measurable_norm.inv.mul (PiLp.continuous_apply 2 (fun _ : Fin (2 * k + 3) => ℝ) j).measurable
  have hLap : AEStronglyMeasurable (fun X => ∑ j, J [j, j] X) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => hM [j, j] (by simp)
  have hDrift : AEStronglyMeasurable (fun X => ∑ j, (‖X‖⁻¹ * X j) • J [j] X) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hCoef j).aestronglyMeasurable.smul (hM [j] (by simp))
  exact ((hLap.const_smul (1 / 2 : ℝ)).sub (hDrift.const_smul κ)).add ((hM [] (by simp)).const_smul b)

private theorem norm_jet_component_ae_le {k : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    {J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k → K}
    (hJ : IsHilbertSobolevJet (k + 4) J) (w : List (Fin (2 * k + 3))) (hw : w.length ≤ 2)
    {A : ℝ} (hbound : ∀ X, ‖hilbertRep (J w) X‖ ≤ A) :
    ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), ‖J w X‖ ≤ A := by
  have hJw : IsHilbertSobolevJet (k + 2) (fun v => J (v ++ w)) :=
    hJ.from_component w (by omega)
  have hEq : hilbertRep (J w) =ᵐ[(volume : Measure (MixedSobolev.PartialWaveSpace k))] J w := by
    simpa only [List.nil_append] using (sobolevEmbed_continuous_ae hJw
      (show 2 * k + 3 < 2 * (k + 2) by omega)).2
  filter_upwards [hEq] with X hX
  rw [← hX]
  exact hbound X

/-- The ambient jet bounds the annular averages of its kinetic, drift and scalar terms. -/
theorem oneHoleResidualJetBase_average_bound (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k → K),
      IsHilbertSobolevJet (k + 4) J → ∀ C : ℝ, hilbertJetNormSq J (k + 4) ≤ C →
      ∀ (κ b ε : ℝ), 0 < ε →
        let f := fun X => oneHoleResidualAnnularTest k ε X • oneHoleResidualJetBase κ b J X
        Integrable f volume ∧
        ‖∫ X, f X‖ ≤ ((2 * (k : ℝ) + 3) * (1 / 2 + |κ|) + |b|) * Real.sqrt (D * C) := by
  obtain ⟨D, hD, hSup⟩ := oneHole_second_order_jet_sup_bound k
  refine ⟨D, hD, ?_⟩
  intro K _ _ _ _ _ J hJ C hC κ b ε hε f
  have hC0 := (hilbertJetNormSq_nonneg J (k + 4)).trans hC
  have hWord (w : List (Fin (2 * k + 3))) (hw : w.length ≤ 2) :
      ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), ‖J w X‖ ≤ Real.sqrt (D * C) := by
    apply norm_jet_component_ae_le hJ w hw
    intro X
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg hD hC0)]
    exact (hSup K J hJ w hw X).trans (mul_le_mul_of_nonneg_left hC hD)
  have hAll : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)),
      ∀ w : List (Fin (2 * k + 3)), w.length ≤ 2 → ‖J w X‖ ≤ Real.sqrt (D * C) := by
    apply ae_all_iff.mpr
    intro w
    by_cases hw : w.length ≤ 2
    · exact (hWord w hw).mono fun _ hv _ => hv
    · exact ae_of_all _ fun _ hs => (hw hs).elim
  have hNorm : ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 ε)),
      ‖oneHoleResidualJetBase κ b J X‖ ≤
        ((2 * (k : ℝ) + 3) * (1 / 2 + |κ|) + |b|) * Real.sqrt (D * C) :=
    ae_restrict_of_ae (hAll.mono fun X hX => oneHoleResidualJetBase_le κ b J X hX)
  have hFit : AEStronglyMeasurable (oneHoleResidualJetBase κ b J) volume :=
    oneHoleResidualJetBase_measurable κ b J fun w hw =>
      (hJ.memLp w (hw.trans (by omega))).aestronglyMeasurable
  exact oneHoleResidualAnnularTest_average_bound k hε hFit hNorm

end ThermalCrystals.Ground
