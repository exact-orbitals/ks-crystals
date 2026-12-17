import ThermalCrystals.Ground.GenericAngularEnergy
import ThermalCrystals.Ground.GenericAngularPrimitiveDomain
import ThermalCrystals.Ground.PartialWaveGradientLinearity

/-!
# The regularized angular energy depends only on the localized vector

An `AngularEnergySection` stores the weak x-gradient, the y-derivatives and the form
representative of `J W χ w E_k u`. All three are determined almost everywhere by the vector
itself: weak gradients are unique, the y-derivative graph of a chart is single valued, and the
form embedding is injective. So two sections with the same column, multiplier and cutoff have
the same energy (`AngularEnergySection.energy_eq`).

The 2B (`twoHole_conormal_tail_2B_statement`) induction uses this to define its energy at each index as the energy of any section,
and to compare it with the bound from the paid Lemma E, which produces a possibly different
section of the same vector.
-/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ}

namespace AngularEnergySection

variable {A : AngularEnergyFibre H Q ny} {k : ℕ} {a δ : ℝ}

/-- Two sections with the same column, multiplier and cutoff have the same energy, when the
y-derivative graphs are single valued. -/
theorem energy_eq (single : ∀ i (h : H), ((0:H), h) ∈ A.derivativeGraph i → h = 0)
    (D₁ D₂ : AngularEnergySection A k a δ) (hu : D₁.u = D₂.u) (hJ : D₁.J = D₂.J)
    (hχ : D₁.χ = D₂.χ) : D₁.energy = D₂.energy := by
  have hw : D₁.weighted = D₂.weighted := by
    simp only [weighted, hu, hJ, hχ]
  have hx : D₁.xEnergy = D₂.xEnergy := by
    have w₁ := D₁.dx_weak
    have w₂ := D₂.dx_weak
    change HasHilbertWeakGradient D₁.weighted D₁.dx at w₁
    change HasHilbertWeakGradient D₂.weighted D₂.dx at w₂
    rw [hw] at w₁
    have e (i : Fin 3) : D₁.dx i =ᵐ[volume] D₂.dx i :=
      weakGradientN_unique (n := 3) (Filter.EventuallyEq.refl _ _)
        (fun j => (D₁.dx_mem j).locallyIntegrable (by norm_num))
        (fun j => (D₂.dx_mem j).locallyIntegrable (by norm_num)) w₁ w₂ i
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr e] with x hx
    simp only [hx]
  have hy : D₁.yEnergy = D₂.yEnergy := by
    have e (i : Fin ny) : D₁.dy i =ᵐ[volume] D₂.dy i := by
      filter_upwards [D₁.dy_weak i, D₂.dy_weak i] with x h₁ h₂
      change (D₁.weighted x, D₁.dy i x) ∈ A.derivativeGraph i at h₁
      change (D₂.weighted x, D₂.dy i x) ∈ A.derivativeGraph i at h₂
      rw [hw] at h₁
      have d := (A.derivativeGraph i).sub_mem h₁ h₂
      rw [Prod.mk_sub_mk, sub_self] at d
      exact sub_eq_zero.mp (single i _ d)
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr e] with x hx
    simp only [hx]
  have hf : D₁.formEnergy = D₂.formEnergy := by
    apply integral_congr_ae
    filter_upwards [D₁.form_coe, D₂.form_coe] with x h₁ h₂
    change A.embed (D₁.formRep x) = D₁.weighted x at h₁
    change A.embed (D₂.formRep x) = D₂.weighted x at h₂
    rw [hw, ← h₂] at h₁
    rw [A.injective h₁]
  have hi : D₁.invEnergy = D₂.invEnergy := by simp only [invEnergy, hw]
  simp only [energy, hx, hy, hf, hi]

end AngularEnergySection

/-- The chart fibre has single-valued y-derivative graphs. -/
theorem AngularChartDomain.fibre_single {F Q' H' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup Q'] [InnerProductSpace ℂ Q'] [CompleteSpace Q']
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] {n : ℕ}
    (G : AngularChartDomain F Q' H' n) :
    ∀ i (h : H'), ((0:H'), h) ∈ G.fibre.derivativeGraph i → h = 0 :=
  fun i h hh => G.derivative_singleValued i h hh

end ThermalCrystals.Ground.ColumnEngine
