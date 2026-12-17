import ThermalCrystals.QuotientGridEquation
import ThermalCrystals.QuotientRealComponents

/-! The real equation to which interior scalar regularity applies, for the
actual chosen mesh orbital and physical ball. The same witness of Fourier
H¹ works for both real components and all compact real tests. -/
open MeasureTheory Complex Set
open scoped ENNReal ContDiff
noncomputable section
namespace ThermalCrystals.Quotient

/-- The same ellipticity interval holds with physical volume on every
translated chart and hence on every interior ball. -/
theorem lifted_ground_ellipticity (L : Lattice) {g : Cell → ℝ} {m M : ℝ}
    (hm : 0 ≤ m) (hg : ∀ᵐ θ ∂μcell, m ≤ g θ ∧ g θ ≤ M) :
    ∀ᵐ x ∂(volume : Measure Phys), m^2 ≤ L.lift (fun θ => g θ^2) x ∧
      L.lift (fun θ => g θ^2) x ≤ M^2 := by
  have h₁ : g =ᵐ[μcell] fun θ => max m (g θ) := hg.mono fun _ h => (max_eq_right h.1).symm
  have h₂ : g =ᵐ[μcell] fun θ => min M (g θ) := hg.mono fun _ h => (min_eq_right h.2).symm
  filter_upwards [ae_lift_eq_of_ae L h₁, ae_lift_eq_of_ae L h₂] with x hx hy
  change L.lift g x = max m (L.lift g x) at hx
  change L.lift g x = min M (L.lift g x) at hy
  have hlo : m ≤ L.lift g x := (le_max_left _ _).trans_eq hx.symm
  have hhi : L.lift g x ≤ M := hy.trans_le (min_le_left _ _)
  exact ⟨pow_le_pow_left₀ hm hlo 2, pow_le_pow_left₀ (hm.trans hlo) hhi 2⟩

theorem grid_quotient_real_components {L : Lattice} {v ρ g : Cell → ℝ} {G : ℕ}
    {β μ M m ε₀ : ℝ} (R : GridFDRep L β μ v ρ G) (hG : 0 < G)
    (hρ : ∀ᵐ θ ∂μcell, ρ θ ≤ M) (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀)
    (hgB : MemLp (fun x => (g x : ℂ)) ∞ μcell) (hm : 0 < m)
    (hfloor : ∀ᵐ θ ∂μcell, m ≤ g θ) (j : Fin 3 → Fin G) (n : ℕ) (c : Phys) :
    let κ := gridPoint G j
    let k := L.momentum κ 0
    let d := (R.E κ).ε n - ε₀
    let B := Metric.ball c (2 * QuotientRegularity.energyRadius L d)
    let χ := fun θ => (R.E κ).φ n θ / (g θ : ℂ)
    let U := fun x => gaugePhase k x * L.lift χ x
    let a := L.lift (fun θ => (g θ)^2)
    ∃ hχ : MemH1 χ,
      let D := fun i x => gaugePhase k x * L.lift (covGrad L κ hχ i) x
      MemLp a ∞ (volume.restrict B) ∧ ∀ T : ℂ →L[ℝ] ℝ,
        (∀ i, HasWeakPartialOn (fun x => T (U x)) (fun x => T (D i x)) B i) ∧
        ∀ η : Phys → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ B →
          (∀ i, Integrable (fun x => a x * (T (D i x) * fderiv ℝ η x (EuclideanSpace.single i 1)))) ∧
          Integrable (fun x => a x * (T (U x) * η x)) ∧
          (∑ i, ∫ x, a x * (T (D i x) * fderiv ℝ η x (EuclideanSpace.single i 1))) =
            2*d*∫ x, a x * (T (U x) * η x) := by
  let κ := gridPoint G j
  let d := (R.E κ).ε n - ε₀
  let b := fun i => toCoord L c i - 1/2
  have hwin : Metric.ball c (2 * QuotientRegularity.energyRadius L d) ⊆ chartWindow L b := by
    intro x hx i
    exact Ioo_subset_Ioc_self (QuotientRegularity.double_ball_subset_chart L c
      (QuotientRegularity.energyRadius_bounds L d).2.1 hx i)
  have hz := (memLp_lift_window (hgB.fun_mul (r := ∞) hgB) L b).mono_measure
    (Measure.restrict_mono_set volume hwin)
  have ha : MemLp (L.lift (fun θ => (g θ)^2)) ∞
      (volume.restrict (Metric.ball c (2 * QuotientRegularity.energyRadius L d))) := by
    convert hz.continuousLinearMap_comp Complex.reCLM using 1
    ext x
    simp [Lattice.lift, pow_two, Complex.mul_re]
  obtain ⟨hχ,hU,hD,hweak⟩ := grid_quotient_local_solution R hG hρ hg hgB hm hfloor j n c
  refine ⟨hχ, ha, fun T => ?_⟩
  have h := real_component_weak_equation Metric.isOpen_ball ha hU hD
    (d := d) (fun φ hφ hc hs => by
      simpa only [Lattice.lift, Complex.ofReal_pow] using (hweak φ hφ hc hs)) T
  exact h

end ThermalCrystals.Quotient
