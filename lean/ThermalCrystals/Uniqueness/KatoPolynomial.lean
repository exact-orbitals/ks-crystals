import ThermalCrystals.Uniqueness.KatoPeriodicCore
import ThermalCrystals.Uniqueness.FourierPhysical
import ThermalCrystals.Uniqueness.FourierFinite
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness
open ThermalCrystals.Inputs

/-- The actual finite Fourier kinetic energy controls the Kato potential form,
with arbitrarily small relative bound. The constant is independent of the
finite frequency set and coefficients. -/
theorem kato_fourier_polynomial_bound_measurable (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) (hvm : Measurable v) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ),
      Integrable (fun θ => |v θ| * ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖ ^ 2) μcell ∧
        (∫ θ, |v θ| * ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖ ^ 2 ∂μcell) ≤
          ε * (∑ n ∈ s, L.kin 0 n * ‖a n‖ ^ 2) + C * (∑ n ∈ s, ‖a n‖ ^ 2) := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := kato_periodic_smooth_form_bound L hInput hv hvm ε hε
  refine ⟨C,hC,fun s a => ?_⟩
  let f : Cell → ℂ := fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ
  let g : Fin 3 → Cell → ℂ := fun j θ =>
    ∑ n ∈ s, (a n * (Complex.I * (L.momentum 0 n j : ℂ))) * UnitAddTorus.mFourier n θ
  have hfm : Measurable f := Finset.measurable_sum s fun n _ =>
    measurable_const.mul (UnitAddTorus.mFourier n).continuous.measurable
  have hgm (j : Fin 3) : Measurable (g j) := Finset.measurable_sum s fun n _ =>
    measurable_const.mul (UnitAddTorus.mFourier n).continuous.measurable
  have hd (x : Phys) (j : Fin 3) : fderiv ℝ (L.lift f) x (EuclideanSpace.single j 1) = L.lift (g j) x := by
    rw [show f = (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ) from rfl,
      fderiv_lift_fourier_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [Lattice.lift]
    ring
  have hh := hb f g hfm (memH1_fourier_sum s a).1 hgm
    (fun j => (memH1_fourier_sum s (fun n => a n * (Complex.I * (L.momentum 0 n j : ℂ)))).1)
    (contDiff_lift_fourier_sum L s a) hd
  dsimp [g] at hh
  rw [half_gradient_fourier_sum,integral_norm_fourier_sum] at hh
  exact hh

/-- The exact periodic Kato condition is invariant under a.e. replacement,
including its physical Newton integrals for every fixed centre. -/
theorem kato_ae_transfer (L : Lattice) {v w : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) (he : v =ᵐ[μcell] w) : ThermalCrystals.Kato L w := by
  refine ⟨hv.1.congr he, ?_⟩
  have hl := ae_lift_eq_of_ae L he
  intro ε hε
  obtain ⟨r,hr,hb⟩ := hv.2 ε hε
  refine ⟨r,hr,fun x => ?_⟩
  have hi : (∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift w y| / dist x y)) =
      ∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift v y| / dist x y) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hl] with y hy
    rw [hy]
  rw [hi]
  exact hb x

/-- Finite Fourier infinitesimal form boundedness for the exact canonical Kato
class; actual pointwise measurability is no extra premise. -/
theorem kato_fourier_polynomial_bound (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ),
      Integrable (fun θ => |v θ| * ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖ ^ 2) μcell ∧
        (∫ θ, |v θ| * ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖ ^ 2 ∂μcell) ≤
          ε * (∑ n ∈ s, L.kin 0 n * ‖a n‖ ^ 2) + C * (∑ n ∈ s, ‖a n‖ ^ 2) := by
  let v₀ := hv.1.mk v
  have hm : Measurable v₀ := hv.1.stronglyMeasurable_mk.measurable
  have he : v =ᵐ[μcell] v₀ := hv.1.ae_eq_mk
  have hk := kato_ae_transfer L hv he
  intro ε hε
  obtain ⟨C,hC,hb⟩ := kato_fourier_polynomial_bound_measurable L hInput hk hm ε hε
  refine ⟨C,hC,fun s a => ?_⟩
  obtain ⟨hi,hb⟩ := hb s a
  have ht : (fun θ => |v θ| * ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖ ^ 2) =ᵐ[μcell]
      (fun θ => |v₀ θ| * ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖ ^ 2) := by
    filter_upwards [he] with θ hθ
    rw [hθ]
  exact ⟨hi.congr ht.symm,(integral_congr_ae ht).trans_le hb⟩
end ThermalCrystals.Uniqueness
