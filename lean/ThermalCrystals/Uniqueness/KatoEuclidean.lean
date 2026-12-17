import ThermalCrystals.Inputs.KatoFormBound
import ThermalCrystals.Uniqueness.KatoLocal
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff
noncomputable section
namespace ThermalCrystals.Uniqueness
open ThermalCrystals.Inputs

/-- Absolute values preserve the original Euclidean Kato class in every
dimension, as follows directly from its absolute-value kernels. -/
theorem euclideanKato_abs {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : EuclideanKato n V) : EuclideanKato n (fun x => |V x|) := by
  refine ⟨hV.1.abs, ?_⟩
  simpa only [abs_abs] using hV.2

/-- An a.e. measurable canonical K3 potential has an actual measurable original
K3 representative. Weighted integrals are compared for each fixed centre. -/
theorem measurable_euclideanKato_model {V : Phys → ℝ} (hV : CoulombSystems.Kato V) :
    ∃ V₀ : Phys → ℝ, V =ᵐ[volume] V₀ ∧ EuclideanKato 3 V₀ := by
  let V₀ := hV.1.mk V
  have hm : Measurable V₀ := hV.1.stronglyMeasurable_mk.measurable
  have he : V =ᵐ[volume] V₀ := hV.1.ae_eq_mk
  refine ⟨V₀,he,euclideanKato_three_of_kato hm ⟨hm.aestronglyMeasurable,?_⟩⟩
  intro ε hε
  obtain ⟨r,hr,hb⟩ := hV.2 ε hε
  refine ⟨r,hr,fun x => ?_⟩
  have hi : (∫⁻ y in Metric.ball x r, ENNReal.ofReal (|V₀ y| / dist x y)) =
      ∫⁻ y in Metric.ball x r, ENNReal.ofReal (|V y| / dist x y) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with y hy
    rw [hy]
  rw [hi]
  exact hb x

/-- Transfer the original all-dimension cited input to the canonical Euclidean
K3 predicate, including a.e. representatives and the absolute potential. No
torus domain, Fourier expansion or form bound is an added hypothesis. -/
theorem euclidean_kato_form_bound
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {V : Phys → ℝ}
    (hV : CoulombSystems.Kato V) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ψ G, EuclideanFreeFormVector 3 ψ G →
      Integrable (fun x => |V x| * ‖ψ x‖ ^ 2) volume ∧
      (∫ x, |V x| * ‖ψ x‖ ^ 2) ≤
        ε * ((1/2 : ℝ) * ∑ j, ∫ x, ‖G j x‖ ^ 2) + C * (∫ x, ‖ψ x‖ ^ 2) := by
  obtain ⟨V₀,he,hk⟩ := measurable_euclideanKato_model hV
  intro ε hε
  obtain ⟨C,hC,hb⟩ := (hInput (fun x => |V₀ x|)).bound (by decide)
    (fun _ => abs_nonneg _) (euclideanKato_abs hk) ε hε
  refine ⟨C,hC,fun ψ G hψ => ?_⟩
  obtain ⟨hi,hb⟩ := hb ψ G hψ
  have hf : (fun x => |V x| * ‖ψ x‖ ^ 2) =ᵐ[volume] (fun x => |V₀ x| * ‖ψ x‖ ^ 2) := by
    filter_upwards [he] with x hx
    rw [hx]
  exact ⟨hi.congr hf.symm, (integral_congr_ae hf).trans_le hb⟩

/-- The actual physical periodic lift satisfies the original Euclidean form
estimate on smooth compact tests, with no periodic-domain hypothesis. -/
theorem kato_lift_core_form_bound (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ψ : Phys → ℂ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Integrable (fun x => |L.lift v x| * ‖ψ x‖ ^ 2) volume ∧
      (∫ x, |L.lift v x| * ‖ψ x‖ ^ 2) ≤
        ε * ((1/2 : ℝ) * ∑ j : Fin 3, ∫ x,
          ‖fderiv ℝ ψ x (EuclideanSpace.single j 1)‖ ^ 2) + C * (∫ x, ‖ψ x‖ ^ 2) := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := euclidean_kato_form_bound hInput (kato_physical_lift L hv) ε hε
  exact ⟨C,hC,fun ψ hψ hc => hb ψ _ (euclideanFreeFormVector_of_core hψ hc)⟩
end ThermalCrystals.Uniqueness
