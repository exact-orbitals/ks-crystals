import ThermalCrystals.Ground.OneHoleP4CanonicalSignedIMS

/-! # Read the sum over both receiver signs on the occupied level -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic OneHoleOccupiedField SpectatorSymbol
open private integrable_norm_sq from ThermalCrystals.Ground.SpectatorForm
open private quotient from ThermalCrystals.Ground.GenericMultiplierPeriodicSymbol

/-- The two signed receiver expectations, summed over all selected
particles, are exactly the occupation-weighted fourth moment of the
component. This includes the physical integration and works for a
single occupied level, before averaging levels or summing components. -/
theorem evenMoment_occupied_signed_sum (pwr : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ}
    {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y)) (ψ : SpaceSpinL2 S N) :
    let μ := fermionConfigMeasure S N;
    let f := fun q : SectorConfig N => Y (fun j => (q j).1);
    let A := fun q : SectorConfig N => ∑ j, χ (q j).1 ^ 2;
    let w := fun i σ => mult S (evenMomentGate pwr hχ hY i σ) ψ;
    (∑ i, ((∫ q, f q * ‖w i 1 q‖ ^ 2 ∂μ) +
      (∫ q, (-f q) * ‖w i (-1) q‖ ^ 2 ∂μ))) =
      ∫ q, A q * (1 + A q) * f q ^ (2*pwr+4) * ‖ψ q‖ ^ 2 ∂μ := by
  intro μ f A w
  have hYc : Continuous Y := (quotient S N).isQuotientMap.continuous_iff.mpr hY.continuous
  have hfc : Continuous f := hYc.comp (continuous_pi fun j => continuous_fst.comp (continuous_apply j))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hfc.continuousOn
  have hread (i : Fin N) (s : ℝ) : (fun q => ‖w i s q‖ ^ 2) =ᵐ[μ]
      fun q => (evenMomentSymbol pwr χ Y i s (fun j => (q j).1))^2 * ‖ψ q‖ ^ 2 := by
    filter_upwards [mult_ae S (evenMomentGate pwr hχ hY i s) ψ] with q hq
    change ‖mult S (evenMomentGate pwr hχ hY i s) ψ q‖ ^ 2 = _
    rw [hq, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    rfl
  have hplus (i : Fin N) : Integrable (fun q => f q * ‖w i 1 q‖ ^ 2) μ :=
    (integrable_norm_sq (w i 1)).bdd_mul hfc.aestronglyMeasurable
      (ae_of_all _ fun q => hB q (mem_univ q))
  have hminus (i : Fin N) : Integrable (fun q => (-f q) * ‖w i (-1) q‖ ^ 2) μ :=
    (integrable_norm_sq (w i (-1))).bdd_mul hfc.neg.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [norm_neg]; exact hB q (mem_univ q))
  let L (i : Fin N) (q : SectorConfig N) := f q * ‖w i 1 q‖ ^ 2 + (-f q) * ‖w i (-1) q‖ ^ 2
  have hL (i : Fin N) : Integrable (L i) μ := (hplus i).add (hminus i)
  calc
    _ = ∑ i, ∫ q, L i q ∂μ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_add (hplus i) (hminus i)).symm
    _ = ∫ q, ∑ i, L i q ∂μ := (integral_finsetSum _ (fun i _ => hL i)).symm
    _ = _ := by
      apply integral_congr_ae
      have hPlusAll : ∀ᵐ q ∂μ, ∀ i : Fin N,
          ‖w i 1 q‖ ^ 2 = (evenMomentSymbol pwr χ Y i 1 (fun j => (q j).1))^2 * ‖ψ q‖ ^ 2 :=
        ae_all_iff.mpr fun i => hread i 1
      have hMinusAll : ∀ᵐ q ∂μ, ∀ i : Fin N,
          ‖w i (-1) q‖ ^ 2 = (evenMomentSymbol pwr χ Y i (-1) (fun j => (q j).1))^2 * ‖ψ q‖ ^ 2 :=
        ae_all_iff.mpr fun i => hread i (-1)
      filter_upwards [hPlusAll, hMinusAll] with q hp hm
      have hpay (i : Fin N) : L i q =
          (Y (fun j => (q j).1) * (evenMomentSymbol pwr χ Y i 1 (fun j => (q j).1)) ^ 2 +
            (-Y (fun j => (q j).1)) * (evenMomentSymbol pwr χ Y i (-1) (fun j => (q j).1)) ^ 2) * ‖ψ q‖ ^ 2 := by
        dsimp [L]
        rw [hp i, hm i]
        dsimp [f]
        ring
      simp_rw [hpay, ← Finset.sum_mul, evenMomentSymbol_signed pwr χ Y]
      rfl

end ThermalCrystals.Ground
