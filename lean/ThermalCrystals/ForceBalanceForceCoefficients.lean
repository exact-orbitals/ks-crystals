module

public import ThermalCrystals.ForceBalanceFoldedForce
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # The Fourier coefficients of a force density -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
local notation "N" => M.q*l^3

/-- The Fourier coefficients of the density `F` of a force, given by its integrals over all
measurable sets, are the averages of the force times the character at the position of the
electron. -/
theorem StateMixture.canonical_marked_mode (B : StateMixture M β l hl) (mark : Fin N → SectorConfig N → Phys)
    (hm : ∀ i, Measurable (mark i)) (mi : ∀ i, Integrable (mark i) B.configurationLaw)
    (F : Cell → Phys) (hF : Integrable F (cellMeasure Λ))
    (windows : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂B.foldedForceLaw mark) (n : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (B.weight t •
      ∑ i : Fin N, ∫ q, ‖B.ψ t q‖^2 • (UnitAddTorus.mFourier (-n) (l • (q i).1) * (mark i q j:ℂ))
        ∂fermionConfigMeasure (Λ.supercell l hl) N))
      ((Λ.vol:ℂ)*coeff (fun y => (F y j:ℂ)) n) := by
  let χ := UnitAddTorus.mFourier (-n)
  let π : Phys →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  let η := B.foldedForceLaw mark
  let ρ (x : Cell) := (B.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := B.measurable_primitiveDensity.real_toNNReal
  have marg : η.fst = (cellMeasure Λ).withDensity fun x => (ρ x:ℝ≥0∞) :=
    (B.foldedForceLaw_fst hm).trans B.primitiveDensity_represents
  have im : Integrable (fun z : Cell × Phys => z.2) η :=
    (B.foldedForceLaw_observable hm measurable_snd.stronglyMeasurable mi).1
  let F₀ := longForceDensity η ρ id im
  have hi₀ : Integrable F₀ (cellMeasure Λ) := by
    have h := im.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have same : F =ᵐ[cellMeasure Λ] F₀ := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hF.integrableOn) (fun _ _ _ => hi₀.integrableOn)
    (fun U hU _ => (windows U hU).trans (longForceDensity_pairing (mark:=fun v : Phys => v) mρ marg im hU).symm)
  let f (z : Cell × Phys) := χ z.1 * π z.2
  let g (i : Fin N) (q : SectorConfig N) := f (l • (q i).1,mark i q)
  have gi i : Integrable (g i) B.configurationLaw := (π.integrable_comp (mi i)).bdd_mul
    (χ.continuous.comp (by fun_prop : Continuous (fun q : SectorConfig N => l • (q i).1))).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_mFourier_apply _ _).le)
  have obs := B.foldedForceLaw_observable hm (f:=f)
    ((χ.continuous.comp continuous_fst).mul (π.continuous.comp continuous_snd)).stronglyMeasurable gi
  have readout : (∫ z, f z ∂η) = ∫ x, χ x*π (F x) ∂cellMeasure Λ := by
    rw [← η.integral_condKernel obs.1]
    calc
      _ = ∫ x, χ x*π (∫ y, y ∂η.condKernel x) ∂η.fst := by
        apply integral_congr_ae
        filter_upwards [im.condKernel_ae] with x hx
        change (∫ y, χ x*π y ∂η.condKernel x) = _
        rw [integral_const_mul,π.integral_comp_comm hx]
      _ = _ := by
        rw [marg,integral_withDensity_eq_integral_smul mρ]
        apply integral_congr_ae
        filter_upwards [same] with x hx
        rw [hx]
        change _ = χ x*π ((ρ x:ℝ) • _)
        rw [map_smul]
        change ((ρ x:ℝ) • (χ x*π (∫ y, y ∂η.condKernel x))) = χ x*((ρ x:ℝ) • π (∫ y, y ∂η.condKernel x))
        simp only [Complex.real_smul]
        ring
  let μ := fermionConfigMeasure (Λ.supercell l hl) N
  let law t := ENNReal.ofReal (B.weight t) •
    μ.withDensity (fun q => ENNReal.ofReal (‖B.ψ t q‖^2))
  have occ i : HasSum (fun t => B.weight t • ∫ q, ‖B.ψ t q‖^2 • g i q ∂μ)
      (∫ q, g i q ∂B.configurationLaw) := by
    apply (hasSum_integral_measure (μ:=law) (gi i)).congr_fun
    intro t
    have m : AEMeasurable (fun q => ENNReal.ofReal (‖B.ψ t q‖^2)) μ :=
      ((Lp.aestronglyMeasurable (B.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [show law t = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (B.weight_nonneg _),
      integral_withDensity_eq_integral_toReal_smul₀ m
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  have all := (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => occ i).const_smul ((l:ℝ)^3)⁻¹
  have eqn : ((l:ℝ)^3)⁻¹ • (∑ i, ∫ q, g i q ∂B.configurationLaw) = (Λ.vol:ℂ)*coeff (fun y => (F y j:ℂ)) n := by
    rw [←obs.2,readout,cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos Λ).le,Complex.real_smul]
    rfl
  rw [← eqn]
  change HasSum (fun t => ((l:ℝ)^3)⁻¹ • (B.weight t • ∑ i, ∫ q, ‖B.ψ t q‖^2 • g i q ∂μ)) _
  simpa only [Finset.smul_sum] using all

end ThermalCrystals.Interacting
