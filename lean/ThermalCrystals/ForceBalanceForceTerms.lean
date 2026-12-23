module

public import ThermalCrystals.ForceBalanceForceCoefficients
public import ThermalCrystals.ForceBalanceEigenstateTerm

/-! # The force density in the force balance -/

@[expose] public noncomputable section
open MeasureTheory Set Complex
open scoped ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {L : Lattice} {M : NeutralMotif L} {l : ℕ} {hl : 1≤l} {β : ℝ}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl

/-- If integration by parts turns the function `W i` into the force `G i` on electron `i`, then
the sum over the eigenstates of the terms of `W` in the force balance is minus the Fourier
coefficient of the force density. -/
theorem StateMixture.forceTerm_of_nonneg (B : StateMixture M β l hl)
    (W : Fin N → SectorConfig N → ℝ) (G : Fin N → SectorConfig N → Phys)
    (hg : ∀ i, Measurable (G i)) (gi : ∀ i, Integrable (G i) B.configurationLaw)
    (F : Cell → Phys) (fi : Integrable F (cellMeasure L))
    (windows : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure L) =
      ∫ z in U ×ˢ univ, z.2 ∂B.foldedForceLaw G)
    (m : Fin 3 → ℤ) (j : Fin 3)
    (ibp : ∀ i t, let k := l • (-m)
      let u := B.ψ t
      let D := WeightedDerivatives.first S u i j
      (∫ q, (W i q:ℂ)*tagMode i k q*(I*((L.supercell l hl).momentum 0 k j:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q)
        ∂fermionConfigMeasure S N) = -(∫ q, (G i q j:ℂ)*tagMode i k q*(conj (u q)*u q) ∂fermionConfigMeasure S N)) :
    HasSum (fun t => B.forceTerm m j t W) (-((L.vol:ℂ)*coeff (fun y => (F y j:ℂ)) m)) := by
  have raw := B.canonical_marked_mode G hg gi F fi windows m j
  apply raw.neg.congr_fun
  intro t
  let μ := fermionConfigMeasure S N
  let u := B.ψ t
  let X (i : Fin N) : ℂ := ∫ q, ‖u q‖^2 • (UnitAddTorus.mFourier (-m) (l • (q i).1) * (G i q j:ℂ)) ∂μ
  have each (i : Fin N) : (∫ q, (W i q:ℂ)*tagMode i (l • (-m)) q*
      (I*(L.momentum 0 (-m) j:ℂ)*(conj (u q)*u q) + conj (WeightedDerivatives.first S u i j q)*u q +
        conj (u q)*WeightedDerivatives.first S u i j q) ∂μ) = -X i := by
    have h := ibp i t
    simp only [folded_tag_momentum L l hl (-m)] at h
    refine h.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun q => ?_)))
    change (G i q j:ℂ)*tagMode i (l • (-m)) q*(conj (u q)*u q) =
      ‖u q‖^2 • (UnitAddTorus.mFourier (-m) (l • (q i).1) * (G i q j:ℂ))
    rw [folded_tag_mode, Complex.real_smul, Complex.conj_mul', Complex.ofReal_pow]
    ring
  change (((l:ℝ)^3)⁻¹ * B.weight t:ℝ) * ∑ i : Fin N, (∫ q, (W i q:ℂ)*tagMode i (l • (-m)) q*
      (I*(L.momentum 0 (-m) j:ℂ)*(conj (u q)*u q) + conj (WeightedDerivatives.first S u i j q)*u q +
        conj (u q)*WeightedDerivatives.first S u i j q) ∂μ) = -(((l:ℝ)^3)⁻¹ • (B.weight t • ∑ i, X i))
  simp only [each, Finset.sum_neg_distrib, Complex.real_smul, Complex.ofReal_mul]
  ring

end ThermalCrystals.Interacting
