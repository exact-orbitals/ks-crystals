module

public import ThermalCrystals.ForceBalanceFourierTest
public import ThermalCrystals.ForceBalanceGradientPair

/-! # Functions of the other electrons in the force balance -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate Topology
namespace ThermalCrystals.ForceBalance

/-- The derivative of the matrix elements with `W u`, for a real function `W`, is minus the
integral of its term in the force balance. -/
theorem scalar_forceTerm {N : ℕ} (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (u Q : SpaceSpinL2 S N) (hu : sectorMemH1 S u) (W : SectorConfig N → ℝ)
    (rep : ∀ᵐ x ∂fermionConfigMeasure S N, Q x = (W x : ℂ)*u x) :
    let D := WeightedDerivatives.first S u i j
    let V := fun x => (W x : ℂ)
    let f := fun x => V x * tagMode i k x *
      (I * (S.momentum 0 k j : ℂ) * (conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x)
    Integrable f (fermionConfigMeasure S _) ∧
      testedCommutatorSlope S i j k u Q = -(∫ x, f x ∂fermionConfigMeasure S _) := by
  intro D V f
  let v := tagModeKet S i k Q
  let w := tagModeKet S i (-k) Q
  let μ := fermionConfigMeasure S N
  let z := I * (S.momentum 0 k j : ℂ)
  let h₀ x := inner ℂ (u x) (v x)
  let h₁ x := inner ℂ (D x) (v x)
  let h₂ x := inner ℂ (w x) (D x)
  have i₀ : Integrable h₀ μ := L2.integrable_inner (𝕜:=ℂ) u v
  have i₁ : Integrable h₁ μ := L2.integrable_inner (𝕜:=ℂ) D v
  have i₂ : Integrable h₂ μ := L2.integrable_inner (𝕜:=ℂ) w D
  have repr : (fun x => z * h₀ x + h₁ x + h₂ x) =ᵐ[μ] f := by
    filter_upwards [tagModeKet_ae S i k Q,tagModeKet_ae S i (-k) Q,rep] with x hv hw hQ
    change z * inner ℂ (u x) (tagModeKet S i k Q x) + inner ℂ (D x) (tagModeKet S i k Q x) +
      inner ℂ (tagModeKet S i (-k) Q x) (D x) = _
    rw [hv,hw,show Q x = V x*u x from hQ]
    simp [RCLike.inner_apply,f,tagMode,UnitAddTorus.mFourier_neg,V,z]
    ring
  refine ⟨(((i₀.const_mul z).add i₁).add i₂).congr repr, ?_⟩
  have i₀₁ : Integrable (fun x => z * h₀ x + h₁ x) μ := (i₀.const_mul z).add i₁
  rw [← integral_congr_ae repr,integral_add i₀₁ i₂,
    integral_add (i₀.const_mul z) i₁,integral_const_mul]
  rw [testedCommutatorSlope, axisPairDerivative_eq_inner_first S _ u hu,
    axisPairDerivative_eq_inner_first S _ u hu, inner_conj_symm, inner_conj_symm]
  change -z * inner ℂ u v - inner ℂ D v - inner ℂ w D =
    -(z*(∫ x, h₀ x ∂μ) + (∫ x, h₁ x ∂μ) + ∫ x, h₂ x ∂μ)
  rw [L2.inner_def,L2.inner_def,L2.inner_def]
  dsimp only [h₀,h₁,h₂]
  ring

/-- A function that does not depend on the position of electron `i` gives zero in the force
balance of this electron. The function may be unbounded as long as `W u` is square integrable. -/
theorem spectator_force_zero {N : ℕ} (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (u Q : SpaceSpinL2 S N) (hu : sectorMemH1 S u) (W : SectorConfig N → ℝ)
    (rep : ∀ᵐ x ∂fermionConfigMeasure S N, Q x = (W x : ℂ)*u x)
    (invariant : ∀ t : ℝ, ∀ᵐ x ∂fermionConfigMeasure S N, W (sectorDisplace S (sectorAxis i j t) x) = W x) :
    let D := WeightedDerivatives.first S u i j
    (∫ x, (W x : ℂ) * tagMode i k x *
      (I * (S.momentum 0 k j : ℂ) * (conj (u x)*u x) + conj (D x)*u x + conj (u x)*D x)
      ∂fermionConfigMeasure S N) = 0 := by
  intro D
  let T t := sectorTranslate S (sectorAxis i j t)
  let f t := inner ℂ (tagModeKet S i (-k) u) (T t Q) -
    inner ℂ (tagModeKet S i (-k) Q) (T t u)
  have zero (t : ℝ) : f t = 0 := by
    unfold f
    apply sub_eq_zero.mpr
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    let mp := sectorDisplace_preserving S (sectorAxis i j t)
    filter_upwards [tagModeKet_ae S i (-k) u,tagModeKet_ae S i (-k) Q,
      Lp.coeFn_compMeasurePreserving Q mp,Lp.coeFn_compMeasurePreserving u mp,
      mp.quasiMeasurePreserving.ae rep,rep,invariant t] with x hv hw hQ hu' h1 h2 h3
    change _ = _ at hQ hu'
    change (T t Q) x = _ at hQ
    change (T t u) x = _ at hu'
    simp only [Function.comp_apply] at hQ hu'
    rw [hQ,hu',hv,hw,h1,h2,h3]
    simp [RCLike.inner_apply]
    ring
  have hder : HasDerivAt f (testedCommutatorSlope S i j k u Q) 0 := tested_kinetic_deriv S i j k u Q hu
  have z : HasDerivAt f 0 0 := (funext zero) ▸ hasDerivAt_const 0 (0:ℂ)
  have eqn := (scalar_forceTerm S i j k u Q hu W rep).2
  exact neg_eq_zero.mp (eqn.symm.trans (hder.unique z))

end ThermalCrystals.ForceBalance
