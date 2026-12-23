module

public import ThermalCrystals.ForceBalancePeriodicProfile
public import ThermalCrystals.ForceBalanceRegularPairSum
public import ThermalCrystals.ForceBalanceRegularPairDirection
public import ThermalCrystals.ForceBalanceLongElectronForce

/-! # The long-range pair energy in the force balance -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance

/-- The term of the smeared pair energy in the force balance of electron `i` is minus the integral
of the long-range force plus the gradient of the smooth nuclear potential. -/
theorem GibbsCell.long_electronic_current {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ}
    {hl : 1≤l} (B : GibbsCell M β l hl) (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile)
    {H : Cell → ℝ} (hH : IsPeriodicGreen L H) (i : Fin (M.q*l^3)) (j : Fin 3) (k : Fin 3 → ℤ)
    {u : SpaceSpinL2 (L.supercell l hl) (M.q*l^3)} (hu : sectorMemH2 _ u) :
    let S := L.supercell l hl
    let K := symmetricSmearPair S B.green η
    let D := WeightedDerivatives.first S u i j
    (∫ q, ((∑ p : Fin (M.q*l^3), ∑ b ∈ Finset.Iio p, K ((q p).1-(q b).1):ℝ):ℂ)*tagMode i k q*
      (I*(S.momentum 0 k j:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q) ∂fermionConfigMeasure S (M.q*l^3)) =
      -(∫ q, ((B.restoredForce η i q j + smoothNuclearGradient M H η hr (l • (q i).1) j:ℝ):ℂ)*
        tagMode i k q*(conj (u q)*u q) ∂fermionConfigMeasure S (M.q*l^3)) := by
  intro S K D
  let P := periodicProfile S (smooth_double_pair S B.green_eq η hr)
  have e (q : SectorConfig (M.q*l^3)) : (∑ p, ∑ b ∈ Finset.Iio p, pairSign p b i * P.d j ((q p).1-(q b).1)) =
      B.restoredForce η i q j + smoothNuclearGradient M H η hr (l • (q i).1) j := by
    have onto : Function.Surjective toCell :=
      (IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
        (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle))))).surjective
    obtain ⟨a,ha⟩ := onto (q i).1
    obtain ⟨df,g⟩ := B.long_electronic_differentiable_gradient η hr hH q i a ha.symm
    exact (pair_jet_eq_gradient S P q i j a ha.symm df).trans (congrArg (fun v : Phys => v j) g)
  have ref := electronic_pair_force S P i j k u hu
  simp_rw [e] at ref
  simpa only [electronicPairSum,ContinuousMap.sum_apply,pairProfile,ContinuousMap.coe_mk,P,periodicProfile] using ref

end ThermalCrystals.Interacting
