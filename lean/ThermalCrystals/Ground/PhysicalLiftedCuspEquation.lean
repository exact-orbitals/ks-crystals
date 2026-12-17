import ThermalCrystals.Ground.PhysicalLiftedCuspSourceTest
import ThermalCrystals.Ground.PhysicalLiftedCuspCancellation

/-! # The gauged mixed-energy equation for a physical lifted Coulomb mode -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private test_agree twist_test from ThermalCrystals.Ground.PhysicalLiftedCuspSourceTest
open private axis part from ThermalCrystals.Ground.PhysicalLiftedCuspKinetic
open private coordinateDer from ThermalCrystals.Ground.PhysicalLiftedCuspEnergyTests

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem pole_twist {n : ℕ} (φ s : Space n → ℝ) (κ Z : ℝ) (u : Column n H)
    (agree : ∀ x∈tsupport φ, s x=cuspGauge κ x) :
    (∫ x, φ x • ((Z/‖x‖) • (cuspGauge κ x • u x)))=∫ x, (s*φ) x • ((Z/‖x‖) • u x) := by
  rw [←twist_test agree (fun x => (Z/‖x‖) • u x)]
  exact integral_congr_ae (ae_of_all _ fun x => congrArg (φ x • ·) (smul_comm _ _ _))

set_option maxHeartbeats 700000 in
/-- At degree d the localized exponential of rate Z/(d+1) turns the original
bare Coulomb equation into the signed drift and shift. This energy identity
holds on the entire chart against all interior graph tests with admissible
spectator values, even if a test crosses the nucleus. -/
theorem lifted_cusp_energy_equation (d : ℕ) (Z : ℝ) (I : F →L[ℝ] H) (inj : Function.Injective I)
    (D : F → Prop) (w : energyGraph (2*d+3) I) (G : Column (2*d+3) H) (S : Column (2*d+3) F)
    (U : Set (Space (2*d+3))) (hU : IsOpen U) (χ : Cutoff (2*d+3))
    (plateau : ∀ x∈U, ⇑χ=ᶠ[𝓝 x] fun _ => 1)
    (base : ∀ (φ : Space (2*d+3) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ z, D z →
      inner ℝ (∫ x, φ x • energyTransverse I w x) z +
        (1/2:ℝ)*inner ℝ (∑ i, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • energyGradient I i w x) (I z) =
        inner ℝ (∫ x, φ x • G x) (I z)+inner ℝ (∫ x, φ x • S x) z +
          inner ℝ (∫ x, φ x • ((Z/‖x‖) • energyValue I w x)) (I z)) :
    let κ := Z/((d:ℝ)+1)
    ∃ v : energyGraph (2*d+3) I, (∀ᵐ x ∂volume, x∈U → energyTransverse I v x=cuspGauge κ x • energyTransverse I w x) ∧
      (∀ᵐ x ∂volume, x∈U → energyValue I v x=cuspGauge κ x • energyValue I w x) ∧
      (∀ i, ∀ᵐ x ∂volume, x∈U → energyGradient I i v x =
        (κ*cuspDirection i x) • (cuspGauge κ x • energyValue I w x)+cuspGauge κ x • energyGradient I i w x) ∧
      ∀ θ : energyGraph (2*d+3) I, InteriorEnergyTest I U θ → (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
        EnergyEquationAt I v θ (originalDriftForcing I κ (⇑(cuspSourceColumn κ χ G)) v) (cuspSourceColumn κ χ S) := by
  intro κ
  let t := energyTransverse I w
  let u := energyValue I w
  let g := fun i => energyGradient I i w
  let h := cuspGauge (n:=2*d+3) κ
  let b := fun (i : Fin (2*d+3)) x => (κ*cuspDirection i x) • (h x • u x)+h x • g i x
  obtain ⟨v,tr,va,grad⟩ := exists_cusp_on_plateau (by omega) I κ χ w U plateau
  refine ⟨v,tr,va,grad,energy_equation_of_punctured_tests (by omega) I inj D v _ _ U hU ?_⟩
  intro φ smooth compact inside away z hz
  obtain ⟨s,ss,agree,cancel⟩ := lifted_coulomb_weak_cancellation d Z u g (energyValue_gradient I w) φ smooth compact away
  let ψ := s*φ
  have ep := base ψ (ss.mul smooth) compact.mul_left (tsupport_mul_subset_right.trans inside) z hz
  have t0 : (∫ x, φ x • energyTransverse I v x)=∫ x, ψ x • t x :=
    (test_agree inside tr).trans (twist_test agree (⇑t))
  have s0 : (∫ x, φ x • cuspSourceColumn κ χ S x)=∫ x, ψ x • S x :=
    (test_agree inside (cuspSourceColumn_plateau κ χ S U plateau)).trans (twist_test agree (⇑S))
  have rows (i : Fin (2*d+3)) :
      (∫ x, coordinateDer φ i x • energyGradient I i v x)=∫ x, part i φ x • b i x :=
    test_agree ((tsupport_fderiv_apply_subset (f:=φ) ℝ (axis i)).trans inside) (grad i)
  have gv : (∫ x, φ x • energyValue I v x)=∫ x, φ x • (h x • u x) := test_agree inside va
  have da : (∫ x, φ x • ∑ i, (κ*cuspDirection i x) • energyGradient I i v x)=
      ∫ x, φ x • ∑ i, (κ*cuspDirection i x) • b i x := by
    apply test_agree inside
    filter_upwards [ae_all_iff.mpr grad] with x eq
    intro hx
    exact Finset.sum_congr rfl (fun i _ => congrArg ((κ*cuspDirection i x) • ·) (eq i hx))
  have force := tested_originalDriftForcing I κ χ v G plateau smooth.continuous compact inside
  dsimp only at force
  rw [twist_test agree (⇑G),da,gv] at force
  change (1/2:ℝ) • (∑ i, ∫ x, part i φ x • b i x) + (∫ x, φ x • ∑ i, (κ*cuspDirection i x) • b i x) -
    (κ^2/2) • (∫ x, φ x • (h x • u x)) = (1/2:ℝ) • (∑ i, ∫ x, part i ψ x • g i x) -
      (∫ x, φ x • ((Z/‖x‖) • (cuspGauge κ x • u x))) at cancel
  rw [pole_twist φ s κ Z u agree] at cancel
  have tested := congrArg (fun r => inner ℝ r (I z)) cancel
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left] at tested
  rw [t0,s0,force,←sum_inner]
  simp only [rows,inner_add_left,inner_sub_left,real_inner_smul_left]
  change inner ℝ (∫ x, ψ x • t x) z+(1/2:ℝ)*inner ℝ (∑ i, ∫ x, part i φ x • b i x) (I z) =
    (inner ℝ (∫ x, ψ x • G x) (I z)-inner ℝ (∫ x, φ x • ∑ i, (κ*cuspDirection i x) • b i x) (I z) +
    (κ^2/2)*inner ℝ (∫ x, φ x • (h x • u x)) (I z)) + inner ℝ (∫ x, ψ x • S x) z
  change inner ℝ (∫ x, ψ x • t x) z+(1/2:ℝ)*inner ℝ (∑ i, ∫ x, part i ψ x • g i x) (I z)=
    inner ℝ (∫ x, ψ x • G x) (I z)+inner ℝ (∫ x, ψ x • S x) z+
      inner ℝ (∫ x, ψ x • ((Z/‖x‖) • u x)) (I z) at ep
  linarith only [ep,tested]

end ThermalCrystals.Ground.LiftRegularity
