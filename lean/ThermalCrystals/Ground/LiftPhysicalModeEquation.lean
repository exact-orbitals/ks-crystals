import ThermalCrystals.Ground.LiftPhysicalModeEnergy
import ThermalCrystals.Ground.LiftPhysicalModeTests

/-! # Project the original form equation onto one lifted mode -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The kinetic row tested against a scalar function, before the factor 1/2. -/
def modeKinetic {n : ℕ} (φ : Space n → ℝ) (g : Fin n → Space n → H) : H :=
  ∫ x, ∑ i, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • g i x

/-- Project one physical mode for an arbitrary admissible family of fixed fibre tests. -/
theorem physical_mode_equation_on (D : F → Prop) (I : F →L[ℝ] H) (d : ℕ) (Y : Fin (2*d+1))
    (u S : Column 3 F) (g : Fin 3 → Column 3 H) (G : Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun j => g j)) (R : ℝ) :
    let P := fun η => radTest η (sphHarmPoly d Y)
    let mode := fun (c : Column 3 F) (x : PartialWaveSpace d) => ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ c ‖x‖
    let src := fun x : PartialWaveSpace d => ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ G ‖x‖
    (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η⊆Ioo 0 R → ∀ v : F, D v →
      inner ℝ (∫ x, P η x • u x) v + (1/2:ℝ)*inner ℝ (modeKinetic (P η) (fun i => g i)) (I v) =
        inner ℝ (∫ x, P η x • G x) (I v) + inner ℝ (∫ x, P η x • S x) v) →
    ∃ w : energyGraph (2*d+3) I, (⇑(energyTransverse I w)=ᵐ[volume] mode u) ∧
      (⇑(energyValue I w)=ᵐ[volume] fun x => ‖x‖⁻¹^d • angCoeff ⟨d,Y⟩ (I.compLpL 2 volume u) ‖x‖) ∧
      ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η⊆Ioo 0 R → ∀ v : F, D v →
        inner ℝ (∫ x, η ‖x‖ • energyTransverse I w x) v +
          (1/2:ℝ)*inner ℝ (modeKinetic (fun x => η ‖x‖) (fun i => energyGradient I i w)) (I v) =
            inner ℝ (∫ x, η ‖x‖ • src x) (I v) + inner ℝ (∫ x, η ‖x‖ • mode S x) v := by
  intro P mode src original
  obtain ⟨w,t,value,grad⟩ := exists_physical_mode_energy I d Y u g weak
  refine ⟨w,t,value,?_⟩
  intro η hs hc inside v hv
  have pos : tsupport η ⊆ Ioi 0 := fun r hr => (inside hr).1
  have mass (c : Column 3 F) : (∫ x, η ‖x‖ • mode c x)=(partialWaveArea d).toReal • ∫ x, P η x • c x :=
    (physical_mode_test_integrals d Y c η hs.continuous hc).2.2
  have force : (∫ x, η ‖x‖ • src x)=(partialWaveArea d).toReal • ∫ x, P η x • G x :=
    (physical_mode_test_integrals d Y G η hs.continuous hc).2.2
  have tr := (integral_congr_ae (t.mono (fun x hx => congrArg (η ‖x‖ • ·) hx))).trans (mass u)
  have kin : modeKinetic (fun x => η ‖x‖) (fun i => ⇑(energyGradient I i w)) =
      (partialWaveArea d).toReal • modeKinetic (P η) (fun i => ⇑(g i)) := by
    refine Eq.trans (integral_congr_ae ((ae_all_iff.mpr grad).mono (fun x hx =>
      Finset.sum_congr rfl (fun i _ => congrArg (fderiv ℝ (fun z : PartialWaveSpace d => η ‖z‖) x
        (EuclideanSpace.single i (1:ℝ)) • ·) (hx i))))) ?_
    exact partialWave_dirichlet_test d Y (Lp.memLp (I.compLpL 2 volume u)) (fun i => Lp.memLp (g i))
      (hasHilbertWeakGradientN_three_iff.mp weak) hs hc pos
  rw [tr,kin,force,mass,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  linear_combination (partialWaveArea d).toReal * (original η hs hc inside v hv)

end ThermalCrystals.Ground.LiftRegularity
