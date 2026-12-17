import ThermalCrystals.Ground.LiftPhysicalModeCartesian

/-! # Original physical form equation on every smooth Cartesian tensor test -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local instance cartesianModeRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

private theorem integral_toLp_test {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    {f : PartialWaveSpace d → K} (m : MemLp f 2 volume) (φ : PartialWaveSpace d → ℝ) :
    (∫ x, φ x • (m.toLp f) x) = ∫ x, φ x • f x :=
  integral_congr_ae (m.coeFn_toLp.mono (fun x hx => congrArg (φ x • ·) hx))

/-- Project the original restricted physical law without extending its spectator test family. -/
theorem physical_mode_cartesian_equation_on (D : F → Prop) (I : F →L[ℝ] H) (d : ℕ) (Y : Fin (2*d+1))
    (u S : Column 3 F) (g : Fin 3 → Column 3 H) (G : Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun j => g j)) {R : ℝ} (hR : 0<R) :
    let P := fun η => radTest η (sphHarmPoly d Y)
    let mode := fun (c : Column 3 F) (x : PartialWaveSpace d) => ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ c ‖x‖
    let src := fun x : PartialWaveSpace d => ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ G ‖x‖
    (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η⊆Ioo 0 R → ∀ v : F, D v →
      inner ℝ (∫ x, P η x • u x) v + (1/2:ℝ)*inner ℝ (modeKinetic (P η) (fun i => g i)) (I v) =
        inner ℝ (∫ x, P η x • G x) (I v) + inner ℝ (∫ x, P η x • S x) v) →
    ∃ w : energyGraph (2*d+3) I, (⇑(energyTransverse I w)=ᵐ[volume] mode u) ∧
      (⇑(energyValue I w)=ᵐ[volume] fun x => ‖x‖⁻¹^d • angCoeff ⟨d,Y⟩ (I.compLpL 2 volume u) ‖x‖) ∧
      ∀ (φ : PartialWaveSpace d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 R → ∀ v : F, D v →
        inner ℝ (∫ x, φ x • energyTransverse I w x) v +
          (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => energyGradient I i w)) (I v) =
            inner ℝ (∫ x, φ x • src x) (I v) + inner ℝ (∫ x, φ x • mode S x) v := by
  intro P mode src orig
  obtain ⟨w,t,a,e⟩ := physical_mode_equation_on D I d Y u S g G weak R orig
  have mg : MemLp src 2 volume := (realMode_form_mass d Y G).1
  have ms : MemLp (mode S) 2 volume := (realMode_form_mass d Y S).1
  have cart := mode_cartesian_tests_on D I w (mg.toLp src) (ms.toLp (mode S)) (by omega) hR
    (fun r => r⁻¹^d • realModeCoefficient ⟨d,Y⟩ u r)
    (fun r => r⁻¹^d • realModeCoefficient ⟨d,Y⟩ S r)
    (fun r => r⁻¹^d • angCoeff ⟨d,Y⟩ (I.compLpL 2 volume u) r)
    (fun r => r⁻¹^d • realModeCoefficient ⟨d,Y⟩ G r) t a mg.coeFn_toLp ms.coeFn_toLp
    (fun η hs hc inside v hv => (e η hs hc inside v hv).trans (congrArg₂
      (fun z q => inner ℝ z (I v) + inner ℝ q v)
      (integral_toLp_test mg (fun x => η ‖x‖)).symm (integral_toLp_test ms (fun x => η ‖x‖)).symm))
  refine ⟨w,t,a,fun φ hs hc inside v hv => ?_⟩
  have law := cart φ hs hc inside v hv
  exact law.trans (congrArg₂ (fun z q => inner ℝ z (I v) + inner ℝ q v)
    (integral_toLp_test mg φ) (integral_toLp_test ms φ))

/-- A single mixed-energy vector solves the projected physical form equation on the
whole ball against any smooth compact scalar test and any fixed form-domain vector. -/
theorem physical_mode_cartesian_equation (I : F →L[ℝ] H) (d : ℕ) (Y : Fin (2*d+1))
    (u S : Column 3 F) (g : Fin 3 → Column 3 H) (G : Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun j => g j)) {R : ℝ} (hR : 0<R) :
    let P := fun η => radTest η (sphHarmPoly d Y)
    let mode := fun (c : Column 3 F) (x : PartialWaveSpace d) => ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ c ‖x‖
    let src := fun x : PartialWaveSpace d => ‖x‖⁻¹^d • realModeCoefficient ⟨d,Y⟩ G ‖x‖
    (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η⊆Ioo 0 R → ∀ v : F,
      inner ℝ (∫ x, P η x • u x) v + (1/2:ℝ)*inner ℝ (modeKinetic (P η) (fun i => g i)) (I v) =
        inner ℝ (∫ x, P η x • G x) (I v) + inner ℝ (∫ x, P η x • S x) v) →
    ∃ w : energyGraph (2*d+3) I, (⇑(energyTransverse I w)=ᵐ[volume] mode u) ∧
      (⇑(energyValue I w)=ᵐ[volume] fun x => ‖x‖⁻¹^d • angCoeff ⟨d,Y⟩ (I.compLpL 2 volume u) ‖x‖) ∧
      ∀ (φ : PartialWaveSpace d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 R → ∀ v : F,
        inner ℝ (∫ x, φ x • energyTransverse I w x) v +
          (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => energyGradient I i w)) (I v) =
            inner ℝ (∫ x, φ x • src x) (I v) + inner ℝ (∫ x, φ x • mode S x) v := by
  intro P mode src orig
  obtain ⟨w,t,a,h⟩ := physical_mode_cartesian_equation_on (fun _ => True) I d Y u S g G weak hR
    (fun η hs hc sub v _ => orig η hs hc sub v)
  exact ⟨w,t,a,fun φ hs hc sub v => h φ hs hc sub v trivial⟩

end ThermalCrystals.Ground.LiftRegularity
