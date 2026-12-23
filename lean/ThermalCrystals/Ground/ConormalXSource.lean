module

public import ThermalCrystals.Ground.ConormalKinetic

/-! # The mixed x-Hamiltonian and its dilation commutator source -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity.AngularEnergySection
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {n k : ℕ} {A : AngularEnergyFibre H Q n} {a δ : ℝ}
local notation "μ" => (volume : Measure Phys)
local notation "K" => Lp H 2 μ

/-- The tagged Hamiltonian and its dilation source on the same squared angular test. Only first
unweighted derivatives of the predecessor enter. The pole term vanishes at an interstitial
observation. -/
theorem original_mixed_x_sources [TopologicalSpace.SeparableSpace H] (D P : AngularEnergySection A k a δ)
    (cut : P.χ=D.χ) (gate : P.J=D.J) (hδ : 0<δ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => D.χ ‖x‖))
    (w : K) (dw dp : Fin 3 → K) (wweak : HasHilbertWeakGradient w (fun j => dw j))
    (pweak : HasHilbertWeakGradient P.u (fun j => dp j))
    (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) (Z : ℝ) :
    let kin := ∑ j, inner ℂ (dw j) (dp j)
    let pole := (Z:ℂ) * ∫ x : Phys, ‖x‖⁻¹ • inner ℂ (w x) (P.u x)
    let L := kin/2 - pole
    let Kbound := 3*(Real.sqrt D.xEnergy+Real.sqrt D.radialCutoffCost)*(Real.sqrt P.xEnergy+Real.sqrt P.radialCutoffCost)
    let Pbound := |Z| * Real.sqrt D.mass*Real.sqrt P.invEnergy
    ‖L‖≤Kbound/2+Pbound ∧ ‖2*L+pole‖≤Kbound+Pbound ∧ ‖pole‖≤Pbound := by
  intro kin pole L Kbound Pbound
  have smoothG := (contDiff_angularWeight a hδ).mul smooth
  have compactG := compact.mul_left (f:=fun x : Phys => angularWeight a δ ‖x‖)
  have kinetics := D.original_mixed_kinetic P cut gate hδ smooth compact w dw dp wweak pweak test
  have poles : ‖pole‖≤Pbound := (D.original_mixed_pole P cut gate w (smoothG.continuous.memLp_top_of_hasCompactSupport compactG volume) test Z).2
  have half : ‖kin/2‖≤Kbound/2 := by simpa only [norm_div,Complex.norm_ofNat] using div_le_div_of_nonneg_right kinetics (by norm_num : 0≤(2:ℝ))
  refine ⟨(norm_sub_le _ _).trans (add_le_add half poles),?_,poles⟩
  have eq : 2*L+pole=kin-pole := by dsimp only [L];ring
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add kinetics poles)

end ThermalCrystals.Ground.ColumnRegularity.AngularEnergySection
