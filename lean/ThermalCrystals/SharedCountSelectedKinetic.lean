import ThermalCrystals.SharedCountPhysicalGate

/-! # Localization energy at the same radius as the retained physical count trial -/
noncomputable section
open MeasureTheory Set Finset
namespace ThermalCrystals.RadialCountGate
open PhysicalBoundary GateKinetic

/-- A pinched trial with dominated derivatives pays the squared-cutoff energy
in the original canonical ensemble. Only the explicitly displayed upper
transition is charged to a larger-count probability. -/
theorem selected_gate_kinetic :
    ∃ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
      {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl) (z : Phys) {r a t ℓ : ℝ}
      (hr : 0<r) (ha : 0<a) (ht : 2*r<t) (hℓ : 0<ℓ),
      ℓ≤r → 2*r≤a → t+2*r≤2*a → 2*a<greenInjectivityRadius (Λ.supercell l hl) →
      ∀ (K α b m : ℝ), 0≤K → 0<b →
      let S := Λ.supercell l hl
      let χ := physicalCountProfile S z hr
      let ξ := physicalCountProfile S z ha
      let ρ := physicalCollarProfile S z ℓ hr ht
      let G := derivatives (N:=M.q*l^3) K α b χ ξ ρ
      let w := fun x : SectorConfig (M.q*l^3) =>
        lowerCountGate K α (profileCount χ.val x)*upperCountGate b (profileCount ξ.val x)
      let ν := B.configurationLaw
      let H := {x : SectorConfig (M.q*l^3) | b ≤ taggedCount (radialCoreBall S z (2*a)) x}
      (3/4)*(∫ x, (w x)^2 ∂ν) ≤ m →
      ∀ {f : Rep (M.q*l^3)} (J : Derivatives S f),
      (∀ i j x, |J.d i j x| ≤ |G.d i j x|) →
        (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
          4*(((K^α)^2*(D/r^2)*(2*b) + 4*A*(D/ℓ^2))*m) +
            3*(A*(D/r^2)/b)*ν.real H := by
  obtain ⟨A,hA,D,hD,all⟩ := physical_kinetic_budget
  refine ⟨A,hA,D,hD,?_⟩
  intro Λ M β l hl B z r a t ℓ hr ha ht lh scale core room fit K α b m hK hb S χ ξ ρ G w ν H retain f J dom
  let C := (K^α)^2*(D/r^2)*(2*b)+4*A*(D/ℓ^2)
  have cn : 0≤C := by dsimp [C]; positivity
  have old := all B z hr ha ht lh scale core room fit K α b hK hb
  have bound : (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤ (∑ i, ∑ j, ∫ x, (G.d i j x)^2 ∂ν) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have ij (g : Rep (M.q*l^3)) : Integrable (fun x => (g x)^2) ν :=
      (g.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_mono (ij _) (ij _) (fun x => sq_le_sq.mpr (dom i j x))
  have total : (∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂ν) ≤
      3*(C*(∫ x, (w x)^2 ∂ν)+(A*(D/r^2)/b)*ν.real H) := bound.trans old
  have weighted := mul_le_mul_of_nonneg_left retain cn
  change _ ≤ 4*(C*m)+3*(A*(D/r^2)/b)*ν.real H
  linarith only [total,weighted]

end ThermalCrystals.RadialCountGate
