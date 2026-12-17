import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulusRows

/-! Full annuli for the empty x word and its dilation together.
The column family is fixed before either row is read. The price
uses the pre-cell maxima supplied by physical_retained_uniform. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volX" => (volume : Measure Phys)
local notation "Slots" => Unit ⊕ (Fin 3 ⊕ (Fin 3 × Fin 3))
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]

local notation "H" => Lp K 2 volX

private theorem shell_price_le {E₀ E₁ C Eroot Emax Cmax a γ t : ℝ}
    (ht : 0 < t) (h₀ : E₀ ≤ Eroot) (h₁ : E₁ ≤ Emax) (hc : C ≤ Cmax) :
    ENNReal.ofReal (8*(5:ℝ)^a * (E₀ + 3*E₁ + 9*(5*(5*(C+1)+1))) * t^3 * t^(2*γ)) ≤
    ENNReal.ofReal (8*(5:ℝ)^a * (Eroot + 3*Emax + 9*(5*(5*(Cmax+1)+1))) * t^3 * t^(2*γ)) := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h₀, h₁, hc]

/-- The shell premise for the kinetic rows. Supply Cr.column and
the same graphs as for physical_kinetic_rows. No second choice
of graph, section family or smear enters the price. -/
theorem physical_retained_shell
    (word : Slots → List (Fin 3)) (zero : word (.inl ()) = [])
    (axis : ∀ i, word (.inr (.inl i)) = [i])
    (pair : ∀ i j, word (.inr (.inr (i,j))) = [j,i])
    (G : AngularChartDomain F Q H 3) {top j₀ m₀ : ℕ} {b r ε E₀ E₁ C : ℝ}
    (p₀ : PhysicalPairScales top b r) (hε : 0 < ε) (he : ε < 1/4)
    (J : ℕ → G.Mask) (B : H →L[ℂ] H) {η : Phys → ℝ}
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ volX)
    (S : Phys → F →L[ℂ] F) (col : List ConormalGenerator → Lp F 2 volX)
    (contract : ∀ z, ‖(J 0).value z‖ ≤ ‖(J 1).value z‖)
    (weak : PhysicalRetainedWeak G (J 1).value S p₀.step)
    (lower : PhysicalLowerSections G (J 1) (p₀.χ 1) col S p₀.step j₀ m₀ ε E₀ E₁)
    (one : 1 ≤ j₀)
    (paid : ∀ w : List ConormalGenerator, w.length ≤ j₀ → ∀ i,
      PhysicalPairedSections G J p₀.χ B (col w) i mη p₀.step m₀ ε E₁ C)
    (V V' : Fin 3 → Lp F 2 volX)
    (read : ∀ i, ∀ᵐ x ∂volX, (G.kinetic.compLp (V i)) x =
      p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col [])) x))
    (read' : ∀ i, ∀ᵐ x ∂volX, (G.kinetic.compLp (V' i)) x =
      p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col [.dilation])) x))
    {R Eroot Emax Cmax : ℝ}
    (small : R ≤ 1) (core : R ≤ r/(2*((top:ℝ)+2)))
    (e₀ : 0 ≤ E₀) (h₀ : E₀ ≤ Eroot) (e₁ : 0 ≤ E₁) (h₁ : E₁ ≤ Emax)
    (c : 0 ≤ C) (hc : C ≤ Cmax) :
    let k := m₀+1
    let u := fun j => physicalKineticWord G (J 0).value B k (col []) V (word j)
    let d := fun j => physicalKineticWord G (J 0).value B k (col [.dilation]) V' (word j)
    let E₂ := 5*(5*(Cmax+1)+1)
    let price := 8*(5:ℝ)^(angularExponent k ε) * (Eroot + 3*Emax + 9*E₂)
    ∀ t : ℝ, 0 < t → t ≤ R/2 →
      let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
      (∫⁻ x in A, ENNReal.ofReal (∑ j, ‖u j x‖^2)) +
        (∫⁻ x in A, ENNReal.ofReal (∑ j, ‖d j x‖^2)) ≤
      ENNReal.ofReal (price * t^3 * t^(2*((k:ℝ)-ε))) := by
  intro k u d E₂ price t ht half A
  have unit : t ≤ 1 := by linarith only [small, half]
  have room : 2*t ≤ r/(2*((top:ℝ)+2)) := (show 2*t ≤ R by linarith only [half]).trans core
  have empty : ([] : List ConormalGenerator).length ≤ j₀ := Nat.zero_le _
  have dil : ([.dilation] : List ConormalGenerator).length ≤ j₀ := one
  have base := physical_annulus_row word zero axis pair G p₀ hε he J B mη S col
    contract weak lower [] empty (paid [] empty) V read ht unit room
  have succ := physical_annulus_row word zero axis pair G p₀ hε he J B mη S col
    contract weak lower [.dilation] dil (paid [.dilation] dil) V' read' ht unit room
  have e₂ : 0 ≤ 5*(5*(C+1)+1) := by positivity
  have total := physical_annulus_total (a := angularExponent k ε) (γ := (k:ℝ)-ε)
    ht e₀ e₁ e₂ base succ
  exact total.trans (shell_price_le (a := angularExponent k ε) (γ := (k:ℝ)-ε) ht h₀ h₁ hc)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
