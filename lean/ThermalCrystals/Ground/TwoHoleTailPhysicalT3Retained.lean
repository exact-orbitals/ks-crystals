import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Price
import ThermalCrystals.Ground.TwoHoleTailPhysicalT3KineticJet
import ThermalCrystals.Ground.TwoHoleTailPhysicalAnnulusShell

/-! The same chart, two graphs and joint representative enter the
projected row, shell and local y jet. No graph is selected here. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volX" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 volX

/-- Input graphs and tests are precisely the fields of the paired
jet. The empty gauged read concerns the projected value of Cr itself. -/
theorem physical_retained_t3 [TopologicalSpace.SeparableSpace K]
    (G : AngularChartDomain F Q H 3) {top j₀ m₀ : ℕ} {b r ε E₀ E₁ C : ℝ}
    (p₀ : PhysicalPairScales top b r) (hε : 0 < ε) (he : ε < 1/4)
    (J : ℕ → G.Mask) (B : H →L[ℂ] H) {η : Phys → ℝ}
    (mη : MemLp (fun y => (η y : ℂ)) ⊤ volX)
    (S : Phys → F →L[ℂ] F) {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol)
    (room : j₀ < Ncol) (rows : PhysicalKineticRows G p₀)
    (contract : ∀ z, ‖(J 0).value z‖ ≤ ‖(J 1).value z‖)
    (weak : PhysicalRetainedWeak G (J 1).value S p₀.step)
    (lower : PhysicalLowerSections G (J 1) (p₀.χ 1) Cr.column S p₀.step j₀ m₀ ε E₀ E₁)
    (one : 1 ≤ j₀)
    (paid : ∀ w : List ConormalGenerator, w.length ≤ j₀ → ∀ i,
      PhysicalPairedSections G J p₀.χ B (Cr.column w) i mη p₀.step m₀ ε E₁ C)
    (V V' : Fin 3 → Lp F 2 volX)
    (read : ∀ i, ∀ᵐ x ∂volX, (G.kinetic.compLp (V i)) x =
      p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column [])) x))
    (read' : ∀ i, ∀ᵐ x ∂volX, (G.kinetic.compLp (V' i)) x =
      p₀.χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (Cr.column [.dilation])) x))
    {R Eroot Emax Cmax : ℝ}
    (small : R ≤ 1) (core : R ≤ r/(2*((top:ℝ)+2)))
    (e₀ : 0 ≤ E₀) (h₀ : E₀ ≤ Eroot) (e₁ : 0 ≤ E₁) (h₁ : E₁ ≤ Emax)
    (c : 0 ≤ C) (hc : C ≤ Cmax)
    {s ζ A : ℝ} (sy : s ≤ p₀.h₀)
    (trace : PhysicalT3Trace ζ s (physicalT3Price (m₀+1) ε Eroot Emax Cmax)
      (((m₀+1:ℕ):ℝ)-ε) A)
    (T : K →L[ℂ] K)
    (gate : ∀ v, ∀ᵐ y ∂volX, y ∈ ball (0:Phys) p₀.h₀ → (J 0).value v y = T (v y))
    (Ft : Phys × Phys → K) :
    let k := m₀+1
    let U := Cr.column []
    let R₀ := r/(2*((top:ℝ)+2))
    (∀ i, PhysicalTailDerivative T R₀ p₀.h₀ i (angularTail k (G.kinetic.compLp U))
      (angularTail k ((G.dy i).compLp U))) →
    (∀ i j, PhysicalTailDerivative T R₀ p₀.h₀ j (angularTail k ((G.dy i).compLp U))
      (angularTail k (B.compLp ((G.dy j).compLp (V i))))) →
    (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 R),
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        (J 0).value.compLp (angularTail k (G.kinetic.compLp U)) x y =
          Real.exp (ζ * ‖y‖) • Ft (x,y)) →
    TailPlateauT3 Ft R s (((k:ℕ):ℝ)-ε) A := by
  intro k U R₀ first second value
  let u := physicalKineticWord G (J 0).value B k U V
  let d := physicalKineticWord G (J 0).value B k (Cr.column [.dilation]) V'
  have row := rows (j₀ := j₀) (m₀ := m₀) (ε := ε) (E₁ := E₁) (C := C) Cr one room
    J B mη paid V V' read read' k R core
  have shell := physical_retained_shell t3JetWord rfl (fun _ => rfl) (fun _ _ => rfl)
    G p₀ hε he J B mη S Cr.column contract weak lower one paid V V' read read'
    small core e₀ h₀ e₁ h₁ c hc
  obtain ⟨f, mem, joint⟩ := physical_kinetic_joint u
  have jet := physical_t3_kinetic_jet G (J 0).value B k U V core sy T gate
    first second f (joint R s)
  letI := InnerProductSpace.rclikeToReal ℂ K
  exact trace R Ft f u d (fun w _ => mem w) row shell (joint R s) jet value

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
