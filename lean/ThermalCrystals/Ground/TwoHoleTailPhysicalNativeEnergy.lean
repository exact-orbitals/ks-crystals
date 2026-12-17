import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedEnergy
import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeOrders
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs

/-! The x-layer constant is chosen before the lattice cell and its chart.
The same literal root gates survive into every attained wider section. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

local notation "μ" => (volume : Measure Phys)

/-- Uniform over cells with the stated chart, charge and spectator bounds.
The physical radial cutoff bound is obtained before the chart is chosen. -/
theorem physical_native_wider_energy (j₀ m₀ N K₂ : ℕ)
    {ε Zmax ζmax κmax b r D c t h₀ : ℝ} {K L : ℕ → ℝ}
    (hε : 0 < ε) (he : ε < 1/4) (hK₂ : m₀ + 2 + j₀ ≤ K₂)
    (hZmax : 0 ≤ Zmax) (hζmax : 0 ≤ ζmax) (hκmax : 0 ≤ κmax)
    (hr : 0 ≤ r) (hD : 1 ≤ D) (hK : ∀ j, 0 ≤ K j) (hL : ∀ j, 0 ≤ L j)
    (hc : 0 ≤ c) (tr : t ≤ r) (tb : t ≤ b) (small : t ≤ 1) (hh₀ : 0 < h₀) (cS : ℝ) :
    let top := 2*(N + conormalDepth j₀ m₀)+4
    ∃ Kx ≥ (0 : ℝ), ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
      {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
      {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
      {X Y : Cell} {width C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C),
      HasPhysicalConormalCharts Q b r D hD K L →
      ∀ (g : ℕ → Rep n) (d : ∀ j, FirstDerivatives (Λ.supercell l hl) (g j))
        (sg : ∀ j (π : Equiv.Perm (Fin n)) q, g j (q ∘ π) = g j q),
      (∀ j ≤ top, ∀ q, (∑ i, ∑ k, ((d j).d i k q)^2) ≤ cS^2 * (g (j+1) q)^2) →
      (∀ j ≤ top, ∀ q, |g j q| ≤ 1 * |g (j+1) q|) →
      ∀ {Z ζ : ℝ}, Z ≤ Zmax → ζ ≤ ζmax → C+ζ^2/2 ≤ κmax →
      ∀ {χ : ℕ → ℝ → ℝ}, PhysicalRootCutoffs top t c χ →
      let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
      let J := fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
        (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
      let act := fun (x : Phys) (p q : supported Q.Carrier (mYb b)) =>
        (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
      ∀ {Ncol : ℕ}, j₀ < Ncol → ∀ (outer : ℕ → ConormalInteriorStep G)
        (w : GraphColumn (conormalEvaluation Q (2*D)) (mYb b)),
        PhysicalSelectedRoot (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b))
          G J χ Ncol top r Z ζ C act outer w →
        ∀ Mx ≥ (0:ℝ), PhysicalBasePads (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b))
          G J χ top w Mx →
        PhysicalWiderFamily (ipF := physicalGraphIP (conormalEvaluation Q (2*D)) (mYb b))
          G J χ Ncol j₀ m₀ N ε r Z ζ C act outer w
          (padBound Kx Mx (conormalDepth j₀ m₀)) := by
  intro top
  -- Project both uniform witnesses before introducing any chart variables.
  have radial := physical_root_cut_dom hh₀ top
  let A := radial.choose
  let B := max ((A*cS)^2) (A^2)
  have hB : 0 ≤ B := (sq_nonneg A).trans (le_max_right _ _)
  have hD₂ : 0 ≤ 2*D := by linarith only [hD]
  have hK' : 0 ≤ conormalJetCap K K₂ := Finset.sum_nonneg fun j _ => hK j
  have hL' : 0 ≤ conormalJetCap L K₂ := Finset.sum_nonneg fun j _ => hL j
  have hC₁ : 0 ≤ (2*D)*(2*conormalJetCap K K₂+conormalJetCap L K₂) :=
    mul_nonneg hD₂ (add_nonneg (mul_nonneg zero_le_two hK') hL')
  have hC₂ : 0 ≤ (2*D)*conormalJetCap L K₂ := mul_nonneg hD₂ hL'
  have energy := physical_selected_energy j₀ m₀ N K₂ hε he hZmax hζmax hκmax
    hC₁ hC₂ hK₂ hB hc hr
  refine ⟨energy.choose, energy.choose_spec.1, ?_⟩
  intro Λ M l n hl Γ hN gr X Y width C Q charts g d sg dsum dval Z ζ hz hy hκ χ cuts G J act
    Ncol hcol outer w selected Mx hMx base
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let E := conormalEvaluation Q (2*D)
  let V := ↥(graph (embed E (mYb b)))
  let S := ↥(supported Q.Carrier (mYb b))
  letI ip : InnerProductSpace ℂ V := physicalGraphIP E (mYb b)
  letI : TopologicalSpace.SeparableSpace V :=
    @separable_of_embedding V (Lp (ColumnSpace' (Λ.supercell l hl) n) 2 μ) _ ip _ _ _ _ _
      G.kinetic (G.embed_inj.comp G.spec_inj)
  letI : TopologicalSpace.SeparableSpace S := separable_of_embedding G.embed G.embed_inj
  refine energy.choose_spec.2 (F := V) (Q := S) (K := ColumnSpace' (Λ.supercell l hl) n)
    G J χ hcol (Z := Z) (ζ := ζ) (C := C) act outer w selected ?_ Mx hMx base
  intro Cr s data row
  exact physical_native_order_data Q hD charts (Ncol := Ncol) (top := top) K₂ Cr g d sg
    (rootRadialCut h₀)
    (fun j => (radial_pad_smooth hh₀ j).1) (fun j => (radial_pad_smooth hh₀ j).2)
    (A := A) (cS := cS) (B := B) hz hy hκ cuts tr tb small radial.choose_spec.1
    (le_max_left _ _) (le_max_right _ _) dsum dval
    radial.choose_spec.2.1 radial.choose_spec.2.2 s data row

end ThermalCrystals.Ground.GroundCell
