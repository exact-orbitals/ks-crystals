import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPadBridge
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginChart

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep ConormalChartColumns

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

open private selected_pad_at_chart from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPadBridge

open private selected_axis_at_budget selected_first_signature selected_consume_axis from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase
open private selected_result_at_indices from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase

private theorem selected_consume_paid_origin {O P : Prop}
    (consume : O → P) (paid : O) : P :=
  consume paid

open private selectedWide from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase

private theorem selected_paid_callback {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 (volume : Measure Phys)) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    {Ncol j₀ m₀ N top : ℕ} {r Z ζ C : ℝ} (act : Phys → Q → Q → ℂ)
    (room : top ≤ 2*(N + conormalDepth j₀ m₀)+4)
    {R : ConormalInteriorStep G → Prop}
    {P : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol → Prop}
    (axis : ∀ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol)
        (s : ℕ → ConormalInteriorStep G) (z : ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ipF) G Cr)) →
      R z → z.Row (physicalShiftRoot (ipF := ipF) G Cr) → P Cr)
    (pad : ∀ Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol, P Cr → P Cr) :
    ∀ (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 (volume : Measure Phys)) (ε E : ℝ),
      R (outer Ncol) →
      (outer Ncol).Row ((List.range Ncol).foldl (fun v i => (outer i).crop v) u) →
      PhysicalWiderFamily G J χ Ncol j₀ m₀ N ε r Z ζ C act outer u E →
    ∃ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      physicalShiftRoot (ipF := ipF) G Cr = (List.range Ncol).foldl (fun v i => (outer i).crop v) u ∧
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ipF) G Cr)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → selectedWide (ipF := ipF) G J χ Cr j₀ m₀ N ε δ E) ∧ P Cr := by
  refine selected_consume_axis (F := F) (Q := Q) (K := K) (ipF := ipF)
    (Ncol := Ncol) (j₀ := j₀) (m₀ := m₀) (N := N) (top := top)
    (R := R) (P := fun Cr _ => P Cr)
    (r := r) (Z := Z) (ζ := ζ) (C := C) G J χ act room ?_
  intro Cr s z rows read origin
  have onRows := axis Cr s z rows
  have onOuter := onRows read
  have onOrigin := selected_consume_paid_origin onOuter origin
  exact pad Cr onOrigin

open private selected_pad_support_spec from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPadBridge

private theorem selected_finish_paid {A K : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : A →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y)
    (inj : Function.Injective E) (r h₀ : ℝ)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (Ncol : ℕ)
    (bridge : selected_pad_support_spec E mY inj r h₀ η sm cp off Ncol) :
    let G := supportedChart E inj mY
    ∀ (J : ℕ → G.Mask) (J₂ : Phys → ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
      (K₂ Ny : ℕ) (Zmax ζmax κmax C₁ C₂ Cy Md B c₀ : ℝ),
    let first := fun Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol =>
          (∀ (h : Phys) (cₛ : ℝ), ‖h‖ < h₀ → |cₛ| * ‖h‖ ≤ 1 →
            let Cq := physicalCutQuotient E inj mY η sm cp off h Cr cₛ
            PhysicalYPadReadout (F := ↥(graph (embed E mY))) (ipF := physicalGraphIP E mY)
              (Q := ↥(supported A mY)) (K := K)
              G Cr Cq J (J₂ h) χ K₂ (2*Ny+4) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀)
    ∀ (j₀ m₀ N top : ℕ) (Z ζ C : ℝ) (act : Phys → ↥(supported A mY) → ↥(supported A mY) → ℂ)
      (room : top ≤ 2*(N + conormalDepth j₀ m₀)+4)
      (R : ConormalInteriorStep G → Prop),
    (∀ (Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol)
        (s : ℕ → ConormalInteriorStep G) (z : ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := physicalGraphIP E mY) G Cr)) →
      R z → z.Row (physicalShiftRoot (ipF := physicalGraphIP E mY) G Cr) → first Cr) →
    ∀ (outer : ℕ → ConormalInteriorStep G) (u : Lp ↥(graph (embed E mY)) 2 (volume : Measure Phys)) (ε E₀ : ℝ),
      R (outer Ncol) →
      (outer Ncol).Row ((List.range Ncol).foldl (fun v i => (outer i).crop v) u) →
      PhysicalWiderFamily (ipF := physicalGraphIP E mY) G J χ Ncol j₀ m₀ N ε (r/8) Z ζ C act outer u E₀ →
    ∃ (Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      physicalShiftRoot (ipF := physicalGraphIP E mY) G Cr = (List.range Ncol).foldl (fun v i => (outer i).crop v) u ∧
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := physicalGraphIP E mY) G Cr)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → selectedWide (ipF := physicalGraphIP E mY) G J χ Cr j₀ m₀ N ε δ E₀) ∧ first Cr := by
  intro G J J₂ χ K₂ Ny Zmax ζmax κmax C₁ C₂ Cy Md B c₀ first
  intro j₀ m₀ N top Z ζ C act room R axis
  have paid : ∀ Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol,
      first Cr → first Cr :=
    bridge J J₂ χ K₂ Ny Zmax ζmax κmax C₁ C₂ Cy Md B c₀
  have consume := selected_paid_callback (F := ↥(graph (embed E mY)))
    (ipF := physicalGraphIP E mY) (Q := ↥(supported A mY)) (K := K)
    (Ncol := Ncol) (j₀ := j₀) (m₀ := m₀) (N := N) (top := top)
    (R := R) (P := first) (r := r/8) (Z := Z) (ζ := ζ) (C := C) G J χ act room axis
  have donePaid := consume paid
  exact donePaid

end ThermalCrystals.Ground.GroundCell
