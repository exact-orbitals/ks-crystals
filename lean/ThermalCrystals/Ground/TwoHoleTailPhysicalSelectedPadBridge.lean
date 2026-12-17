import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginChart

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep ConormalChartColumns

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

open private selected_result_at_indices from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase

private def selected_pad_support_spec {A K : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : A →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y)
    (inj : Function.Injective E) (r h₀ : ℝ)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (Ncol : ℕ) : Prop :=
    let G := supportedChart E inj mY
    ∀ (J : ℕ → G.Mask) (J₂ : Phys → ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
      (K₂ Ny : ℕ) (Zmax ζmax κmax C₁ C₂ Cy Md B c₀ : ℝ),
    let first := fun Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol =>
          (∀ (h : Phys) (cₛ : ℝ), ‖h‖ < h₀ → |cₛ| * ‖h‖ ≤ 1 →
            let Cq := physicalCutQuotient E inj mY η sm cp off h Cr cₛ
            PhysicalYPadReadout (F := ↥(graph (embed E mY))) (ipF := physicalGraphIP E mY)
              (Q := ↥(supported A mY)) (K := K)
              G Cr Cq J (J₂ h) χ K₂ (2*Ny+4) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀)
    ∀ Cr : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol,
      (∀ (h : Phys) (cₛ : ℝ), ‖h‖ < h₀ → |cₛ| * ‖h‖ ≤ 1 →
      let Cq := physicalCutQuotient E inj mY η sm cp off h Cr cₛ
      PhysicalYPadReadout (F := ↥(graph (embed E mY))) (ipF := physicalGraphIP E mY)
        (Q := ↥(supported A mY)) (K := K)
        G Cr Cq J (J₂ h) χ K₂ (2*Ny+4) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀) → first Cr

private theorem selected_pad_at_support {A K : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (E : A →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y)
    (inj : Function.Injective E) (r h₀ : ℝ)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ Y, η y = 0) (Ncol : ℕ) :
    selected_pad_support_spec E mY inj r h₀ η sm cp off Ncol := by
  delta selected_pad_support_spec
  intro G
  intro J J₂ χ K₂ Ny Zmax ζmax κmax C₁ C₂ Cy Md B c₀ first Cr paid
  intro h cₛ hh hs
  have point := paid h cₛ hh hs
  let Cq : PhysicalChartColumns (ipF := physicalGraphIP E mY) G.kinetic Ncol :=
    physicalCutQuotient E inj mY η sm cp off h Cr cₛ
  have target := selected_result_at_indices
    (F := ↥(graph (embed E mY))) (ipF := physicalGraphIP E mY)
    (Q := ↥(supported A mY)) (K := K)
    (Ncol := Ncol) G Cr Cq J (J₂ h) χ K₂ (2*Ny+4) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀
  have checked := target (G' := G) (Cr' := Cr) (Cq' := Cq) (J' := J) (J₂' := J₂ h) point
  have aligned := checked rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  exact aligned

private theorem selected_pad_at_chart {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (Ncol : ℕ) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    selected_pad_support_spec (A := Q.Carrier)
      (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
      E (mYb b) inj r h₀ η sm cp off Ncol := by
  intro E inj
  have atSupport := selected_pad_at_support (A := Q.Carrier)
    (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)) E (mYb b) inj
  exact atSupport r h₀ η sm cp off Ncol

end ThermalCrystals.Ground.GroundCell
