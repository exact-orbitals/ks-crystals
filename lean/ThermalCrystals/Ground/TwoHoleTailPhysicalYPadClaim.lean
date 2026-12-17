import ThermalCrystals.Ground.TwoHoleTailPhysicalYData

/-! Keep the single-axis implications and every projection of the paid
witness on the abstract chart. The physical application only supplies the
chart, the masks and the estimates on the same rungs. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open ColumnEngine
open ConormalChartColumns ConormalInteriorStep

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

local notation "μ" => (volume : Measure Phys)

/-- The single-axis readout of physical_y_data. Resolve the column, pad
and drift projections in the chart's own Hilbert structure. -/
abbrev PhysicalYPadReadout {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol : ℕ}
    (Cr Cq : ConormalChartColumns G.kinetic Ncol)
    (J J₂ : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (K₂ top : ℕ) (Zmax ζmax κmax C₁ C₂ Cy Md r B c : ℝ) : Prop :=
    ∃ P : YPadData (F := F) (Q := Q) (H := Lp K 2 μ) (n := 3)
      G Cr Cq K₂ top Zmax ζmax κmax 0 C₁ C₂ (C₁+C₂) Cy (2*Cy) Md r B c,
      P.J = J ∧ P.J₂ = (fun j => (J₂ j).full) ∧ P.χ = χ ∧
      ∀ j w k a δ, P.Yd j w k a δ =
        driftMass (J₂ j).full ((J (j+1)).value.comp G.kinetic) (χ j) a δ k (Cr.column w)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Both uses of the moved mask refer to the same full graph map. -/
def PhysicalYPadClaim (G : AngularChartDomain F Q (Lp K 2 μ) 3) {Ncol : ℕ}
    (Cr Cq : ConormalChartColumns G.kinetic Ncol)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (J₂ : ℕ → G.Mask)
    (χ : ℕ → ℝ → ℝ) (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G)
    (Gy : ∀ j, ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) (s j)))
    (K₂ top : ℕ) (Z ζ κ Zmax ζmax κmax C₁ C₂ Cy Md r t B c : ℝ) : Prop :=
    (∀ j ≤ top, ∀ i ≤ K₂, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      ‖iteratedFDeriv ℝ i (fun y => (Gy j).val y f h) x‖ ≤ Cy * ‖f‖ * ‖h‖) →
    (∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, ∀ f h,
      (Gy j).val x ((J j).full ((J j).full f)) h =
        (Gy j).val x ((J j).full f) ((J₂ j).full h)) →
    (∀ j ≤ top, PhysicalPaidRung (F := F) (Q := Q) (K := K) (G := G)
      (s j) Cr Cq (J j) (vel j) (Gy j) (J₂ j).full
      (J (j+1)) (χ j) Z ζ κ Md) →
    PhysicalYPadReadout G Cr Cq J J₂ χ K₂ top Zmax ζmax κmax C₁ C₂ Cy Md r B c

variable {G : AngularChartDomain F Q (Lp K 2 μ) 3} {Ncol K₂ top m : ℕ}
    {Z ζ κ Zmax ζmax κmax C₁ C₂ Cy Md r t B c : ℝ}

/-- Apply the paid chart theorem before specializing the graph carrier. -/
theorem physical_y_pad_claim (Cr Cq : ConormalChartColumns G.kinetic Ncol)
    (hZ : 0 ≤ Z ∧ Z ≤ Zmax) (hζ : 0 ≤ ζ ∧ ζ ≤ ζmax) (hκ : 0 ≤ κ ∧ κ ≤ κmax)
    (norming : ∀ f : F, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i : Fin 3, ‖(G.dy i f : Lp K 2 μ)‖^2)
    (J : ℕ → G.Mask) (vel : ∀ j, (J j).Velocity) (J₂ : ℕ → G.Mask)
    (A : ∀ j, (J j).ChartForm (ball 0 r) K₂ m 0 C₁ C₂)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hK₂ : 1 ≤ K₂) (hCy : 0 ≤ Cy)
    {χ : ℕ → ℝ → ℝ} {depth : ℕ} (cuts : PhysicalRootCutoffs depth t c χ) (room : top ≤ depth)
    (ht : 0 < t) (tr : t ≤ r) (small : t ≤ 1)
    (s : ℕ → ConormalInteriorStep (F := F) (Q := Q) (H := Lp K 2 μ) G) (region : ∀ j ≤ top, (s j).U = ball 0 r)
    (same : ∀ j ≤ top, ∀ x ∈ ball (0:Phys) t, (s j).F₀.val x = (A j).full x)
    (form : ∀ j ≤ top, ∀ f : Q, (∑ i : Fin m, ‖((A j).derivative i f : Lp K 2 μ)‖^2) ≤
      B * ‖(J (j+1)).value (G.embed f)‖^2)
    (der : ∀ j ≤ top, ∀ (i : Fin 3) (h : Lp K 2 μ), ‖(J j).derivative i h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (val : ∀ j ≤ top, ∀ h : Lp K 2 μ, ‖(J j).value h‖^2 ≤ B * ‖(J (j+1)).value h‖^2)
    (Gy : ∀ j, ConormalChartForm F (ConormalInteriorStep.U
      (F := F) (Q := Q) (H := Lp K 2 μ) (G := G) (s j))) :
    PhysicalYPadClaim G Cr Cq J vel J₂ χ s Gy K₂ top Z ζ κ Zmax ζmax κmax C₁ C₂ Cy Md r t B c := by
  exact physical_y_data (G := G) (Md := Md) Cr Cq hZ hζ hκ norming J vel (fun j => (J₂ j).full)
    A h₁ h₂ hK₂ hCy cuts room ht tr small s region same form der val Gy

end ThermalCrystals.Ground.GroundCell
