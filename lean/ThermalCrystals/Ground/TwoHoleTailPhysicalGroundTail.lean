import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundSlice
import ThermalCrystals.Ground.TwoHoleTailPhysicalGatedTailCore
import ThermalCrystals.Ground.TwoHoleTailPhysicalSphereTail
import ThermalCrystals.Ground.GenericAngularTransverseCurry

/-! The actual two-hole angular-tail representative behind the gate
from the ground plateau. Both sides keep the same spectator operator. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]

abbrev physicalSlotValue (u : Lp (Lp K 2 μ) 2 μ) (x y : Phys) : K := u x y

abbrev physicalTailValue (k : ℕ) (u : Lp (Lp K 2 μ) 2 μ) (x y : Phys) : K :=
  angularTail k u x y

theorem physical_gated_modes (R s : ℝ) (T : K →L[ℂ] K)
    (u : Lp (Lp K 2 μ) 2 μ) (F : Phys × Phys → K) (a : Phys → ℝ)
    (f : Phys × Phys → K) (mf : MemLp f 2 (Measure.prod μ μ))
    (B : ℝ) (out : ∀ x y, B < ‖y‖ → f (x,y) = 0)
    (core : ∀ x ∈ closedBall (0:Phys) R, ∀ y ∈ closedBall (0:Phys) s,
      f (x,y) = a y • F (x,y))
    (raw : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) s →
      T (u x y) = T (a y • F (x,y))) (k : ℕ) :
    ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) s →
      T (angularTail k u x y) =
        T (a y • (F (x,y) - ∑ d ∈ Finset.range k, partialWave d (fun z => F (z,y)) x)) := by
  obtain ⟨v, read⟩ := exists_curry_physical_L2 (u := f) mf
  have same : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → ∀ᵐ y ∂μ,
      y ∈ closedBall (0:Phys) s → T (u x y) = T (v x y) := by
    filter_upwards [raw, read] with x hx hv ox
    filter_upwards [hx ox, hv] with y hy he oy
    rw [hy oy, he, core x ox y oy]
  have agree := physical_gated_tail_agree k T R s u v same
  have joint := physical_sphere_tail k v f mf B out read
  filter_upwards [agree, joint] with x hx hj ox
  filter_upwards [hx ox, hj] with y hy he oy
  rw [hy oy, he, core x ox y oy, smul_sub, Finset.smul_sum]
  have modes (d : ℕ) : partialWave d (fun z => f (z,y)) x =
      a y • partialWave d (fun z => F (z,y)) x :=
    physical_partial_wave_core d _ _ (a y) R (fun z hz => core z hz y oy) ox
  simp only [modes]

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary ColumnEngine TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)

local notation "S" => Λ.supercell l hl
local notation "Kₛ" => ColumnSpace' S (M.q*l^3-2)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

theorem physical_ground_tail {b r : ℝ} (hb : 0 < b) (rb : r ≤ b/2)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A)
    (i : Fin (m+1)) (ζ : ℝ) (T : Kₛ →L[ℂ] Kₛ) (u : Lp (Lp Kₛ 2 μ) 2 μ)
    (raw : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) (r/8) → ∀ᵐ y ∂μ,
      y ∈ closedBall (0:Phys) (b/4) →
      T (physicalSlotValue (K := Kₛ) u x y) = T (Γ.twoHoleGaugedColumn hn c R ζ (x,y))) (k : ℕ) :
    ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) (r/8) → ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) (b/4) →
      T (physicalTailValue (K := Kₛ) k u x y) = T (Γ.twoHoleGaugedAngularTail hn c R ζ k (x,y)) := by
  obtain ⟨f, mf, ⟨B, out⟩, core⟩ := Γ.physical_ground_slice hn c R hb rb inner i ζ
  exact physical_gated_modes (r/8) (b/4) T u (Γ.twoHoleChartColumn hn c R)
    (fun y => Real.exp (ζ * ‖y‖)) f mf B out core raw k

end ThermalCrystals.Ground.GroundCell
