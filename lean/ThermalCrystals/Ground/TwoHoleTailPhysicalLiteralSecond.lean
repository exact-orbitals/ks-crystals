import ThermalCrystals.Ground.TwoHoleTailPhysicalInverseWeight
import ThermalCrystals.Ground.TwoHoleTailPhysicalSecondGate

/-! Literal rung-zero transport for the second y shift. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep
open private root_radial_both from ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate

local notation "μ" => (volume : Measure Phys)

private theorem second_endpoint {b h₀ : ℝ} (hb : 0 < b) (hh₀ : 0 < h₀) (room : 2*h₀ ≤ b/4)
    {η : Phys → ℝ} (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2))) {h : Phys} (small : ‖h‖ < h₀)
    (y : Phys) (hy : rootRadialCut h₀ 0 y ≠ 0) :
    η y = 1 ∧ rootRadialCut h₀ 1 y = 1 ∧ rootRadialCut h₀ 1 (y+h) = 1 := by
  refine ⟨flat (mem_ball_zero_iff.mpr ?_), root_radial_both hh₀ 0 h small y hy⟩
  by_contra! hn
  apply hy
  apply variableRadialCut_outer
  · simp only [Nat.cast_zero]; linarith
  · simp only [Nat.cast_zero]; linarith

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

local notation "L" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' L nₛ

/-- Keep both L² operators on the same kinetic space. -/
abbrev PhysicalSecondGateRead {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (B : K →L[ℂ] K) (J Jw T : Lp K 2 μ →L[ℂ] Lp K 2 μ)
    (i : Fin 3) (t : ℝ) : Prop :=
  ‖B‖ ≤ 1 ∧ ∀ v : Lp K 2 μ, J (physicalCutOp T t v) = J (B.compLp (yQuot i t (Jw v)))

/-- No y-dependent multiplier is inserted into the inverse weight.
The two endpoints use only the next cutoff, and the actual cut
quotient still acts on the original first derivative. -/
theorem physical_literal_second_gate {hN : M.q*l^3 = nₛ+2}
    {gr : GreenLocalRepresentative L Γ.cell.green} {X Y : Cell} {width C α b h₀ : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (c R : Phys)
    (Z ζ r_obs p q δg : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hδg : 0 < δg)
    (hb : 0 < b) (hh₀ : 0 < h₀) (room : 2*h₀ ≤ b/4)
    (η : Phys → ℝ) (mη : MemLp (fun y => (η y : ℂ)) ⊤ μ)
    (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (i : Fin 3) (t : ℝ) (small : ‖t • EuclideanSpace.single i (1:ℝ)‖ < h₀) :
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalGate Q ha mY (d k) (sg k) (rootRadialCut h₀ k)
      (radial_pad_smooth hh₀ k).1 (radial_pad_smooth hh₀ k).2
    let B := twoHoleColumnMult L (Γ.twoHoleWeightRep ηs hηs c R Z ζ r_obs (-p) (-(q+1/2)))
    let T := cutShift (B := Kₛ) _ mη (t • EuclideanSpace.single i 1)
    PhysicalSecondGateRead (K := Kₛ) B (J 0).value (J 1).value T i t := by
  intro d sg J B T
  have cancel := Γ.physical_inverse_weight ηs hηs c R Z ζ r_obs p q δg hp hq hδg 0
  refine ⟨cancel.1, ?_⟩
  let W (k : ℕ) := twoHoleColumnMult L (Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k)
  have fact (u : Kₛ) : W 0 (B (W 1 u)) = W 0 u := by
    simpa only [W, B, Nat.cast_zero, Nat.cast_one, zero_div, add_zero] using cancel.2 u
  have read (k : ℕ) (u : Lp Kₛ 2 μ) : ⇑((J k).value u) =ᵐ[μ]
      fun y => rootRadialCut h₀ k y • W k (u y) :=
    plateau_conormalGate_value_ae Q ha mY (d k) (sg k) _
      (radial_pad_smooth hh₀ k).1 (radial_pad_smooth hh₀ k).2 u
  exact physical_second_gate (K := Kₛ) (W 0) (W 1) B fact (rootRadialCut h₀ 0)
    (rootRadialCut h₀ 1) η mη (J 0).value (J 1).value
    (read 0) (read 1) i t (second_endpoint hb hh₀ room flat small)

end ThermalCrystals.Ground.GroundCell
