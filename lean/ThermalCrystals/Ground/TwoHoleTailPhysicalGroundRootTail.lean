import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundPlateau
import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundTail
import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSection
import ThermalCrystals.Ground.TwoHoleTailPhysicalPlateau
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftPad

/-! The empty-word kinetic representative used by the paired grid
equals the literal depth-masked, weighted high tail on the core. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

theorem physical_output_tail_read {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T : K →L[ℂ] K) (J : Lp K 2 μ →L[ℂ] Lp K 2 μ)
    (R s h : ℝ) (small : h ≤ s) (u : Lp (Lp K 2 μ) 2 μ) (F : Phys × Phys → K)
    (gate : ∀ v, ∀ᵐ y ∂μ, y ∈ ball (0:Phys) h → J v y = T (v y))
    (read : ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → ∀ᵐ y ∂μ, y ∈ closedBall (0:Phys) s →
      T (u x y) = T (F (x,y))) :
    ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) R → ∀ᵐ y ∂μ, y ∈ ball (0:Phys) h →
      J.compLp u x y = T (F (x,y)) := by
  filter_upwards [J.coeFn_compLp u, read] with x hx a ox
  rw [hx]
  filter_upwards [gate (u x), a ox] with y hy b oy
  exact (hy oy).trans (b (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp oy).le.trans small)))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep
open private output_radial_one from ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSection

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)

local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' S nₛ

set_option maxSynthPendingDepth 2 in
theorem physical_ground_root_tail {b r δg C D : ℝ} (hδg : 0 < δg) (top : ℕ)
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : M.q*l^3 = nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R)
      ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (rb : r ≤ b/2)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (Z ζ r_obs p q : ℝ)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (small : h₀ ≤ b/4) (δ : ℝ) (a : ℕ) (scale : δg = δ/(2:ℝ)^a) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let width := (((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let d := Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+((0:ℕ):ℝ)/2) δg 0
    let sg := Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+((0:ℕ):ℝ)/2) δg 0
    let J := conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) d sg hh₀ 0
    let u := Γ.conormalGroundJet hn c R (inner.cut i) (twoHoleSmoothMask S nₛ X Y width) ζ
    ∀ (w : GraphColumn E (mYb b)),
    (∀ᵐ x ∂μ, lpValue (B:=Kₛ) (graphColumnValue E (mYb b) w x) =ᵐ[μ] fun y => u.value (x,y)) →
    ∀ (s : ℕ → ConormalInteriorStep G),
    (∀ j, (s j).J = conormalFixedGate Q hD (mYb b) hb j) →
    (∀ j, (s j).χ = conormalFixedXCut r j) →
    ∀ {N : ℕ} (Cr : PhysicalChartColumns (ipF := physicalGraphIP E (mYb b)) G.kinetic N),
    Cr.column [] = (List.range N).foldl (fun v j => (s j).crop v) w →
    ∀ k : ℕ, ∀ᵐ x ∂μ, x ∈ closedBall (0:Phys) (r/8) → ∀ᵐ y ∂μ, y ∈ ball (0:Phys) h₀ →
      physicalSlotValue (K := Kₛ)
        (J.value.compLp (angularTail k (G.kinetic.compLp (Cr.column [])))) x y =
      Γ.twoHoleDepthSmoothMask c R δ a
        (Γ.twoHoleWeightMul η c R Z ζ r_obs p q (Γ.twoHoleGaugedAngularTail hn c R ζ k (x,y))) := by
  intro X Y width E G d sg J u w raw s mask cut N Cr crop k
  let g := Γ.twoHoleGateRep η hη c R Z ζ r_obs p q δg 0
  let T := twoHoleColumnMult S g
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  have bare := Γ.physical_ground_plateau hn c R hδg top Q hD hb hr rb inner i η hη
    Z ζ r_obs p q w raw s mask cut Cr crop
  have tail := Γ.physical_ground_tail hn c R hb rb inner i ζ T (G.kinetic.compLp (Cr.column [])) bare k
  have gate (v : Lp Kₛ 2 μ) : ∀ᵐ y ∂μ, y ∈ ball (0:Phys) h₀ → J.value v y = T (v y) := by
    have h : ⇑(J.value v) =ᵐ[μ] fun y => rootRadialCut h₀ 0 y • twoHoleColumnMult S
        (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+((0:ℕ):ℝ)/2) δg 0) (v y) :=
      plateau_conormalGate_value_ae Q (conormalAlpha_pos hD) (mYb b) d sg
        (rootRadialCut h₀ 0) (radial_pad_smooth hh₀ 0).1 (radial_pad_smooth hh₀ 0).2 v
    filter_upwards [h] with y hy oy
    simpa only [output_radial_one hh₀ oy, one_smul, Nat.cast_zero, zero_div, add_zero, T, g] using hy
  have same := physical_output_tail_read T J.value (r/8) (b/4) h₀ small
    (angularTail k (G.kinetic.compLp (Cr.column []))) (Γ.twoHoleGaugedAngularTail hn c R ζ k) gate tail
  have symb : g = Γ.twoHoleGateRep η hη c R Z ζ r_obs p q δ a := by
    unfold g
    rw [scale]
    simpa only [Nat.cast_zero, zero_div, add_zero] using
      Γ.physical_output_symbol η hη c R Z ζ r_obs p q δ a
  filter_upwards [same] with x hx ox
  filter_upwards [hx ox] with y hy oy
  refine (hy oy).trans ?_
  unfold T
  rw [symb, ← Γ.twoHoleDepthMask_comp_weight η hη c R Z ζ r_obs p q δ a,
    ContinuousLinearMap.comp_apply]

end ThermalCrystals.Ground.GroundCell
