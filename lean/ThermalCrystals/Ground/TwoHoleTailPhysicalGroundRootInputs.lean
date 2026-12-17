import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeSelect
import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundBase

/-! The native and common-core root inputs on the actual dyadic gates. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' S nₛ
local notation "μ" => (volume : Measure Phys)

attribute [local irreducible] graph supported embed conormalEvaluation

/-- Join the two arguments at the witness type, before the chart and its
outer steps are exposed. The payment consumes the selected family as is. -/
private theorem pay_selected_root {W : Type} {read family paid : W → Prop}
    {lo hi moment : Prop}
    (attach : lo → hi → moment → (∃ w, read w ∧ family w) →
      ∃ w, read w ∧ paid w ∧ family w)
    (selection : ∃ w, read w ∧ family w) :
    lo → hi → moment → ∃ w, read w ∧ paid w ∧ family w :=
  fun h₁ h₂ h₃ => attach h₁ h₂ h₃ selection

set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
/-- The literal root conclusion at the width of a single exterior form.
The same cut and gate family occur in the jet, the moment and the paid row. -/
abbrev PhysicalRootInputsAtWidth (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    {c R : Phys} {b C D : ℝ} (width δg : ℝ) (Ncol top : ℕ) (r : ℝ)
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : N = nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R)
      width C)
    (hD : 1 ≤ D) (hb : 0 < b) (cut : FieldTagCutoffs S)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs p q : ℝ)
    (χ : ℕ → ℝ → ℝ) (t s Cm Cc ζmax : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) : Prop :=
    let X := greenProjection S c
    let Y := greenProjection S R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let g := fun j : ℕ => Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J := fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
      (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
    let u := Γ.conormalGroundJet hn c R cut
      (twoHoleSmoothMask S nₛ X Y width) ζ
    0 ≤ ζ → ζ ≤ ζmax →
    (∀ j ≤ top, ∫⁻ z in closedBall (0:Phys) t ×ˢ ball (0:Phys) s,
      ‖twoHoleColumnMult S (g j) (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ∂(Measure.prod μ μ) ≤ ENNReal.ofReal Cm) →
    ∃ w : GraphColumn E (mYb b),
      (∀ᵐ x ∂μ, (lpValue (B:=Kₛ) (graphColumnValue E (mYb b) w x) =ᵐ[μ] fun y => u.value (x,y)) ∧
        ∀ j, lpValue (B:=Kₛ) (graphColumnDy E (mYb b) w j x) =ᵐ[μ] fun y => u.dy j (x,y)) ∧
      PhysicalBasePads (ipF := physicalGraphIP E (mYb b)) G J χ top w ((Cc * Real.exp (ζmax*s))^2 * Cm) ∧
      ∃ outer : ℕ → ConormalInteriorStep G,
        (∀ j, (outer j).PhysicalReadout (conormalFixedGate Q hD (mYb b) hb j)
          (ball 0 (conormalFixedRadius r j)) (conormalFixedXCut r j) Z ζ C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))) ∧
        (outer Ncol).Row ((List.range Ncol).foldl (fun v j => (outer j).crop v) w) ∧
        PhysicalSelectedRoot (ipF := physicalGraphIP E (mYb b)) G J χ Ncol top (r/8) Z ζ C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))
          outer w

set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
/-- Fix the undivided scale δ before selecting the graph witness. Only the
two plateau inequalities and positivity are used at this boundary. -/
private theorem physical_ground_inputs_at_width (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    {c R : Phys} {b r δg C D : ℝ} {K B : ℕ → ℝ} (hδg : 0 < δg) (Ncol top : ℕ) (δ : ℝ)
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : N = nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R)
      (δ/(l:ℝ)) C)
    (hD : 1 ≤ D) (charts : HasPhysicalConormalCharts Q b r D hD K B)
    (hb : 0 < b) (hr : 0 < r) (rb : r ≤ b/2) (hC : 0 ≤ C)
    (hK : ∀ j, 0 ≤ K j) (hB : ∀ j, 0 ≤ B j)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs p q : ℝ)
    {χ : ℕ → ℝ → ℝ} {t c₀ h₀ s Cm Cc ζmax : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (ht : 0 < t) (small : t < r/8) (hh₀ : 0 < h₀)
    (hs : 0 ≤ s) (sb : s ≤ b/4) (room : (2*(top:ℝ)+2)*h₀ ≤ s)
    (hcut : ∀ x y, |(inner.cut i).χ (x+c) * (inner.cut i).η (y+R)| ≤ Cc) (hCm : 0 ≤ Cm)
    (bounds : 0 < δ ∧ 0 < δ/(l:ℝ) ∧ ∀ j ≤ top,
      4 * (δ/(l:ℝ)) ≤ 2 * ((8*δg)/(2:ℝ)^j/(l:ℝ)) ∧
      4 * (2*(2*(2*(δ/(l:ℝ))))) ≤ 2 * ((8*δg)/(2:ℝ)^j/(l:ℝ))) :
    PhysicalRootInputsAtWidth (c := c) (R := R) Γ hn (δ/(l:ℝ)) δg Ncol top r Q hD hb
      (inner.cut i) η hη r_obs p q χ t s Cm Cc ζmax hh₀ := by
  have hw := bounds.2.1
  have fine := bounds.2.2
  have htwo : (0:ℝ) < 2 := by norm_num
  have hw₈ := mul_pos htwo (mul_pos htwo (mul_pos htwo hw))
  let X := greenProjection S c
  let Y := greenProjection S R
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  let g := fun j : ℕ => Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
  let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
  let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
  have selected := Γ.physical_select_native_family (c := c) (R := R) (δ := δ)
    hn Q hD charts bounds.1 hb hr rb hC hK hB inner i
    Ncol top g d sg (rootRadialCut h₀) (fun j => (radial_pad_smooth hh₀ j).1)
    (fun j => (radial_pad_smooth hh₀ j).2) (physical_radial_root_support hh₀ (room.trans sb))
    (fun j hj => Γ.twoHoleGateRep_keep η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg hδg j hw (fine j hj).1)
    (fun j hj => Γ.twoHoleGateRep_keep η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg hδg j
      hw₈ (fine j hj).2) cuts ht small
  have attach := Γ.physical_ground_root_inputs_of_selection
    (c := c) (R := R) (width := δ/(l:ℝ)) (ζmax := ζmax) hn hδg Ncol top r Q hD hb hw
    (fine top le_rfl).1 (inner.cut i) η hη r_obs p q cuts hh₀ hs room hcut hCm
  have result := pay_selected_root attach selected
  exact result

set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
theorem physical_ground_root_inputs (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    {c R : Phys} {b r δg C D : ℝ} {K B : ℕ → ℝ} (hδg : 0 < δg) (Ncol top : ℕ)
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : N = nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R)
      ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (charts : HasPhysicalConormalCharts Q b r D hD K B)
    (hb : 0 < b) (hr : 0 < r) (rb : r ≤ b/2) (hC : 0 ≤ C)
    (hK : ∀ j, 0 ≤ K j) (hB : ∀ j, 0 ≤ B j)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1))
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs p q : ℝ)
    {χ : ℕ → ℝ → ℝ} {t c₀ h₀ s Cm Cc ζmax : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (ht : 0 < t) (small : t < r/8) (hh₀ : 0 < h₀)
    (hs : 0 ≤ s) (sb : s ≤ b/4) (room : (2*(top:ℝ)+2)*h₀ ≤ s)
    (hcut : ∀ x y, |(inner.cut i).χ (x+c) * (inner.cut i).η (y+R)| ≤ Cc) (hCm : 0 ≤ Cm) :
    PhysicalRootInputsAtWidth (c := c) (R := R) Γ hn ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) δg Ncol top r
      Q hD hb (inner.cut i) η hη r_obs p q χ t s Cm Cc ζmax hh₀ := by
  have result := physical_ground_inputs_at_width (c := c) (R := R) (ζmax := ζmax)
    Γ hn hδg Ncol top (((8*δg)/(2:ℝ)^top)/16) Q hD charts hb hr rb hC hK hB inner i
    η hη r_obs p q cuts ht small hh₀ hs sb room hcut hCm (physical_root_width hδg top hl)
  exact result

end ThermalCrystals.Ground.GroundCell
