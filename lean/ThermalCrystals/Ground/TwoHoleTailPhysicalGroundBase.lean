import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectRoot
import ThermalCrystals.Ground.TwoHoleTailPhysicalFixedRoot
import ThermalCrystals.Ground.TwoHoleTailRootRow
import ThermalCrystals.Ground.TwoHoleTailPhysicalStep
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs

/-! Base payment on the selected physical column. The fixed outer tower
and its unused row are carried through the estimate unchanged. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

theorem physical_native_kinetic_read {Q K : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    (w : GraphColumn E mY) (u : Phys × Phys → K)
    (read : ∀ᵐ x ∂μ, lpValue (B:=K) (graphColumnValue E mY w x) =ᵐ[μ] fun y => u (x,y)) :
    ∀ᵐ x ∂μ, ⇑(graphColumnKinetic E inj mY w x) =ᵐ[μ] fun y => u (x,y) := by
  filter_upwards [graphColumnKinetic_ae E inj mY w, read] with x hx hy
  change graphColumnKinetic E inj mY w x = graphColumnValue E mY w x at hx
  rw [hx]
  exact hy

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => (M.q*l^3-2)
local notation "Kₛ" => ColumnSpace' S nₛ
local notation "μ" => (volume : Measure Phys)

/-- Attach the wider base payment to the given selection without choosing
a second native witness or opening the outer family. -/
theorem physical_ground_root_inputs_of_selection (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    {c R : Phys} {b width δg C D : ℝ} (hδg : 0 < δg) (Ncol top : ℕ) (r : ℝ)
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : N = nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R)
      width C)
    (hD : 1 ≤ D) (hb : 0 < b) (hw : 0 < width)
    (fine : 4 * width ≤ 2 * ((8*δg)/(2:ℝ)^top/(l:ℝ))) (cut : FieldTagCutoffs S)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs p q : ℝ)
    {χ : ℕ → ℝ → ℝ} {t c₀ h₀ s Cm Cc ζmax : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (hh₀ : 0 < h₀) (hs : 0 ≤ s) (room : (2*(top:ℝ)+2)*h₀ ≤ s)
    (hcut : ∀ x y, |cut.χ (x+c) * cut.η (y+R)| ≤ Cc) (hCm : 0 ≤ Cm) :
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
    let u := Γ.conormalGroundJet hn c R cut (twoHoleSmoothMask S nₛ X Y width) ζ
    let read := fun w : GraphColumn E (mYb b) =>
      (∀ᵐ x ∂μ, (lpValue (B:=Kₛ) (graphColumnValue E (mYb b) w x) =ᵐ[μ] fun y => u.value (x,y)) ∧
        ∀ j, lpValue (B:=Kₛ) (graphColumnDy E (mYb b) w j x) =ᵐ[μ] fun y => u.dy j (x,y))
    let family := fun w : GraphColumn E (mYb b) =>
      ∃ outer : ℕ → ConormalInteriorStep G,
        (∀ j, (outer j).PhysicalReadout (conormalFixedGate Q hD (mYb b) hb j)
          (ball 0 (conormalFixedRadius r j)) (conormalFixedXCut r j) Z ζ C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))) ∧
        (outer Ncol).Row ((List.range Ncol).foldl (fun v j => (outer j).crop v) w) ∧
        PhysicalSelectedRoot (ipF := physicalGraphIP E (mYb b)) G J χ Ncol top (r/8) Z ζ C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))
          outer w
    0 ≤ ζ → ζ ≤ ζmax →
    (∀ j ≤ top, ∫⁻ z in closedBall (0:Phys) t ×ˢ ball (0:Phys) s,
      ‖twoHoleColumnMult S (g j) (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ∂(Measure.prod μ μ) ≤ ENNReal.ofReal Cm) →
    (∃ w : GraphColumn E (mYb b), read w ∧ family w) →
    ∃ w : GraphColumn E (mYb b), read w ∧
      PhysicalBasePads (ipF := physicalGraphIP E (mYb b)) G J χ top w ((Cc * Real.exp (ζmax*s))^2 * Cm) ∧
      family w := by
  intro X Y Z ζ g d sg E G J u read family hζ hζm moment selected
  let w : GraphColumn E (mYb b) := selected.choose
  have data : read w ∧ family w := selected.choose_spec
  have readK := physical_native_kinetic_read (Q := Q.Carrier) (K := Kₛ)
    E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) (mYb b) w u.value
    (data.1.mono fun _ h => h.1)
  have unit (j : ℕ) (_hj : j ≤ top) (a : ℝ) : |χ j a| ≤ 1 :=
    (abs_of_nonneg (cuts.pos j a)).le.trans (cuts.unit j a)
  have vanish (j : ℕ) (hj : j ≤ top) (a : ℝ) (ha : a > t) : χ j a = 0 :=
    cuts.vanish j a ((cuts.inside j hj).trans ha)
  have paid := physical_wider_root_base (b := b) (r := t) (top := top)
    Q hD w hn cut η hη Z ζ r_obs p q δg hδg hw hζ hζm readK fine hh₀ hs room
    hcut χ unit vanish hCm moment
  exact ⟨w, data.1, paid, data.2⟩

end ThermalCrystals.Ground.GroundCell
