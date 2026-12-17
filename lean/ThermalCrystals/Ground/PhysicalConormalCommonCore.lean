import ThermalCrystals.Ground.PhysicalConormalGroundFinite
import ThermalCrystals.Ground.PhysicalConormalFixedTower
import ThermalCrystals.Ground.PhysicalConormalCoreReadout

/-! # All conormal orders on common physical two-tag and spectator cores -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain
variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "μ" => (volume : Measure Phys)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => N-2
local notation "Kₛ" => ColumnSpace' S nₛ
local notation "μ" => (volume : Measure Phys)

/-- The same true Γ chart admits an angular word graph at every finite order
on common primary and transverse balls of radii r/8 and b/4, with one fixed
eightfold exterior spectator gate. All three first-degree factors have their
original physical values. -/
theorem twoColumn_physical_conormal_on_common_core (Γ : GroundCell M l hl) (hn : 2≤N) {c R : Phys} {b r δ C D : ℝ} {K B : ℕ → ℝ}
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : N=nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R) (δ/(l:ℝ)) C)
    (hD : 1≤D) (charts : HasPhysicalConormalCharts Q b r D hD K B)
    (hd : 0<δ) (hb : 0<b) (hr : 0<r) (rb : r≤b/2) (hC : 0≤C) (hK : ∀ j, 0≤K j) (hB : ∀ j, 0≤B j)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1)) :
    let width := δ/(l:ℝ)
    let X := greenProjection S c
    let Y := greenProjection S R
    let mY := measurableSet_ball (x:=(0:Phys)) (ε:=b)
    let E := conormalEvaluation Q (2*D)
    let u := Γ.conormalGroundJet hn c R (inner.cut i) (twoHoleSmoothMask S nₛ X Y width) (twoHoleSiteCharge M l hl Y)
    PhysicalConormalGraphTower E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) mY (conormalFixedGate Q hD mY hb)
      u.value (fun j => ball 0 (conormalFixedRadius r j)) (fun j => conormalFixedXCut r j)
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) C
      (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)) := by
  intro width X Y mY E u
  have pos : 0<width := div_pos hd (by exact_mod_cast (show 0<l from hl))
  have spec := conormalFixedYCut_spec hb
  have bx (j : ℕ) : conormalFixedRadius r j≤3*b/4 := by
    have top : conormalFixedRadius r j≤r := (conormalFixedRadius_strict hr).antitone (Nat.zero_le j)
    linarith
  exact Γ.twoColumn_conormal_graphs_of_steps hn Q hD hd hb inner i
    (conormalFixedMask nₛ X Y width) (conormalFixedMaskFirst S nₛ X Y width) (conormalFixedMask_perm nₛ X Y width)
    (conormalFixedYCut b) (fun j => (spec j).1) (fun j => (spec j).2.1) _ _ bx (fun j => (spec j).2.2.1)
    (fun j => conormalFixedMask_original nₛ X Y pos j)
    (exists_conormal_fixed_steps Q hD charts pos hb hr (by linarith) hC hK hB mY (fun _ h => h))

end ThermalCrystals.Ground.GroundCell
