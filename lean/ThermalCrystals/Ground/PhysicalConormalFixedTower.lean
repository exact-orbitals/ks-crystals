import ThermalCrystals.Ground.PhysicalConormalTower
import ThermalCrystals.Ground.PhysicalConormalFixedMasks
import ThermalCrystals.Ground.PhysicalConormalFixedRadii

/-! # Native physical conormal steps on common positive cores -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep
open TransverseDomain
variable {F Q K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "H" => Lp K 2 (volume : Measure Phys)

omit [CompleteSpace F] [CompleteSpace Q] in
private theorem recut_readout_of_step {G : AngularChartDomain F Q H 3} (J : G.Mask)
    (R t a b : ℝ) (ha : 0<a) (ab : a<b) (bt : b<t) (χ : ℝ → ℝ) (Z ζ C : ℝ) (act : Phys → Q → Q → ℂ)
    (orig : ∃ s : ConormalInteriorStep G, s.vel.row=radialVelocity 0 ∧ s.J=J ∧ s.U=ball 0 R ∧ s.O=ball 0 t ∧ s.χ=χ ∧
      s.Z=Z ∧ s.ζ=ζ ∧ s.κ=C+ζ^2/2 ∧ s.σ=0 ∧ (∀ p, 0≤p → p≤t/2 → s.χ p=1) ∧
      (∀ x∈s.U, ∀ f h, s.F₀.val x f h=act x (G.spectator f) (G.spectator h))) :
    ∃ s : ConormalInteriorStep G, s.PhysicalReadout J (ball 0 R) (variableRadialCut a b) Z ζ C act := by
  obtain ⟨s,vel,gate,reg,inner,_,z,y,sh,_,_,form⟩ := orig
  have inside : closedBall (0:Phys) b ⊆ s.O := inner ▸ closedBall_subset_ball bt
  exact ⟨s.recut ha ab inside,gate,reg,rfl,vel,z,y,sh,form⟩

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C α D r b : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "S" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)

/-- The physical y and electron gate at depth j. All these gates fix the
same probe on the transverse ball of radius b/4 and the eightfold exterior mask. -/
def conormalFixedGate (hD : 1≤D) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (hb : 0<b) (j : ℕ) :
    (conormalTransverseChart Q (conormalAlpha_pos hD) mY).Mask :=
  let hs := conormalFixedYCut_spec hb j
  conormalGate Q (conormalAlpha_pos hD) mY (conormalFixedMaskFirst S n X Y δ j)
    (conormalFixedMask_perm n X Y δ j) (conormalFixedYCut b j) hs.1 hs.2.1

/-- One infinite choice of compatible finite-scale steps for the same original
Γ, frozen form and transverse space. Every pair has the full complex nesting
law and every depth retains its true radial, y and electron factors. -/
theorem exists_conormal_fixed_steps (hD : 1≤D) {K B : ℕ → ℝ} (charts : HasPhysicalConormalCharts Q b r D hD K B)
    (hδ : 0<δ) (hb : 0<b) (hr : 0<r) (rb : r≤b) (hC : 0≤C) (hK : ∀ j, 0≤K j) (hB : ∀ j, 0≤B j)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀⊆ball 0 b) :
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) mY
    let act := fun (x : Phys) (u v : supported Q.Carrier mY) =>
      (2*D) • ∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (x,y)
    ∃ s : ℕ → ConormalInteriorStep G, (∀ j, (s j).PhysicalReadout (conormalFixedGate Q hD mY hb j)
      (ball 0 (conormalFixedRadius r j)) (conormalFixedXCut r j)
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) C act) ∧
      ∀ i j, i<j → (s i).Nested (s j) := by
  classical
  intro G act
  let e := fun j => conormalFixedMaskFirst S n X Y δ j
  let sg := fun j => conormalFixedMask_perm n X Y δ j
  let η := conormalFixedYCut b
  have hs := conormalFixedYCut_spec hb
  have rr (j : ℕ) : conormalFixedRadius r j≤r := (conormalFixedRadius_strict hr).antitone (Nat.zero_le j)
  have each (j : ℕ) : ∃ s : ConormalInteriorStep G, s.PhysicalReadout (conormalFixedGate Q hD mY hb j)
      (ball 0 (conormalFixedRadius r j)) (conormalFixedXCut r j)
      (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) C act := by
    have sp := conormalFixedSpacing hr j
    have rc : HasPhysicalConormalCharts Q b (conormalFixedRadius r j) D hD K B := charts.shrink (rr j)
    let step := @HasPhysicalConormalCharts.interiorStep_with_velocity Λ M l n hl Γ hN gr X Y δ C b
      (conormalFixedRadius r j) D Q K B hD rc ((rr j).trans rb) hC hK hB (conormalFixedPadding r j)
      (sp.1.trans (sp.2.1.trans sp.2.2.1)) sp.2.2.2 Y₀ mY cap (conormalFixedMask n X Y δ j) (e j) (sg j) (η j) (hs j).1 (hs j).2.1
    exact ConormalInteriorStep.recut_readout_of_step (G:=G) (conormalFixedGate Q hD mY hb j)
      (conormalFixedRadius r j) (conormalFixedPadding r j) (conormalFixedRadius r (j+1)) (conormalFixedRim r j) sp.1 sp.2.1 sp.2.2.1
      (conormalRadialCut (conormalFixedPadding r j)) _ _ C act step
  choose s data using each
  refine ⟨s,data,?_⟩
  intro i j less
  have scalar (x : Phys) (hx : x∈(s j).U) : (s i).χ ‖x‖=1 := by
    rw [(data i).cutoff]
    rw [(data j).region] at hx
    exact conormalFixedXCut_nested hr less hx
  exact conormal_steps_nested Q (conormalAlpha_pos hD) mY (e i) (e j) (sg i) (sg j)
    (conormalFixedMask_nested n X Y hδ less) (η i) (η j) (hs i).1 (hs j).1
    (hs i).2.1 (hs j).2.1 (conormalFixedYCut_nested hb less) (s i) (s j) (data i).mask (data j).mask scalar (data j).action

end ThermalCrystals.Ground.GroundCell
