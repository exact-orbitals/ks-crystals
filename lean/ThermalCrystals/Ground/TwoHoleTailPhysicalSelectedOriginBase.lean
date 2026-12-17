import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundYData
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedRows

open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.ColumnEngine
open TransverseDomain
local notation "μ" => (volume : Measure Phys)

end ThermalCrystals.Ground.ColumnEngine

/-! Select the root and the physical tower once, before either
displacement. The two pad constructors use the very same outer row.
Only the first pad spends the extra first-order reserve. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep ConormalChartColumns

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private abbrev selectedWide {F Q H : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F Q H 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol) :=
  PhysicalOutputRungs G J χ Cr.column

private theorem selected_rungs {N d top : ℕ}
    (budget : top = 2*((N+1+d+1)+d)+4) :
    4 ≤ top ∧ 2*(N+1+d)+4+1 ≤ top ∧ 2*N+4+1 ≤ top := by omega

private theorem selected_width {top : ℕ} (big : 4 ≤ top) {b h₀ : ℝ}
    (hh₀ : 0 < h₀) (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) : h₀ ≤ b/32 := by
  have four : (4:ℝ) ≤ (top:ℝ) := by exact_mod_cast big
  linarith only [hh₀, room, mul_le_mul_of_nonneg_right four hh₀.le]

private theorem selected_reverse {b h₀ : ℝ} {η : Phys → ℝ}
    (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0) (width : h₀ ≤ b/32)
    (h : Phys) (hh : ‖h‖ < h₀) : ∀ y ∉ ball (0:Phys) b, η (y-h) = 0 := by
  intro y hy
  apply inner
  intro small
  have bound := norm_add_le (y-h) h
  rw [sub_add_cancel] at bound
  exact hy (mem_ball_zero_iff.mpr
    (by linarith only [bound, mem_ball_zero_iff.mp small, hh, width]))

private theorem selected_half {b : ℝ} {η : Phys → ℝ} (hb : 0 < b)
    (flat : EqOn η (fun _ => 1) (closedBall (0:Phys) (15*b/16))) :
    EqOn η (fun _ => 1) (ball (0:Phys) (b/2)) := by
  have le : b/2 ≤ 15*b/16 := by linarith only [hb]
  intro y hy
  exact flat (mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hy).le.trans le))

private theorem selected_margin {b h₀ : ℝ} (width : h₀ ≤ b/32)
    {h : Phys} (hh : ‖h‖ < h₀) : 31*b/32 + ‖h‖ ≤ b := by
  linarith only [width, hh]

/-- Attach further conclusions on the selected rows without reopening
the two existentials in a concrete graph and gate family. -/
private theorem selected_attach {A B : Type} {crop origin wide : A → Prop} {rows : A → B → Prop}
    (selected : ∃ (x : A) (y : B), crop x ∧ rows x y ∧ origin x ∧ wide x)
    {P : A → B → Prop} (read : ∀ x y, rows x y → origin x → P x y) :
    ∃ (x : A) (y : B), crop x ∧ rows x y ∧ wide x ∧ P x y := by
  obtain ⟨x, y, kept, steps, unused, paid⟩ := selected
  exact ⟨x, y, kept, steps, paid, read x y steps unused⟩

/-- On one fixed family, apply the single-axis producer at its own last
rung. Neither the second displacement nor its form occurs here. -/
private theorem selected_first_on_rows {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ) (hδg : 0 < δg)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (Z ζ r_obs p q : ℝ)
    {ζmax A : ℝ} (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax) (hA : 0 ≤ A)
    (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (hη : ∀ y, |η y| ≤ 1)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (width : h₀ ≤ b/32) {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ}
    (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (ht : 0 < t) (t1 : t ≤ 1) (rb : r ≤ b/2) (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    {K L : ℕ → ℝ} (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i)
    (charts : HasPhysicalConormalCharts Q b r D hD K L)
    {a : ℝ} (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (K₂ Ncol last : ℕ) (hk : 1 ≤ K₂) (spare : last+1 ≤ top)
    {Zmax κmax cS A₀ : ℝ} (hZ : Z ≤ Zmax) (hκ : C+ζ^2/2 ≤ κmax)
    (hA₀ : 0 ≤ A₀)
    (cut : ∀ j ≤ top, ∀ y, |rootRadialCut h₀ j y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|)
    (partialCut : ∀ j ≤ top, ∀ i y, |cutoffPartial (rootRadialCut h₀ j) i y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|) :
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let g := fun k : ℕ => Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := fun h k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    let Cy := |2*D| * conormalJetCap K (K₂+1)
    let Md := physicalDriftCost ζmax 1 A
    let B := max ((A₀*cS)^2) (A₀^2)
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    (∀ j ≤ top, ∀ z, (∑ i, ∑ k, ((d j).d i k z)^2) ≤ cS^2 * (g (j+1) z)^2) →
    ∀ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G)
      (outer : ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ip) G Cr)) →
      outer.PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      outer.Row (physicalShiftRoot (ipF := ip) G Cr) →
      ∀ (h : Phys) (cₛ : ℝ), ‖h‖ < h₀ → |cₛ| * ‖h‖ ≤ 1 →
      let Cq := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
      PhysicalYPadReadout (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        G Cr Cq J (J₂ h) χ K₂ last Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀ := by
  intro E inj G g d sg J J₂ C₁ C₂ Cy Md B act dsum Cr s outer rows read origin
  intro h cₛ hh hs
  have oh := selected_reverse (η := η) inner width h hh
  have margin : 31*b/32 + ‖h‖ ≤ b := selected_margin (h := h) width hh
  have atRung := Γ.physical_ground_y_data c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    hζ hζm hA bound η sm cp hη off flat h hh oh hs
    cuts tr ht t1 rb inner margin nnK nnL charts F field mat ba
    K₂ Ncol last hk spare hZ hκ hA₀ cut partialCut (cS := cS)
  have atColumn := atRung dsum Cr s outer
  have paid := atColumn rows read origin
  exact paid

/-- Convert the selected rows to the public root and section projections
on the abstract chart. The remaining conclusion depends on this very
column and tower, with no second selection. -/
private theorem selected_on_chart {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 (volume : Measure Phys)) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    {Ncol j₀ m₀ N top : ℕ} {ε r Z ζ C E : ℝ} (act : Phys → Q → Q → ℂ)
    (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 (volume : Measure Phys))
    (family : PhysicalWiderFamily G J χ Ncol j₀ m₀ N ε r Z ζ C act outer u E)
    (unused : (outer Ncol).Row ((List.range Ncol).foldl (fun v i => (outer i).crop v) u))
    (room : top ≤ 2*(N + conormalDepth j₀ m₀)+4) :
    ∀ P : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol → (ℕ → ConormalInteriorStep G) → Prop,
    (∀ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ipF) G Cr)) →
      (outer Ncol).Row (physicalShiftRoot (ipF := ipF) G Cr) → P Cr s) →
    ∃ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      physicalShiftRoot (ipF := ipF) G Cr = (List.range Ncol).foldl (fun v i => (outer i).crop v) u ∧
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ipF) G Cr)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → selectedWide (ipF := ipF) G J χ Cr j₀ m₀ N ε δ E) ∧ P Cr s := by
  intro P attach
  have chosen := physical_selected_rows (Ncol := Ncol) (j₀ := j₀) (m₀ := m₀)
    (N := N) (top := top) G J χ act outer u family unused room
  exact selected_attach (P := P) chosen attach

private theorem selected_axis_at_budget {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ) (hδg : 0 < δg)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (Z ζ r_obs p q : ℝ)
    {ζmax A : ℝ} (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax) (hA : 0 ≤ A)
    (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (hη : ∀ y, |η y| ≤ 1)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (closedBall (0:Phys) (15*b/16)))
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ}
    (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (ht : 0 < t) (t1 : t ≤ 1) (rb : r ≤ b/2) (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    {K L : ℕ → ℝ} (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i)
    (charts : HasPhysicalConormalCharts Q b r D hD K L)
    {a : ℝ} (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (K₂ Ncol j₀ m₀ N : ℕ) (hK : 1 ≤ K₂)
    {Zmax κmax cS A₀ : ℝ} (hZ : Z ≤ Zmax) (hκ : C+ζ^2/2 ≤ κmax)
    (hA₀ : 0 ≤ A₀)
    (cut : ∀ j ≤ top, ∀ y, |rootRadialCut h₀ j y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|)
    (partialCut : ∀ j ≤ top, ∀ i y, |cutoffPartial (rootRadialCut h₀ j) i y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|) :
    let Ny := N+1 + conormalDepth j₀ m₀
    ∀ budget : top = 2*((Ny+1) + conormalDepth j₀ m₀)+4,
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let g := fun k : ℕ => Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := fun h k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    let Cy := |2*D| * conormalJetCap K (K₂+1)
    let Md := physicalDriftCost ζmax 1 A
    let B := max ((A₀*cS)^2) (A₀^2)
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    (∀ j ≤ top, ∀ z, (∑ i, ∑ k, ((d j).d i k z)^2) ≤ cS^2 * (g (j+1) z)^2) →
    ∀ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G)
      (outer : ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ip) G Cr)) →
      outer.PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      outer.Row (physicalShiftRoot (ipF := ip) G Cr) →
      ∀ (h : Phys) (cₛ : ℝ), ‖h‖ < h₀ → |cₛ| * ‖h‖ ≤ 1 →
      let Cq := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
      PhysicalYPadReadout (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        G Cr Cq J (J₂ h) χ K₂ (2*Ny+4) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀ := by
  intro Ny budget
  have half : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)) := selected_half (η := η) hb flat
  have rungBounds := selected_rungs (N := N) (d := conormalDepth j₀ m₀) (top := top) budget
  have big : 4 ≤ top := rungBounds.1
  have one : 2*Ny+4+1 ≤ top := rungBounds.2.1
  have width : h₀ ≤ b/32 := selected_width (top := top) (b := b) (h₀ := h₀) big hh₀ room
  exact selected_first_on_rows Γ c R top hδg Q hD hb hr hh₀ room ηs hηs Z ζ r_obs p q
    hζ hζm hA bound η sm cp hη off half width
    cuts tr ht t1 rb inner nnK nnL charts F field mat ba
    K₂ Ncol (2*Ny+4) hK one hZ hκ hA₀ cut partialCut (cS := cS)

private def selected_first_signature {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {hN : M.q*l^3 = (M.q*l^3-2)+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    (c R : Phys) {C D b r δg h₀ : ℝ} (top : ℕ) (hδg : 0 < δg)
    (Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) ((((8*δg)/(2:ℝ)^top)/16)/(l:ℝ)) C)
    (hD : 1 ≤ D) (hb : 0 < b) (hr : 0 < r) (hh₀ : 0 < h₀)
    (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (ηs : NeutralSmear) {ρ : ℝ} (hηs : GreenSmear ρ ηs.profile) (Z ζ r_obs p q : ℝ)
    {ζmax A : ℝ} (hζ : 0 ≤ ζ) (hζm : ζ ≤ ζmax) (hA : 0 ≤ A)
    (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (hη : ∀ y, |η y| ≤ 1)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (closedBall (0:Phys) (15*b/16)))
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ}
    (cuts : PhysicalRootCutoffs top t c₀ χ) (tr : t ≤ r/8)
    (ht : 0 < t) (t1 : t ≤ 1) (rb : r ≤ b/2) (inner : ∀ y ∉ ball (0:Phys) (31*b/32), η y = 0)
    {K L : ℕ → ℝ} (nnK : ∀ i, 0 ≤ K i) (nnL : ∀ i, 0 ≤ L i)
    (charts : HasPhysicalConormalCharts Q b r D hD K L)
    {a : ℝ} (F : PhysicalSecondTagFields Q a D K) (field : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (K₂ Ncol j₀ m₀ N : ℕ) (hK : 1 ≤ K₂)
    {Zmax κmax cS A₀ : ℝ} (hZ : Z ≤ Zmax) (hκ : C+ζ^2/2 ≤ κmax)
    (hA₀ : 0 ≤ A₀)
    (cut : ∀ j ≤ top, ∀ y, |rootRadialCut h₀ j y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|)
    (partialCut : ∀ j ≤ top, ∀ i y, |cutoffPartial (rootRadialCut h₀ j) i y| ≤ A₀ * |rootRadialCut h₀ (j+1) y|) : Prop :=
    let Ny := N+1 + conormalDepth j₀ m₀
    ∀ budget : top = 2*((Ny+1) + conormalDepth j₀ m₀)+4,
    let E := conormalEvaluation Q (2*D)
    let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let g := fun k : ℕ => Γ.twoHoleGateRep ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let d := fun k : ℕ => Γ.twoHoleGateFirst ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let sg := fun k : ℕ => Γ.twoHoleGateRep_perm ηs hηs c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
    let J := fun k => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k
    let J₂ := fun h k => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b) (d k) (sg k) hh₀ k h
    let C₁ := (2*D)*(2*conormalJetCap K K₂ + conormalJetCap L K₂)
    let C₂ := (2*D)*conormalJetCap L K₂
    let Cy := |2*D| * conormalJetCap K (K₂+1)
    let Cy₂ := |2*D| * conormalJetCap K (K₂+2)
    let Md := physicalDriftCost ζmax 1 A
    let B := max ((A₀*cS)^2) (A₀^2)
    let act := fun x (p q : supported Q.Carrier (mYb b)) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) :=
      instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
        (embed E (mYb b))
    (∀ j ≤ top, ∀ z, (∑ i, ∑ k, ((d j).d i k z)^2) ≤ cS^2 * (g (j+1) z)^2) →
    ∀ (outer : ℕ → ConormalInteriorStep G) (w : GraphColumn E (mYb b)) (ε E₀ : ℝ),
      (outer Ncol).PhysicalReadout (conormalFixedGate Q hD (mYb b) hb Ncol)
        (ball 0 (conormalFixedRadius r Ncol)) (conormalFixedXCut r Ncol) Z ζ C act →
      (outer Ncol).Row ((List.range Ncol).foldl (fun v j => (outer j).crop v) w) →
      PhysicalWiderFamily (ipF := ip) G J χ Ncol j₀ m₀ (Ny+1) ε (r/8) Z ζ C act outer w E₀ →
      ∃ (Cr : PhysicalChartColumns (ipF := ip) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
        physicalShiftRoot (ipF := ip) G Cr = (List.range Ncol).foldl (fun v j => (outer j).crop v) w ∧
        (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 (r/8)) (s j).χ Z ζ C act ∧
          (s j).Row (physicalShiftRoot (ipF := ip) G Cr)) ∧
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 → selectedWide (ipF := ip) G J χ Cr j₀ m₀ (Ny+1) ε δ E₀) ∧
        (∀ (h : Phys) (cₛ : ℝ), ‖h‖ < h₀ → |cₛ| * ‖h‖ ≤ 1 →
          let Cq := physicalCutQuotient E inj (mYb b) η sm cp off h Cr cₛ
          PhysicalYPadReadout (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
            (Q := ↥(supported Q.Carrier (mYb b))) (K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2))
            G Cr Cq J (J₂ h) χ K₂ (2*Ny+4) Zmax ζmax κmax C₁ C₂ Cy Md (r/8) B c₀)

private theorem selected_consume_axis {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 (volume : Measure Phys)) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    {Ncol j₀ m₀ N top : ℕ} {r Z ζ C : ℝ} (act : Phys → Q → Q → ℂ)
    (room : top ≤ 2*(N + conormalDepth j₀ m₀)+4)
    {R : ConormalInteriorStep G → Prop}
    {P : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol → (ℕ → ConormalInteriorStep G) → Prop}
    (axis : ∀ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol)
        (s : ℕ → ConormalInteriorStep G) (z : ConormalInteriorStep G),
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ipF) G Cr)) →
      R z → z.Row (physicalShiftRoot (ipF := ipF) G Cr) → P Cr s) :
    ∀ (outer : ℕ → ConormalInteriorStep G) (u : Lp F 2 (volume : Measure Phys)) (ε E : ℝ),
      R (outer Ncol) →
      (outer Ncol).Row ((List.range Ncol).foldl (fun v i => (outer i).crop v) u) →
      PhysicalWiderFamily G J χ Ncol j₀ m₀ N ε r Z ζ C act outer u E →
    ∃ (Cr : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol) (s : ℕ → ConormalInteriorStep G),
      physicalShiftRoot (ipF := ipF) G Cr = (List.range Ncol).foldl (fun v i => (outer i).crop v) u ∧
      (∀ j ≤ top, (s j).PhysicalReadout (J j) (ball 0 r) (s j).χ Z ζ C act ∧
        (s j).Row (physicalShiftRoot (ipF := ipF) G Cr)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → selectedWide (ipF := ipF) G J χ Cr j₀ m₀ N ε δ E) ∧ P Cr s := by
  intro outer u ε E read unused family
  exact selected_on_chart (ipF := ipF) (Ncol := Ncol) (j₀ := j₀) (m₀ := m₀)
    (N := N) (top := top) G J χ act outer u family unused room P
    (fun Cr s rows origin => axis Cr s (outer Ncol) rows read origin)

/-- Reindex a single paid displacement on the selected column. The quotient
and both mask families must coincide. No witness is selected again. -/
private theorem selected_result_at_indices {F Q K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F Q (Lp K 2 (volume : Measure Phys)) 3) {Ncol : ℕ}
    (Cr Cq : PhysicalChartColumns (ipF := ipF) G.kinetic Ncol)
    (J J₂ : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (K₂ last : ℕ) (Zmax ζmax κmax C₁ C₂ Cy Md r B c₀ : ℝ)
    ⦃G' : AngularChartDomain F Q (Lp K 2 (volume : Measure Phys)) 3⦄
    ⦃Cr' Cq' : PhysicalChartColumns (ipF := ipF) G'.kinetic Ncol⦄
    ⦃J' J₂' : ℕ → G'.Mask⦄
    (paid : PhysicalYPadReadout (ipF := ipF) G' Cr' Cq' J' J₂' χ
      K₂ last Zmax ζmax κmax C₁ C₂ Cy Md r B c₀)
    (chart : G = G') (column : HEq Cr Cr') (quotient : HEq Cq Cq')
    (gates : HEq J J') (shifted : HEq J₂ J₂') :
    PhysicalYPadReadout (ipF := ipF) G Cr Cq J J₂ χ
      K₂ last Zmax ζmax κmax C₁ C₂ Cy Md r B c₀ := by
  subst G'
  have sameColumn : Cr = Cr' := eq_of_heq column
  have sameQuotient : Cq = Cq' := eq_of_heq quotient
  have sameGates : J = J' := eq_of_heq gates
  have sameShift : J₂ = J₂' := eq_of_heq shifted
  subst Cr'
  subst Cq'
  subst J'
  subst J₂'
  exact paid

end ThermalCrystals.Ground.GroundCell
