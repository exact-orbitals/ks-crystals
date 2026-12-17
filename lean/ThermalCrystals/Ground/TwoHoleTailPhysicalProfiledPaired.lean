import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedProfiles
import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundPaired

/-! Instantiate the ground payment with the selected profile. The
same fine form works for all weights. The chart, moment and field
hypotheses come from the selected cells, and the two charge caps
use the actual site charges. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep
open private retainedColumns from ThermalCrystals.Ground.TwoHoleTailPhysicalGroundPaired

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
attribute [local irreducible] graph supported embed conormalEvaluation

set_option maxHeartbeats 1000000 in
/-- The selected profile with weighted root and first-quotient sections
retained for every regularizer, on the selected chart. -/
def PhysicalRetainedSections {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs qmax δg : ℝ) {top : ℕ} (P : PhysicalPairProfile top)
    (j₀ m₀ : ℕ) (ε E₀ E₁ Csecond : ℝ) (L : ℕ) : Prop :=
    let b := P.b
    let hb := P.hb
    let r := P.r
    let D := P.D
    let hD := P.hD
    let C := P.Cf
    let δ := ((8*δg)/(2:ℝ)^top)/16
    let p₀ := P.scales
    let e := P.cut
    ∀ l ≥ L, ∀ (hl : 1 ≤ l),
      let S := Λ.supercell l hl
      let n := M.q*l^3-2
      let X := greenProjection S c
      let Y := greenProjection S R
      let Z := twoHoleSiteCharge M l hl X
      let ζ := twoHoleSiteCharge M l hl Y
      ∃ inner : FieldTagLadder S 0 c R (3*b/4) (7*b/8) P.A,
        (∀ x y, |(inner.cut 0).χ (x+c) * (inner.cut 0).η (y+R)| ≤ 1) ∧
      ∀ (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
        (green : GreenLocalRepresentative S Γ.cell.green),
      let hN := (Nat.sub_add_cancel hn).symm
      ∃ Q : Γ.NormingExteriorForm hN green X Y (δ/(l:ℝ)) C,
      ∀ p q : ℝ, 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
      let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
      let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
      ∀ Ncol : ℕ, j₀ < Ncol →
      let E := conormalEvaluation Q (2*D)
      let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
      let J := fun j => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) p₀.pos j
      let W := twoHoleColumnMult S (Γ.twoHoleWeightRep η hη c R Z ζ r_obs (-p) (-(q+1/2)))
      let u := Γ.conormalGroundJet hn c R (inner.cut 0) (twoHoleSmoothMask S n X Y (δ/(l:ℝ))) ζ
      ∃ w : GraphColumn E (mYb b),
        (∀ᵐ x ∂μ, (lpValue (B:=ColumnSpace' S n) (graphColumnValue E (mYb b) w x) =ᵐ[μ] fun y => u.value (x,y)) ∧
          ∀ j, lpValue (B:=ColumnSpace' S n) (graphColumnDy E (mYb b) w j x) =ᵐ[μ] fun y => u.dy j (x,y)) ∧
        ∃ outer : ℕ → ConormalInteriorStep G,
          (∀ j, (outer j).PhysicalReadout (conormalFixedGate Q hD (mYb b) hb j)
            (ball 0 (conormalFixedRadius r j)) (conormalFixedXCut r j) Z ζ C
            (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))) ∧
          (outer Ncol).Row ((List.range Ncol).foldl (fun v j => (outer j).crop v) w) ∧
          ∃ Cr : PhysicalChartColumns (ipF := physicalGraphIP E (mYb b)) G.kinetic Ncol,
            retainedColumns (ipF := physicalGraphIP E (mYb b)) G Cr [] = (List.range Ncol).foldl (fun v j => (outer j).crop v) w ∧
            PhysicalLowerSections (ipF := physicalGraphIP E (mYb b)) G (J 1) (p₀.χ 1)
              (retainedColumns (ipF := physicalGraphIP E (mYb b)) G Cr)
              (graphShift E (mYb b) e.η e.sm e.cp e.off) p₀.step j₀ m₀ ε E₀ E₁ ∧
            (‖W‖ ≤ 1 ∧
              PhysicalLowerSections (ipF := physicalGraphIP E (mYb b)) G (J 0) (p₀.χ 0)
                (retainedColumns (ipF := physicalGraphIP E (mYb b)) G Cr)
                (graphShift E (mYb b) e.η e.sm e.cp e.off) p₀.step j₀ m₀ ε E₀ E₁) ∧
            ∀ word : List ConormalGenerator, word.length ≤ j₀ → ∀ axis : Fin 3,
              PhysicalPairedSections (ipF := physicalGraphIP E (mYb b)) G J p₀.χ
                (W.compLpL 2 μ) (retainedColumns (ipF := physicalGraphIP E (mYb b)) G Cr word) axis
                  (cutMul e.η e.sm e.cp) p₀.step m₀ ε E₁ Csecond

/-- Apply to the cells returned by physical_paired_profiles at the
chosen output depth. No derivative estimate is an input. -/
theorem physical_profiled_retained {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs qmax δg : ℝ) (hδg : 0 < δg)
    (j₀ m₀ N K₂ : ℕ) {ε : ℝ} (hε : 0 < ε) (he : ε < 1/4)
    (hK₂ : m₀+2+j₀ ≤ K₂) (depth : conormalDepth j₀ m₀ ≤ N) :
    let Ny := N+1+conormalDepth j₀ m₀
    let top := 2*(Ny+1+conormalDepth j₀ m₀)+4
    ∀ P : PhysicalPairProfile top, PhysicalPairCells M c R η hη r_obs qmax δg P →
    ∃ L ≥ P.L, ∃ E₀ ≥ (0:ℝ), ∃ E₁ ≥ (0:ℝ), ∃ Csecond ≥ (0:ℝ),
      PhysicalRetainedSections M c R η hη r_obs qmax δg P j₀ m₀ ε E₀ E₁ Csecond L := by
  intro Ny top P cells
  have charge : 0 ≤ (M.q:ℝ) := Nat.cast_nonneg _
  have cap : 0 ≤ P.Cf+(M.q:ℝ)^2/2 := add_nonneg P.hf (by positivity)
  have retained := physical_ground_paired_retained M η hη r_obs qmax δg hδg j₀ m₀ N K₂ hε he hK₂
      charge charge cap P.hb P.hr P.rb P.hD P.hK P.hB depth P.ht P.tr P.small P.hs.le
      P.sb P.hm 1 P.scales P.room P.cut
  refine retained.elim fun L at₀ => at₀.elim fun E₀ at₁ => at₁.2.elim fun E₁ at₂ =>
    at₂.2.elim fun Csecond at₃ => ?_
  have paid := at₃.2
  refine ⟨max P.L L, le_max_left _ _, E₀, at₁.1, E₁, at₂.1, Csecond, at₃.1, ?_⟩
  unfold PhysicalRetainedSections
  intro b hb r D hD C δ p₀ e l large hl S n X Y Z ζ
  have cell := cells l ((le_max_left _ _).trans large) hl
  refine cell.elim fun inner picked => ?_
  refine ⟨inner, picked.1, ?_⟩
  intro Γ hn green hN
  refine (picked.2 Γ hn hN green).elim fun Q atQ => atQ.2.1.elim fun F => ?_
  have charges := physical_joint_charges M l hl X Y C
  refine ⟨Q, ?_⟩
  intro p q hp hp₂ hq hqm d sg Ncol legal
  exact paid l ((le_max_right _ _).trans large) hl Γ hn c R p q hp hp₂ hq hqm
    Q atQ.1 F atQ.2.2.1 P.ba P.hf charges.2.1 charges.2.2.1 charges.2.2.2.1 charges.2.2.2.2
    inner 0 picked.1 (atQ.2.2.2 p q hp hp₂ hq hqm) Ncol legal

end ThermalCrystals.Ground.GroundCell
