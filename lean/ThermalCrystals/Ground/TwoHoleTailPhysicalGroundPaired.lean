import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundEnergy
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedPads
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralCaps
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralPaired
import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralSlots
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairCut

/-! Same-cell second-order sections from the original ground moment.
Keep the ground readout and crop identity in the conclusion. The two
energy bounds and the step sequence precede the cell. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep
open private selected_reverse from ThermalCrystals.Ground.TwoHoleTailPhysicalSelectedOriginBase
open private shift_chart_separable from ThermalCrystals.Ground.TwoHoleTailPhysicalCutQuotient

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
attribute [local irreducible] graph supported embed conormalEvaluation

/-- Project the selected columns with the graph instance used to form the family. -/
private abbrev retainedColumns {F Q H : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F Q H 3) {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol) :=
  Cr.column

/-- Read the wider section before specializing the chart to the ground cell. -/
private theorem retained_wider_at {F Q H : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain F Q H 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol) (j₀ m₀ N : ℕ) (ε E₀ : ℝ)
    (wide : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalOutputRungs G J χ Cr.column j₀ m₀ N ε δ E₀) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → PhysicalWiderRoot G J χ Cr.column j₀ m₀ N ε δ E₀ := by
  intro δ hd h₁
  exact PhysicalOutputRungs.wider (G := G) (J := J) (χ := χ) (col := Cr.column) (wide δ hd h₁)

private theorem paired_reserve {N d Ny top : ℕ} (h : Ny = N+1+d)
    (budget : top = 2*(Ny+1+d)+4) :
    1 ≤ top ∧ 2*Ny+4+1 ≤ top ∧ 2*N+3 ≤ top := by omega

set_option maxHeartbeats 1000000 in
/-- The data of the input cell are the original moment, the interior
chart and its spectator fields and matrix. No first or second derivative
energy is assumed. The output identifies a local graph for each first
axis and one kinetic limit per ordered pair on every legal word. -/
theorem physical_ground_paired_retained {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs qmax δg : ℝ) (hδg : 0 < δg)
    (j₀ m₀ N K₂ : ℕ) {ε Zmax ζmax κmax b r D t s Cm : ℝ} {K B : ℕ → ℝ}
    (hε : 0 < ε) (he : ε < 1/4) (hK₂ : m₀+2+j₀ ≤ K₂)
    (hZmax : 0 ≤ Zmax) (hζmax : 0 ≤ ζmax) (hκmax : 0 ≤ κmax)
    (hb : 0 < b) (hr : 0 < r) (rb : r ≤ b/2) (hD : 1 ≤ D) (hK : ∀ j, 0 ≤ K j) (hB : ∀ j, 0 ≤ B j)
    (depth : conormalDepth j₀ m₀ ≤ N) (ht : 0 < t) (tr : t < r/8) (small : t ≤ 1)
    (hs : 0 ≤ s) (sb : s ≤ b/4) (hCm : 0 ≤ Cm) (Cc : ℝ) :
    let Ny := N+1+conormalDepth j₀ m₀
    let top := 2*(Ny+1+conormalDepth j₀ m₀)+4
    let δ := ((8*δg)/(2:ℝ)^top)/16
    ∀ (p₀ : PhysicalPairScales top b t), (2*(top:ℝ)+2)*p₀.h₀ ≤ s → ∀ e : PhysicalPairCut b,
    ∃ L : ℕ, ∃ E₀ ≥ (0:ℝ), ∃ E₁ ≥ (0:ℝ), ∃ Csecond ≥ (0:ℝ), ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q*l^3) (c R : Phys) (p q : ℝ), 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
      let S := Λ.supercell l hl
      let n := M.q*l^3-2
      let X := greenProjection S c
      let Y := greenProjection S R
      let Z := twoHoleSiteCharge M l hl X
      let ζ := twoHoleSiteCharge M l hl Y
      let g := fun j : ℕ => Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
      let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
      let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
      ∀ {green : GreenLocalRepresentative S Γ.cell.green} {hN : M.q*l^3 = n+2}
        {C : ℝ} (Q : Γ.NormingExteriorForm hN green X Y (δ/(l:ℝ)) C),
        HasPhysicalConormalCharts Q b r D hD K B →
        ∀ {a : ℝ}, PhysicalSecondTagFields Q a D K → JointPotentialMatrix Q b → b ≤ a →
        0 ≤ C → Z ≤ Zmax → 0 ≤ ζ → ζ ≤ ζmax → C+ζ^(2:ℕ)/2 ≤ κmax →
        ∀ {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1)),
        (∀ x y, |(inner.cut i).χ (x+c) * (inner.cut i).η (y+R)| ≤ Cc) →
        (∀ j ≤ top, ∫⁻ z in closedBall (0:Phys) t ×ˢ ball (0:Phys) s,
          ‖twoHoleColumnMult S (g j) (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ (2:ℕ) ∂(Measure.prod μ μ) ≤ ENNReal.ofReal Cm) →
        ∀ Ncol : ℕ, j₀ < Ncol →
        let E := conormalEvaluation Q (2*D)
        let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
        let J := fun j => conormalDriftRadialGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) p₀.pos j
        let W := twoHoleColumnMult S (Γ.twoHoleWeightRep η hη c R Z ζ r_obs (-p) (-(q+1/2)))
        let u := Γ.conormalGroundJet hn c R (inner.cut i) (twoHoleSmoothMask S n X Y (δ/(l:ℝ))) ζ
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
                    (cutMul e.η e.sm e.cp) p₀.step m₀ ε E₁ Csecond := by
  intro Ny top δ p₀ room e
  have reserve := paired_reserve
    (N := N) (d := conormalDepth j₀ m₀) (Ny := Ny) (top := top) rfl rfl
  have one := reserve.1
  have spare := reserve.2.1
  have depth₂ := reserve.2.2
  have wider := physical_ground_wider_energy M η hη r_obs qmax δg hδg
    j₀ m₀ (Ny+1) K₂ hε he hK₂ hZmax hζmax hκmax hb hr rb hD hK hB
    p₀.cost ht tr small p₀.pos hs sb hCm Cc room p₀.χ p₀.cuts
  refine wider.elim fun L₀ wider₀ => wider₀.elim fun E₀ wider₁ => ?_
  have e₀ := wider₁.1
  have root := wider₁.2
  refine (physical_root_symbol_range M η hη r_obs qmax δg hδg top).elim fun cS range₀ =>
    range₀.2.elim fun L₁ symbol => ?_
  refine (physical_root_cut_dom p₀.pos top).elim fun A₀ dom => ?_
  have hA₀ := dom.1
  have cut := dom.2.1
  have deriv := dom.2.2
  refine (exists_driftRadialPad_partial_bound p₀.pos top).elim fun A pad => ?_
  have hA := pad.1
  have bound := pad.2
  refine (physical_literal_caps M η hη r_obs δg hδg top
    (conormalAlpha_pos hD) p₀.pos p₀.room bound).elim fun Bd caps₀ =>
    caps₀.2.elim fun L₂ radial => ?_
  have hBd := caps₀.1
  have ha : 0 ≤ 2*D := (conormalAlpha_pos hD).le
  have hK' (k : ℕ) : 0 ≤ conormalJetCap K k := Finset.sum_nonneg fun j _ => hK j
  have hB' : 0 ≤ conormalJetCap B K₂ := Finset.sum_nonneg fun j _ => hB j
  have cost : 0 ≤ max ((A₀*cS)^2) (A₀^2) := (sq_nonneg _).trans (le_max_right _ _)
  refine (physical_source_grid_retained (α := 2*D)
    j₀ m₀ N K₂ depth hε he hZmax hζmax hκmax
    (mul_nonneg ha (add_nonneg (mul_nonneg zero_le_two (hK' K₂)) hB')) (mul_nonneg ha hB')
    (mul_nonneg (abs_nonneg (2*D)) (hK' (K₂+1))) (physicalDriftCost_nonneg hζmax zero_le_one hA)
    hK₂ cost p₀.cost (by linarith only [hr] : 0 ≤ r/8) e₀ hBd
    (mul_nonneg (abs_nonneg (2*D)) (hK' (K₂+2))) hA).elim fun E₁ grid₀ =>
    grid₀.2.elim fun Csecond grid₁ => ?_
  have e₁ := grid₀.1
  have hC₂ := grid₁.1
  refine ⟨max L₀ (max L₁ L₂), E₀, e₀, E₁, e₁, Csecond, hC₂, ?_⟩
  intro l large hl Γ hn c R p q hp hp₂ hq hqm S n X Y Z ζ g d sg green hN C Q charts
    a F mat ba hC hz hζ hy hκ m A' inner i hcut moment Ncol legal E G J W u
  have later : max L₁ L₂ ≤ l := (le_max_right _ _).trans large
  have atCell := root l ((le_max_left _ _).trans large)
    hl Γ hn c R p q hp hp₂ hq hqm Q charts hC hz hζ hy hκ inner i hcut moment Ncol legal
  refine atCell.elim fun w atGraph => atGraph.2.elim fun outer atSteps => ?_
  have read := atGraph.1
  have data := atSteps.1
  have unused := atSteps.2.1
  have family := atSteps.2.2
  have dsum := symbol l ((le_max_left _ _).trans later) hl Γ c R Z ζ p q hp hp₂ hq hqm
  have caps := radial l ((le_max_right _ _).trans later) hl Γ Q (mYb b) c R Z ζ p q
    p₀.cuts e.η e.sm e.cp e.off e.half
  refine (Γ.physical_selected_pads c R top hδg Q hD hb hr p₀.pos p₀.room η hη Z ζ r_obs p q
      hζ hy hA bound e.η e.sm e.cp e.unit e.off e.flat p₀.cuts tr.le ht small rb e.inner
      hK hB charts F (F.fullFields mat hb ba hK) mat ba K₂ Ncol j₀ m₀ N (by omega) hz hκ
      hA₀ cut deriv (cS := cS) (by rfl) dsum outer w ε E₀ (data Ncol) unused family).elim
    fun Cr pads₀ => pads₀.elim fun z pads => ?_
  have crop := pads.1
  have rows := pads.2.1
  have wide := pads.2.2.1
  have first := pads.2.2.2.1
  have pairs := pads.2.2.2.2
  let inj := conormalEvaluation_injective Q (conormalAlpha_pos hD)
  let J₂ := fun h j => conormalDriftRadialGateShift Q (conormalAlpha_pos hD) (mYb b)
    (d j) (sg j) p₀.pos j h
  let S₀ := graphShift E (mYb b) e.η e.sm e.cp e.off
  let mη := cutMul e.η e.sm e.cp
  letI ip : InnerProductSpace ℂ ↥(graph (embed E (mYb b))) := physicalGraphIP E (mYb b)
  letI : TopologicalSpace.SeparableSpace ↥(graph (embed E (mYb b))) :=
    shift_chart_separable (ipF := ip) G
  letI : TopologicalSpace.SeparableSpace ↥(supported Q.Carrier (mYb b)) :=
    separable_of_embedding G.embed G.embed_inj
  have region (j : ℕ) (hj : j ≤ 2*N+2) : (z j).U = ball (0:Phys) (r/8) :=
    (rows j (by omega)).1.region
  have useWide := retained_wider_at (F := ↥(graph (embed E (mYb b)))) (ipF := ip)
    (Q := ↥(supported Q.Carrier (mYb b))) (H := Lp (ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)) 2 (volume : Measure Phys))
    G J p₀.χ Cr j₀ m₀ (Ny+1) ε E₀
  have pay : (∀ δr : ℝ, 0 < δr → δr ≤ 1 →
      PhysicalAxisRungs G Cr J p₀.χ S₀ j₀ m₀ N ε δr p₀.h₀ E₁) ∧
      ∀ word : List ConormalGenerator, word.length ≤ j₀ → ∀ axis : Fin 3,
      PhysicalAxisBase (ipF := ip) G (J 1) (p₀.χ 1) (retainedColumns (ipF := ip) G Cr word)
        (fun m => S₀ (p₀.step m • EuclideanSpace.single axis 1)) p₀.step E₁ ∧
      PhysicalPaidGrid G.fibre (J 0).value (p₀.χ 0) (G.kinetic.compLp (retainedColumns (ipF := ip) G Cr word))
        mη p₀.step axis m₀ ε Csecond := by
    refine grid₁.2 G Cr legal spare J J₂ p₀.χ S₀ e.η mη
      (fun h => graphShift_kinetic E (mYb b) e.η e.sm e.cp e.off h inj) z Z ζ hζ hy
      p₀.cuts tr.le region (physical_embed_sq_le Q (conormalAlpha_pos hD) (mYb b))
      caps (useWide wide) first p₀.step p₀.nz p₀.half ?_
    intro h k hh hk v₁ v₂ hs₁ hs₂ Ci Cj Cij
    have oh := selected_reverse e.inner p₀.width h (by linarith only [hh, p₀.pos])
    have ok := selected_reverse e.inner p₀.width k (by linarith only [hk, p₀.pos])
    exact Γ.physical_literal_pair_slots Q (conormalAlpha_pos hD) (mYb b) η hη c R Z ζ r_obs p q
      δg hδg (j₀ := j₀) (m₀ := m₀) (N := N) (K₂ := K₂) (ε := ε) (E₁ := E₁)
      p₀ depth₂ e.η e.sm e.cp e.off e.half h k hh hk oh ok v₁ v₂ hs₁ hs₂ Cr Ci Cj Cij z
      (pairs h k hh hk v₁ v₂ hs₁ hs₂)
  have close := Γ.physical_literal_paired Q (conormalAlpha_pos hD) (mYb b) η hη c R Z ζ
    r_obs p q δg hp hq hδg (m₀ := m₀) (E₁ := E₁) (Csecond := Csecond) one p₀
    e.η e.sm e.cp e.off e.half hε he
  have lower := physical_output_lower_sections (ipF := ip) G Cr J p₀.χ S₀ p₀.step
    p₀.nz p₀.half wide pay.1
  refine ⟨w, read, outer, data, unused, Cr, crop, lower 1 le_rfl,
    ⟨close.1, lower 0 (Nat.zero_le _)⟩, ?_⟩
  intro word hw axis
  have paid := pay.2 word hw axis
  exact close.2 (retainedColumns (ipF := ip) G Cr word) axis paid.1 paid.2

end ThermalCrystals.Ground.GroundCell
