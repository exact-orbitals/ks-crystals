import ThermalCrystals.Ground.TwoHoleTailPhysicalGroundRootInputs
import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeEnergy
import ThermalCrystals.Ground.TwoHoleTailPhysicalExponentRange

/-! A single uniform wider energy from the ground-chart moment.
All physical test gates in the conclusion are literal, at the original
word and slot. The outer crops are retained for first-y transport. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

local notation "μ" => (volume : Measure Phys)

attribute [local irreducible] graph supported embed conormalEvaluation

section

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S₀" => Λ.supercell l hl
local notation "n₀" => (M.q*l^3-2)
local notation "K₀" => ColumnSpace' S₀ n₀

set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
private abbrev GroundWiderResult (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
    (c R : Phys) (cut : FieldTagCutoffs S₀)
    {green : GreenLocalRepresentative S₀ Γ.cell.green} {hN : M.q*l^3 = n₀+2}
    {width C D b r h₀ : ℝ}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S₀ c) (greenProjection S₀ R) width C)
    (hD : 1 ≤ D) (hb : 0 < b) (hh₀ : 0 < h₀)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs p q δg : ℝ)
    (χ : ℕ → ℝ → ℝ) (Ncol j₀ m₀ N : ℕ) (ε Ewide : ℝ) : Prop :=
    let X := greenProjection S₀ c
    let Y := greenProjection S₀ R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let d := fun j : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let sg := fun j : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J := fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j)
      (rootRadialCut h₀ j) (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2
    let u := Γ.conormalGroundJet hn c R cut (twoHoleSmoothMask S₀ n₀ X Y width) ζ
    ∃ w : GraphColumn E (mYb b),
      (∀ᵐ x ∂μ, (lpValue (B:=K₀) (graphColumnValue E (mYb b) w x) =ᵐ[μ] fun y => u.value (x,y)) ∧
        ∀ j, lpValue (B:=K₀) (graphColumnDy E (mYb b) w j x) =ᵐ[μ] fun y => u.dy j (x,y)) ∧
      ∃ outer : ℕ → ConormalInteriorStep G,
        (∀ j, (outer j).PhysicalReadout (conormalFixedGate Q hD (mYb b) hb j)
          (ball 0 (conormalFixedRadius r j)) (conormalFixedXCut r j) Z ζ C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))) ∧
        (outer Ncol).Row ((List.range Ncol).foldl (fun v j => (outer j).crop v) w) ∧
        PhysicalWiderFamily (ipF := physicalGraphIP E (mYb b)) G J χ Ncol j₀ m₀ N ε (r/8) Z ζ C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))
          outer w Ewide

end

set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
private abbrev GroundWiderAtCell {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs qmax δg δ : ℝ) (j₀ m₀ N top l : ℕ)
    (ε Zmax ζmax κmax b r D t h₀ s Cm Cc Ewide : ℝ) (K B : ℕ → ℝ)
    (hD : 1 ≤ D) (hb : 0 < b) (hh₀ : 0 < h₀) (χ : ℕ → ℝ → ℝ) : Prop :=
    ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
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
        0 ≤ C → Z ≤ Zmax → 0 ≤ ζ → ζ ≤ ζmax → C+ζ^2/2 ≤ κmax →
        ∀ {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1)),
        (∀ x y, |(inner.cut i).χ (x+c) * (inner.cut i).η (y+R)| ≤ Cc) →
        (∀ j ≤ top, ∫⁻ z in closedBall (0:Phys) t ×ˢ ball (0:Phys) s,
          ‖twoHoleColumnMult S (g j) (Γ.twoHoleChartColumn hn c R z)‖ₑ ^ 2 ∂(Measure.prod μ μ) ≤ ENNReal.ofReal Cm) →
        ∀ Ncol : ℕ, j₀ < Ncol →
        GroundWiderResult Γ hn c R (inner.cut i) (r := r) Q hD hb hh₀ η hη r_obs p q δg
          χ Ncol j₀ m₀ N ε Ewide

set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
theorem physical_ground_wider_energy {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs qmax δg : ℝ) (hδg : 0 < δg)
    (j₀ m₀ N K₂ : ℕ) {ε Zmax ζmax κmax b r D c₀ t h₀ s Cm : ℝ} {K B : ℕ → ℝ}
    (hε : 0 < ε) (he : ε < 1/4) (hK₂ : m₀+2+j₀ ≤ K₂)
    (hZmax : 0 ≤ Zmax) (hζmax : 0 ≤ ζmax) (hκmax : 0 ≤ κmax)
    (hb : 0 < b) (hr : 0 < r) (rb : r ≤ b/2) (hD : 1 ≤ D) (hK : ∀ j, 0 ≤ K j) (hB : ∀ j, 0 ≤ B j)
    (hc : 0 ≤ c₀) (ht : 0 < t) (tr : t < r/8) (small : t ≤ 1) (hh₀ : 0 < h₀)
    (hs : 0 ≤ s) (sb : s ≤ b/4) (hCm : 0 ≤ Cm) (Cc : ℝ) :
    let top := 2*(N + conormalDepth j₀ m₀)+4
    let δ := ((8*δg)/(2:ℝ)^top)/16
    (2*(top:ℝ)+2)*h₀ ≤ s → ∀ (χ : ℕ → ℝ → ℝ), PhysicalRootCutoffs top t c₀ χ →
    ∃ L : ℕ, ∃ Ewide ≥ (0 : ℝ), ∀ l ≥ L,
      GroundWiderAtCell M η hη r_obs qmax δg δ j₀ m₀ N top l
        ε Zmax ζmax κmax b r D t h₀ s Cm Cc Ewide K B hD hb hh₀ χ := by
  intro top δ room χ cuts
  have radial := physical_root_symbol_range M η hη r_obs qmax δg hδg top
  let cS := radial.choose
  have levels := radial.choose_spec.2
  let L := levels.choose
  have symbol := levels.choose_spec
  have tb : t ≤ b := by linarith only [tr, rb, hb]
  have energy := physical_native_wider_energy j₀ m₀ N K₂ hε he hK₂
    hZmax hζmax hκmax (by linarith only [hr] : 0 ≤ r/8) hD hK hB hc tr.le tb small hh₀ cS
  let Kx := energy.choose
  have hk := energy.choose_spec.1
  let Mx := (Cc * Real.exp (ζmax*s))^2 * Cm
  have hMx : 0 ≤ Mx := mul_nonneg (sq_nonneg _) hCm
  have bound : 0 ≤ padBound Kx Mx (conormalDepth j₀ m₀) :=
    (mul_nonneg hk (add_nonneg zero_le_one hMx)).trans
      (padBound_mono Kx Mx (Nat.zero_le (conormalDepth j₀ m₀)))
  refine ⟨L, padBound Kx Mx (conormalDepth j₀ m₀), bound, ?_⟩
  intro l hlL
  unfold GroundWiderAtCell
  intro hl Γ hn c R p q hp hp2 hq hqmax S n X Y Z ζ g d sg green hN C Q charts hC hz hζ hy hκ
    m A inner i hcut moment Ncol hcol
  unfold GroundWiderResult
  intro X₀ Y₀ Z₀ ζ₀ d₀ sg₀ E G J u
  have atRoot := Γ.physical_ground_root_inputs (ζmax := ζmax) hn hδg
    Ncol top Q hD charts hb hr rb hC hK hB inner i η hη r_obs p q cuts ht tr hh₀
    hs sb room hcut hCm
  have root := atRoot hζ hy moment
  let w := root.choose
  have rootSpec := root.choose_spec
  have read := rootSpec.1
  have base := rootSpec.2.1
  have tower := rootSpec.2.2
  let outer := tower.choose
  have towerSpec := tower.choose_spec
  have data := towerSpec.1
  have unused := towerSpec.2.1
  have selected := towerSpec.2.2
  refine ⟨w, read, outer, data, unused, ?_⟩
  exact energy.choose_spec.2 (Λ := Λ) (M := M) (l := l) Q (charts.shrink (by linarith only [hr] : r/8 ≤ r)) g d sg
    (symbol l hlL hl Γ c R Z ζ p q hp hp2 hq hqmax) (fun j _ => Γ.gate_pad_abs_le η hη c R Z ζ r_obs p q δg hδg j)
    hz hy hκ cuts hcol outer w selected Mx hMx base

end ThermalCrystals.Ground.GroundCell
