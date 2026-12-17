import ThermalCrystals.Ground.TwoHoleTailPhysicalChartColumns
import ThermalCrystals.Ground.TwoHoleTailPhysicalSelectRoot
import ThermalCrystals.Ground.TwoHoleTailPhysicalFixedRoot
import ThermalCrystals.Ground.TwoHoleTailRootRow
import ThermalCrystals.Ground.TwoHoleTailPhysicalStep
import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeRungs
import ThermalCrystals.Ground.TwoHoleTailPhysicalNativeNest

/-! Select the physical family from the actual ground graph and fixed tower. -/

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

section Selection

variable {F P K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F P (Lp K 2 μ) 3)

/-- Select the outer witness once. Its row at the requested depth and its
finite graphs are transferred together, before exposing the supported chart. -/
private theorem native_select_outer [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
    (w : Lp F 2 μ) (J O : ℕ → G.Mask) (U : ℕ → Set Phys) (ψ : ℕ → ℝ → ℝ)
    (Ncol : ℕ) {top : ℕ} (r Z ζ C : ℝ) (act : Phys → P → P → ℂ)
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ) (small : t ≤ r)
    (tower : ∃ outer : ℕ → ConormalInteriorStep G,
      (∀ i, (outer i).PhysicalReadout (O i) (U i) (ψ i) Z ζ C act) ∧
      (∀ k, (outer k).Row ((List.range k).foldl (fun v i => (outer i).crop v) w)) ∧
      HasFiniteConormalGraphs outer w)
    (rows : ∀ j ≤ top, ∃ s : ConormalInteriorStep G,
      s.PhysicalReadout (J j) (ball 0 r) s.χ Z ζ C act ∧ s.Row w)
    (nest : ∀ j ≤ top, ∀ i (o s : ConormalInteriorStep G), o.J = O i → o.χ = ψ i →
      s.PhysicalReadout (J j) (ball 0 r) s.χ Z ζ C act → o.Nested s) :
    ∃ outer : ℕ → ConormalInteriorStep G,
      (∀ i, (outer i).PhysicalReadout (O i) (U i) (ψ i) Z ζ C act) ∧
      (outer Ncol).Row ((List.range Ncol).foldl (fun v i => (outer i).crop v) w) ∧
      PhysicalSelectedRoot (ipF := ipF) G J χ Ncol top r Z ζ C act outer w := by
  letI : TopologicalSpace.SeparableSpace F :=
    @separable_of_embedding F (Lp K 2 μ) _ ipF _ _ _ _ _ G.kinetic (G.embed_inj.comp G.spec_inj)
  obtain ⟨outer, data, unused, finite⟩ := tower
  refine ⟨outer, data, unused Ncol, ?_⟩
  refine physical_select_root (F := F) (Q := P) (K := K) (ipF := ipF) (G := G)
    J χ Ncol top act outer w finite cuts small ?_
  intro j hj
  obtain ⟨s, read, row⟩ := rows j hj
  exact ⟨s, read, row, fun i => nest j hj i (outer i) s (data i).mask (data i).cutoff read⟩

end Selection

set_option synthInstance.maxHeartbeats 95000 in
set_option maxHeartbeats 800000 in
/-- The two choices in the existing native-row and finite-family producers
coincide on the graph. Select a single family before the base payment. -/
theorem physical_select_native_family (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    {c R : Phys} {b r δ C D : ℝ} {K B : ℕ → ℝ}
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : N = nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R) (δ/(l:ℝ)) C)
    (hD : 1 ≤ D) (charts : HasPhysicalConormalCharts Q b r D hD K B)
    (hd : 0 < δ) (hb : 0 < b) (hr : 0 < r) (rb : r ≤ b/2) (hC : 0 ≤ C)
    (hK : ∀ j, 0 ≤ K j) (hB : ∀ j, 0 ≤ B j)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1))
    (Ncol top : ℕ) (g : ℕ → Rep nₛ) (d : ∀ j, FirstDerivatives S (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin nₛ)) q, g j (q ∘ π) = g j q)
    (η : ℕ → Phys → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (η j)) (cp : ∀ j, HasCompactSupport (η j))
    (supp : ∀ j ≤ top, tsupport (η j) ⊆ closedBall (0:Phys) (b/4))
    (keep : ∀ j ≤ top, ∀ q, twoHoleSmoothRep nₛ (greenProjection S c) (greenProjection S R)
      (δ/(l:ℝ)) q * g j q = g j q)
    (core : ∀ j ≤ top, ∀ q, twoHoleSmoothRep nₛ (greenProjection S c) (greenProjection S R)
      (2*(2*(2*(δ/(l:ℝ))))) q * g j q = g j q)
    {χ : ℕ → ℝ → ℝ} {t c₀ : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (ht : 0 < t) (small : t < r/8) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let E := conormalEvaluation Q (2*D)
    let G := conormalTransverseChart Q (conormalAlpha_pos hD) (mYb b)
    let J := fun j => conormalGate Q (conormalAlpha_pos hD) (mYb b) (d j) (sg j) (η j) (sm j) (cp j)
    let u := Γ.conormalGroundJet hn c R (inner.cut i) (twoHoleSmoothMask S nₛ X Y (δ/(l:ℝ)))
      (twoHoleSiteCharge M l hl Y)
    ∃ w : GraphColumn E (mYb b),
      (∀ᵐ x ∂μ, (lpValue (B:=Kₛ) (graphColumnValue E (mYb b) w x) =ᵐ[μ] fun y => u.value (x,y)) ∧
        ∀ j, lpValue (B:=Kₛ) (graphColumnDy E (mYb b) w j x) =ᵐ[μ] fun y => u.dy j (x,y)) ∧
      ∃ outer : ℕ → ConormalInteriorStep G,
        (∀ j, (outer j).PhysicalReadout (conormalFixedGate Q hD (mYb b) hb j)
          (ball 0 (conormalFixedRadius r j)) (conormalFixedXCut r j) (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))) ∧
        (outer Ncol).Row ((List.range Ncol).foldl (fun v j => (outer j).crop v) w) ∧
        PhysicalSelectedRoot (ipF := physicalGraphIP E (mYb b)) G J χ Ncol top (r/8) (twoHoleSiteCharge M l hl X)
          (twoHoleSiteCharge M l hl Y) C
          (fun x p q => (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y))
          outer w := by
  intro X Y E G J u
  have shrink : r/8 ≤ r := by linarith only [hr]
  have hw : 0 < δ/(l:ℝ) := div_pos hd (Nat.cast_pos.mpr (show 0 < l from hl))
  have native := Γ.twoColumn_root_rows hn Q hD (charts.shrink shrink)
    hd hb (shrink.trans rb) hC hK hB inner i
  let w : GraphColumn E (mYb b) := native.choose
  have obs := native.choose_spec.choose_spec
  have read := obs.2.1
  have tower := Γ.twoColumn_physical_conormal_on_common_core hn Q hD charts
    hd hb hr rb hC hK hB inner i
  have fixed := PhysicalConormalGraphTower.on_native_root (E := E) (mY := mYb b)
    tower w (read.mono fun _ h => h.1)
  refine ⟨w, read.mono (fun _ h => ⟨h.1, h.2.1⟩), ?_⟩
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let V := ↥(graph (embed E (mYb b)))
  let P := ↥(supported Q.Carrier (mYb b))
  letI ip : InnerProductSpace ℂ V := physicalGraphIP E (mYb b)
  let act := fun (x : Phys) (p q : supported Q.Carrier (mYb b)) =>
    (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
  let Z := twoHoleSiteCharge M l hl X
  let ζ := twoHoleSiteCharge M l hl Y
  have selected := native_select_outer (F := V) (P := P) (K := Kₛ) (ipF := ip) G w J
    (conormalFixedGate Q hD (mYb b) hb) (fun j => ball 0 (conormalFixedRadius r j))
    (conormalFixedXCut r) Ncol (r/8) Z ζ C act cuts small.le fixed
  let gate (v : Rep nₛ) (dv : FirstDerivatives S v)
      (pv : ∀ (π : Equiv.Perm (Fin nₛ)) q, v (q ∘ π) = v q)
      (a : Phys → ℝ) (sa : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) : G.Mask :=
    conormalGate Q (conormalAlpha_pos hD) (mYb b) dv pv a sa ca
  let plateau (v : Rep nₛ) := ∀ q, twoHoleSmoothRep nₛ X Y (δ/(l:ℝ)) q * v q = v q
  let wide (v : Rep nₛ) := ∀ q, twoHoleSmoothRep nₛ X Y (2*(2*(2*(δ/(l:ℝ))))) q * v q = v q
  have rows := physical_native_rungs (F := V) (P := P) (K := Kₛ) (ipF := ip)
    (L := S) (n := nₛ) G w (r/8) Z ζ C act hb gate plateau obs.2.2
    top g d sg η sm cp supp keep ht small
  have nest := physical_native_nest (F := V) (P := P) (K := Kₛ) (ipF := ip)
    (L := S) (n := nₛ) G (conormalFixedGate Q hD (mYb b) hb) (conormalFixedXCut r)
    b r Z ζ C act gate wide (physical_fixed_crop_nested Q hD (mYb b) hw hb hr)
    top g d sg η sm cp supp core
  have withRows := selected rows
  have result := withRows nest
  exact result

end ThermalCrystals.Ground.GroundCell
