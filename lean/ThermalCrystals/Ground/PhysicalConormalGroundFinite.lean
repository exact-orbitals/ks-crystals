import ThermalCrystals.Ground.PhysicalConormalTower
import ThermalCrystals.Ground.PhysicalConormalFiniteFamily

/-! # All finite conormal orders of the original physical two-tag column -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain
variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "μ" => (volume : Measure Phys)

/-- Every order has all its actual word successors and the specified iterated
cutoff as its empty word. -/
def HasFiniteConormalGraphs {F A H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {G : AngularChartDomain F A H 3} (s : ℕ → ConormalInteriorStep G) (w : Lp F 2 μ) : Prop :=
  ∀ k, ∃ fam : ConormalGraphFamily G.kinetic k,
    (fam.level []).val.fst=(List.range k).foldl (fun f i => (s i).crop f) w

/-- A single original angular graph and the native cutoffs realize all finite
depths. The state, site charges and shifted frozen form stay fixed. -/
def PhysicalConormalGraphTower (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (J : ℕ → (supportedChart E inj mY).Mask) (u : Phys × Phys → K)
    (U : ℕ → Set Phys) (χ : ℕ → ℝ → ℝ) (Z ζ C : ℝ) (act : Phys → supported Q mY → supported Q mY → ℂ) : Prop :=
  let G := supportedChart E inj mY
  let V := ↥(graph (embed E mY))
  letI ip : InnerProductSpace ℂ V := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
    (Q:=↥(supported Q mY)) (K:=K) (embed E mY)
  ∃ w : GraphColumn E mY, (∀ᵐ x ∂μ, lpValue (B:=K) (graphColumnValue E mY w x) =ᵐ[μ] fun y => u (x,y)) ∧
    ∃ s : ℕ → ConormalInteriorStep G,
    (∀ j, (s j).PhysicalReadout (J j) (U j) (χ j) Z ζ C act) ∧
    (∀ i j, i<j → (s i).Nested (s j)) ∧ (∀ j, (s j).Row w) ∧
    @HasFiniteConormalGraphs V (supported Q mY) (Lp K 2 μ) _ ip _ _ _ _ _ _ _ G s w

/-- Readouts and the full nesting law for a prescribed sequence of physical steps. -/
def HasConormalStepReadouts (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (J : ℕ → (supportedChart E inj mY).Mask) (U : ℕ → Set Phys) (χ : ℕ → ℝ → ℝ)
    (Z ζ C : ℝ) (act : Phys → supported Q mY → supported Q mY → ℂ) : Prop :=
  let G := supportedChart E inj mY
  let V := ↥(graph (embed E mY))
  letI _ip : InnerProductSpace ℂ V := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
    (Q:=↥(supported Q mY)) (K:=K) (embed E mY)
  ∃ s : ℕ → ConormalInteriorStep G,
    (∀ j, (s j).PhysicalReadout (J j) (U j) (χ j) Z ζ C act) ∧ ∀ i j, i<j → (s i).Nested (s j)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => N-2
local notation "Kₛ" => ColumnSpace' S nₛ
local notation "μ" => (volume : Measure Phys)

/-- The native Γ equation and angular graph give a tower for any family of
genuine nested spatial and electron cutoffs supported on the original chart. -/
theorem twoColumn_conormal_graphs_of_steps (Γ : GroundCell M l hl) (hn : 2≤N) {c R : Phys} {b δ C D : ℝ}
    {green : GreenLocalRepresentative S Γ.cell.green} {hN : N=nₛ+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R) (δ/(l:ℝ)) C)
    (hD : 1≤D) (hd : 0<δ) (hb : 0<b)
    {m : ℕ} {A : ℝ} (inner : FieldTagLadder S m c R (3*b/4) (7*b/8) A) (i : Fin (m+1))
    (g : ℕ → Rep nₛ) (d : ∀ j, FirstDerivatives S (g j))
    (sg : ∀ j (π : Equiv.Perm (Fin nₛ)) (q : SectorConfig nₛ), g j (q ∘ π)=g j q)
    (η : ℕ → Phys → ℝ) (sm : ∀ j, ContDiff ℝ ∞ (η j)) (cp : ∀ j, HasCompactSupport (η j))
    (rad : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (bx : ∀ j, rad j≤3*b/4)
    (by' : ∀ j, tsupport (η j)⊆ball 0 (3*b/4))
    (keep : ∀ j (q : SectorConfig nₛ), twoHoleSmoothRep nₛ (greenProjection S c) (greenProjection S R) (δ/(l:ℝ)) q*g j q=g j q) :
    let width := δ/(l:ℝ)
    let X := greenProjection S c
    let Y := greenProjection S R
    let mY := measurableSet_ball (x:=(0:Phys)) (ε:=b)
    let E := conormalEvaluation Q (2*D)
    let u := Γ.conormalGroundJet hn c R (inner.cut i) (twoHoleSmoothMask S nₛ X Y width) (twoHoleSiteCharge M l hl Y)
    let J := fun j => conormalGate Q (conormalAlpha_pos hD) mY (d j) (sg j) (η j) (sm j) (cp j)
    let act := fun (x : Phys) (p q : supported Q.Carrier mY) =>
      (2*D) • ∫ y in ball 0 b, referenceChartPair Q (p.val y) (q.val y) (x,y)
    HasConormalStepReadouts E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) mY J
      (fun j => ball 0 (rad j)) χ (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) C act →
    PhysicalConormalGraphTower E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) mY J
      u.value (fun j => ball 0 (rad j)) χ (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) C act := by
  intro width X Y mY E u J act steps
  have pos : 0<width := div_pos hd (by exact_mod_cast (show 0<l from hl))
  have inc : ∀ y, y+R∈tsupport (inner.cut i).η → y∈ball 0 b := by
    intro y hy
    have cap := (inner.support i).2 hy
    have small : ‖y‖≤7*b/8 := by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right] using cap
    exact mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨w,dx,weak,read⟩ := Γ.exists_conormalGroundJet_graph hn c R pos (conormalAlpha_pos hD) Q (inner.cut i) mY inc
  obtain ⟨s,data,nested⟩ := steps
  have rep := read.mono fun _ h => h.1
  have chart := inner.tensor_chart i
  have rows (j : ℕ) : (s j).Row w := by
    have px : ∀ x∈(s j).U, (inner.cut i).χ=ᶠ[𝓝 (x+c)] fun _ => 1 := by
      intro x hx
      rw [(data j).region] at hx
      exact chart.2.2.1 x (ball_subset_ball (bx j) hx)
    have py : ∀ y, η j y≠0 → (inner.cut i).η=ᶠ[𝓝 (y+R)] fun _ => 1 :=
      fun y hy => chart.2.2.2 y (by' j (subset_tsupport _ hy))
    exact Γ.twoColumn_conormal_native_row hn c R (conormalAlpha_pos hD) Q (inner.cut i) mY chart.1 chart.2.1
      w dx weak read (d j) (sg j) (keep j) (η j) (sm j) (cp j) (s j) (data j).mask (data j).velocity
      (data j).primary (data j).secondary (data j).shift px py (data j).action
  have van (x y : Phys) (h : (inner.cut i).χ (x+c)=0) : u.value (x,y)=0 := by
    rw [show u.value (x,y)=_ from Γ.conormalGroundJet_value hn c R (inner.cut i) _ _ (x,y)]
    simp only [h,zero_mul,zero_smul]
  refine ⟨w,rep,s,data,nested,rows,fun k => ?_⟩
  exact ConormalInteriorStep.finite_family_of_tag_column s nested
    (supportedChart_norming E (conormalEvaluation_injective Q (conormalAlpha_pos hD)) mY)
    w dx weak (inner.cut i).cx rep van rows k

end ThermalCrystals.Ground.GroundCell
