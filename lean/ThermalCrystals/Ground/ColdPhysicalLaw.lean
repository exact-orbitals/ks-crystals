import ThermalCrystals.Ground.ColdRootForm
import ThermalCrystals.Ground.ColdRootPoint
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXReceiver
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointEnergy
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordForm
import ThermalCrystals.Ground.ColdPhysicalMask
import ThermalCrystals.Ground.TwoHoleTheoremMTopCoulombFlux

/-! # The undifferentiated tensor equation on the inner product chart

Test the physical balance with two copies of the spectator mask.
After moving one copy to the solution, the external source is already
observed. The X localization leaves a single chart commutator.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GroundCell TopZero

local notation "part" => twoHoleTheoremM_part

section
variable {m : ℕ}
local notation "Productₘ" => Space m × Phys

private theorem shiftRoot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →L[ℝ] H) (κ ζ C : ℝ) (T R : H →L[ℝ] ℂ) (move : ∀ h, T h = R (J h))
    {Y u : Productₘ → H} {dx : Fin m → Productₘ → H} {dy : Fin 3 → Productₘ → H} (src : MemLp Y 2 volume)
    (mu : MemLp u 2 volume) (mx : ∀ i, MemLp (dx i) 2 volume)
    (my : ∀ j, MemLp (dy j) 2 volume)
    {ψ : Space m → ℝ} {φ : Phys → ℝ} (hx : Continuous ψ) (cx : HasCompactSupport ψ)
    (hy : Continuous φ) (cy : HasCompactSupport φ)
    (q : Productₘ → ℂ)
    (eq : TopZero.energy κ ζ ψ φ (fun z => T (u z)) (fun i z => T (dx i z))
      (fun i z => T (dy i z)) q = pair ψ φ (fun z => R (Y z))) :
    pair ψ φ q + C • pair ψ φ (fun z => T (u z)) +
      (1/2 : ℝ) • (∑ i, pair (part i ψ) φ (fun z => T (dx i z))) +
      (1/2 : ℝ) • (∑ i, pair ψ (part i φ) (fun z => T (dy i z))) =
      pair ψ φ (fun z => R (rootPoint J κ ζ C Y u dx dy z)) := by
  have zero : pair ψ φ (fun _ => (0 : ℂ)) = 0 := by simp [pair]
  have shifted := shift_energy κ ζ C hx cx hy cy
    (u := fun z => T (u z)) (dx := fun i z => T (dx i z)) (dy := fun i z => T (dy i z))
    (G := fun z => R (Y z)) (T.comp_memLp' mu) (fun i => T.comp_memLp' (mx i))
    (fun j => T.comp_memLp' (my j)) (R.comp_memLp' src)
    (show MemLp (fun _ : Productₘ => (0 : ℂ)) 2 volume from MemLp.zero) q
    (by rw [zero, add_zero, eq])
  refine shifted.trans (congrArg (pair ψ φ) ?_)
  funext z
  rw [rootPoint, map_add, ← move]
  simp only [axisPoint, zero_add, sub_zero, map_add, map_sub, map_smul, map_sum]
  abel

end

attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {c R : Phys} {δ L C a D : ℝ} {B : ℕ → ℝ}
local notation "S₀" => Λ.supercell l hl
local notation "N₀" => (M.q*l^3-2)
local notation "H₀" => ColumnSpace' S₀ N₀
local notation "Z₀" => centreCharge M c
local notation "ζ₀" => centreCharge M R
local notation "Sheet₀" => List (Fin 3) → List (Fin 3) → Phys × Phys → H₀

/-- The local geometric and potential hypotheses of the sharp physical
balance, taken at the same Green representative as the external jet. -/
structure RootWindow (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S₀ E.cell.green) (c R : Phys) (δ L : ℝ) where
  positive : 0 < δ
  radius : 0 < L
  injective : L ≤ greenInjectivityRadius S₀
  separate : cellPoint S₀ R - cellPoint S₀ c ≠ 0
  cut : FieldTagCutoffs S₀
  first : EqOn cut.χ 1 (closedBall c L)
  second : EqOn cut.η 1 (closedBall R L)
  continuous : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN g c R (δ/2) z.1 z.2)
    (ball 0 L)
  increment : ∃ b : ℝ, ∀ z ∈ closedBall (0 : Phys × Phys) L,
    ∀ p ∈ twoHoleExteriorSet N₀ (cellPoint S₀ c) (cellPoint S₀ R) (maskCellRadius l (δ/2)),
      |E.twoHolePotentialIncrement (n := N₀) (Nat.sub_add_cancel hN).symm g
        (cellPoint S₀ c) (cellPoint S₀ R) z p| ≤ b
  selected : ∃ b : ℝ, ∀ y ∈ closedBall (0 : Phys) L,
    |twoHoleSelectedPairIncrement g (cellPoint S₀ c) (cellPoint S₀ R) 0 y| ≤ b

variable {hN : 2 ≤ M.q*l^3} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}

/-- Lift the mask at radius δ on the exterior form at radius δ/2.
The lift depends only on the root data, independently of the test window. -/
theorem physicalMaskGate (Q : RootExteriorForm E hN g c R δ C) :
    ∃ A : Q.Carrier →L[ℝ] Q.Carrier,
      (Q.evaluation.restrictScalars ℝ).comp A =
        (physicalMask E c R δ).comp (Q.evaluation.restrictScalars ℝ) :=
  m2_exists_smooth_flux_gate (Q := Q) (maskCellRadius l δ)

variable {Q : RootExteriorForm E hN g c R δ C}
local notation "I₀" => Q.evaluation.restrictScalars ℝ
local notation "J₀" => physicalMask E c R δ

/-- The external observation at the chosen harmonic degree. The
multiplier uses the inner radius δ/2 and the source carries one δ mask. -/
def DegreeExternal (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S₀ E.cell.green) (c R : Phys)
    (δ L : ℝ) (d : ℕ) (i : Fin (2*d+1))
    (Y : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H₀) : Prop :=
  ∃ (μ : NeutralSmear) (o r s M₁ : ℝ), L ≤ r ∧ L ≤ s ∧
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R
        (centreCharge M c) (centreCharge M R) o .one
        (E.twoHoleLiftedSource hN g c R (centreCharge M c) (centreCharge M R) (δ/2) d i z))) Y

variable {d : ℕ}
local notation "Nₓ" => (2*d+3)
local notation "ModeChart" => PartialWaveSpace d × Phys
local notation "ModeSheet" => List (Fin Nₓ) → List (Fin 3) → ModeChart → H₀

theorem DegreeExternal.jetFull {i : Fin (2*d+1)} {Y : ModeSheet}
    (h : DegreeExternal E hN g c R δ L d i Y) : IsMixedSobolevJet (d+1) 2 Y := by
  obtain ⟨_, _, _, _, _, _, _, jet⟩ := h
  exact jet.1

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem rootBalance (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a)
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (r : WindowTransport.Joint (m := Nₓ) I₀)
    (measured : (fun z => I₀ (r.value z)) =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (θ τ : Q.Carrier) (act : I₀ τ = J₀ (I₀ θ))
    {ψ : PartialWaveSpace d → ℝ} {φ : Phys → ℝ} (hx : ContDiff ℝ ∞ ψ) (cx : HasCompactSupport ψ)
    (hy : ContDiff ℝ ∞ φ) (cy : HasCompactSupport φ)
    (sub : tsupport ψ ×ˢ tsupport φ ⊆ ball (0 : ModeChart) L) :
    let T := (innerSL ℂ (I₀ τ)).restrictScalars ℝ
    let u := fun z => I₀ (r.value z)
    TopZero.energy (twoHoleKappa Z₀ d) ζ₀ ψ φ (fun z => T (u z)) (fun i z => T (r.dx i z))
      (fun i z => T (r.dy i z)) (fun z => m3ReceiverForm F τ z.2 (r.value z)) =
      pair ψ φ (fun z => inner ℂ (I₀ θ) (Y [] [] z)) := by
  intro T u
  obtain ⟨μ, o, r₀, s₀, M₁, lr, ls, chart⟩ := ext
  rw [← twoHoleSiteCharge_cellPoint M l hl c, ← twoHoleSiteCharge_cellPoint M l hl R]
    at chart measured ⊢
  have inc := Classical.choose_spec W.increment
  have sel := Classical.choose_spec W.selected
  have bare := E.m1_adjoint_bottom_sharp hN g c R W.positive W.radius W.injective W.separate
    Q W.cut W.first W.second W.continuous inc sel d i θ τ act
  have mu : MemLp u 2 volume := (I₀).comp_memLp' r.mem
  refine E.m1_adjoint_energy_sharp hN g c R W.positive la F θ τ act d i μ o lr ls Y
    (fun z => T (u z)) r.value (fun j z => T (r.dx j z)) (fun j z => T (r.dy j z))
    (T.comp_memLp' mu) r.mem (fun j => T.comp_memLp' (r.memX j))
    (fun j => T.comp_memLp' (r.memY j))
    (r.weakX.map_clm (mu.locallyIntegrable (by norm_num))
      (fun j => (r.memX j).locallyIntegrable (by norm_num)) T)
    (r.weakY.map_clm (mu.locallyIntegrable (by norm_num))
      (fun j => (r.memY j).locallyIntegrable (by norm_num)) T)
    chart ?_ measured bare ψ φ hx cx hy cy sub
  have sym := physicalMask_complex_symmetric E c R δ
  filter_upwards [measured] with z e
  change inner ℂ (I₀ τ) (I₀ (r.value z)) = _
  rw [act, e]
  exact (sym (I₀ θ) _).trans (congrArg (inner ℂ (I₀ θ))
    (E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos W.positive)
      (show 2*(δ/2) ≤ δ by linarith) _))

private theorem rootProduct (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a)
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (r : WindowTransport.Joint (m := Nₓ) I₀)
    (measured : (fun z => I₀ (r.value z)) =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (θ τ : Q.Carrier) (act : I₀ τ = J₀ (I₀ θ))
    {ψ : PartialWaveSpace d → ℝ} {φ : Phys → ℝ} (hx : ContDiff ℝ ∞ ψ) (cx : HasCompactSupport ψ)
    (hy : ContDiff ℝ ∞ φ) (cy : HasCompactSupport φ)
    (sub : tsupport ψ ×ˢ tsupport φ ⊆ ball (0 : ModeChart) L) :
    let u := fun z => I₀ (r.value z)
    let G := rootPoint J₀ (twoHoleKappa Z₀ d) ζ₀ C (Y [] []) u r.dx r.dy
    pair ψ φ (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 τ) (r.value z)) +
      (1/2 : ℝ) • (∑ j, pair (part j ψ) φ (fun z => inner ℂ (I₀ τ) (r.dx j z))) +
      (1/2 : ℝ) • (∑ j, pair ψ (part j φ) (fun z => inner ℂ (I₀ τ) (r.dy j z))) =
      pair ψ φ (fun z => inner ℂ (I₀ θ) (G z)) := by
  intro u G
  have dom : ∀ z ∈ ball (0 : ModeChart) L, z.2 ∈ closedBall (0 : Phys) a := fun z h =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans ((mem_ball_zero_iff.mp h).le.trans la))
  have mu : MemLp u 2 volume := (I₀).comp_memLp' r.mem
  have shift := m2_top_zero_word_form (d := d) F τ rfl measurableSet_ball dom hx cx hy cy sub
    r.mem mu (EventuallyEq.refl _ _)
  rw [← shift]
  let T := (innerSL ℂ (I₀ τ)).restrictScalars ℝ
  let P := (innerSL ℂ (I₀ θ)).restrictScalars ℝ
  have sym := physicalMask_complex_symmetric E c R δ
  have move (b : H₀) : T b = P (J₀ b) :=
    (congrArg (fun t => inner ℂ t b) act).trans (sym (I₀ θ) b)
  exact shiftRoot J₀ (twoHoleKappa Z₀ d) ζ₀ C T P move
    (ext.jetFull.memLp [] [] (by simp) (by simp)) mu r.memX r.memY
    hx.continuous cx hy.continuous cy (fun z => m3ReceiverForm F τ z.2 (r.value z))
    (rootBalance W F la ext r measured θ τ act hx cx hy cy sub)

private abbrev tensorResult {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) ⊤ (volume : Measure Phys))
    (gate : F →L[ℝ] F) (O : Set Phys) (X : F →L[ℝ] F) (U : H →L[ℝ] H)
    (cx : V.comp X = U.comp V) (w : energyGraph 3 V) (G : Column 3 H) : Prop :=
  ∃ dG : Fin 3 → Column 3 H, HasHilbertWeakGradientN G (fun j => dG j) ∧
    ReceiverTopOnceTensor V B gate O (transverseMask V X U cx w) G

set_option maxHeartbeats 275000 in
set_option synthInstance.maxHeartbeats 45000 in
private def rootContract (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a)
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (A : Q.Carrier →L[ℝ] Q.Carrier) (cmp : (I₀).comp A = (J₀).comp I₀)
    (r : WindowTransport.Joint (m := Nₓ) I₀)
    (s : Column 3 (energyGraph Nₓ I₀))
    (Y₁ : Fin 3 → Column 3 (Column Nₓ H₀)) (G : Column 3 (Column Nₓ H₀))
    (read : ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)),
      energyTransverse (n := Nₓ) I₀ (s y) x = r.value (x,y) ∧
      (∀ i, energyGradient (n := Nₓ) I₀ i (s y) x = r.dx i (x,y)) ∧
      (∀ j, Y₁ j y x = r.dy j (x,y)) ∧
      G y x = rootPoint J₀ (twoHoleKappa Z₀ d) ζ₀ C (Y [] [])
        (fun z => I₀ (r.value z)) r.dx r.dy (x,y))
    (measured : (fun z => I₀ (r.value z)) =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (φ : Phys → ℝ) (hy : ContDiff ℝ ∞ φ) (cy : HasCompactSupport φ)
    (sy : tsupport φ ⊆ ball 0 L) :=
  let κ := twoHoleKappa Z₀ d
  let u := fun z => I₀ (r.value z)
  let src := ext.jetFull.memLp [] [] (by simp) (by simp)
  let cover : tsupport φ ⊆ closedBall (0 : Phys) a :=
    sy.trans ((ball_subset_ball la).trans ball_subset_closedBall)
  m2_top_zero_x_contract (d := d) (Q := Q) F (W.radius.trans_le la) A
    (ball (0 : PartialWaveSpace d) L) hy cy cover
    r.value r.dx r.dy (rootPoint J₀ κ ζ₀ C (Y [] []) u r.dx r.dy) r.mem r.memX r.memY
    (rootPoint_mem J₀ κ ζ₀ C src ((I₀).comp_memLp' r.mem) r.memX r.memY)
    s Y₁ G (read.mono (fun _ hy' => hy'.mono (fun _ hx _ _ => hx)))
    (fun v ψ hx cx sx => rootProduct W F la ext r measured (A v) (A (A v))
      (DFunLike.congr_fun cmp (A v)) hx cx hy cy
      ((Set.prod_mono sx sy).trans (ball_prod_same _ _ _).subset))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 110000 in
private def physicalSource (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    (w : letI : InnerProductSpace ℝ (energyGraph Nₓ I₀) := GraphTransport.graphInner Nₓ I₀
      energyGraph (F := energyGraph Nₓ I₀) (H := Column Nₓ H₀) 3 (energyValue (n := Nₓ) I₀))
    (y : ModeChart → H₀) : Column 3 (Column Nₓ H₀) :=
  letI : InnerProductSpace ℝ (energyGraph Nₓ I₀) := GraphTransport.graphInner Nₓ I₀
  let V := energyValue (n := Nₓ) I₀
  let T : Column 3 (Column Nₓ H₀) :=
    principalSecondTag (F := energyGraph Nₓ I₀) (H := Column Nₓ H₀) V ζ₀ C w
  let t : Column 3 (energyGraph Nₓ I₀) :=
    energyTransverse (n := 3) (F := energyGraph Nₓ I₀) (H := Column Nₓ H₀) V w
  let K := (J₀).compLpL 2 (volume : Measure (Space Nₓ))
  observedSourceRow (Q := energyGraph Nₓ I₀) (H := Column Nₓ H₀) Rₓ K t (topZeroOuter y) T

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 90000 in
private def physicalSeedSource (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    {u : Column 3 (Column Nₓ H₀)} (seed : YSeed I₀ u)
    (y : ModeChart → H₀) : Column 3 (Column Nₓ H₀) :=
  physicalSource (Q := Q) (C := C) (d := d) Rₓ seed.root y

section GenericStoredRows

variable {F₁ H₁ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace F₁] [CompleteSpace H₁]

private def storedRows {n : ℕ} (I : F₁ →L[ℝ] H₁) (w : energyGraph n I) :
    (↥(Column n F₁)) × (Fin n → ↥(Column n H₁)) :=
  (w.val.ofLp.1, fun j => Real.sqrt 2 • w.val.snd j)

end GenericStoredRows
private def physicalSeedRows {u : Column 3 (Column Nₓ H₀)} (seed : YSeed I₀ u) :=
  letI : InnerProductSpace ℝ (energyGraph Nₓ I₀) := GraphTransport.graphInner Nₓ I₀
  letI : CompleteSpace (energyGraph Nₓ I₀) := energyGraph_complete Nₓ I₀
  storedRows (F₁ := energyGraph Nₓ I₀) (H₁ := Column Nₓ H₀) (n := 3)
    (energyValue (n := Nₓ) I₀) seed.root

section TestedBoundary
variable {n m : ℕ} {F₁ H₁ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

private def ReceiverTest (I : F₁ →L[ℝ] H₁) (A : F₁ →L[ℝ] F₁)
    (Ω : Set (Space n)) (V : Set (Space m))
    (B : Lp (F₁ →L[ℝ] F₁) (⊤ : ENNReal) (volume : Measure (Space m)))
    (u : Column m (energyGraph n I)) (dy : Fin m → Column m (Column n H₁))
    (rhs : Column m (Column n H₁)) : Prop :=
  ∀ (φ : Space m → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ V →
    let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
    TopZeroXContract I A Ω (probe b u) (probe b (topZero_x_form_action I B u))
      (topZero_receiver_contraction hs hc dy) (probe b rhs)

private def ReceiverTestFromRoot (I : F₁ →L[ℝ] H₁) (A : F₁ →L[ℝ] F₁)
    (Ω : Set (Space n)) (V : Set (Space m))
    (B : Lp (F₁ →L[ℝ] F₁) (⊤ : ENNReal) (volume : Measure (Space m)))
    (w : energyGraph m (energyValue (n := n) I))
    (rhs : Column m (Column n H₁)) : Prop :=
  let rows := storedRows (energyValue (n := n) I) w
  ReceiverTest I A Ω V B rows.1 rows.2 rhs

private def ReceiverTestFromSeed (I : F₁ →L[ℝ] H₁) (A : F₁ →L[ℝ] F₁)
    (Ω : Set (Space n)) (V : Set (Space 3))
    (B : Lp (F₁ →L[ℝ] F₁) (⊤ : ENNReal) (volume : Measure (Space 3)))
    {u : Column 3 (Column n H₁)} (seed : YSeed I u)
    (rhs : Column 3 (Column n H₁)) : Prop :=
  ReceiverTestFromRoot I A Ω V B seed.root rhs

private def localizedTensorFromSeed (I : F₁ →L[ℝ] H₁) (inj : Function.Injective I)
    (A : F₁ →L[ℝ] F₁) (K : H₁ →L[ℝ] H₁) (cmp : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric) (Ω : Set (Space n)) (op : IsOpen Ω)
    (χ : Cutoff n) (sub : tsupport (⇑χ) ⊆ Ω) (V : Set (Space 3))
    (B : Lp (F₁ →L[ℝ] F₁) (⊤ : ENNReal) (volume : Measure (Space 3)))
    {u : Column 3 (Column n H₁)} (seed : YSeed I u) (rhs : Column 3 (Column n H₁))
    (law : ReceiverTestFromSeed I A Ω V B seed rhs) :=
  topZero_receiver_tensor_of_x_contract (n := n) (m := 3) I inj A K cmp sym Ω op χ sub V B seed.root rhs law

set_option maxHeartbeats 520000 in
set_option synthInstance.maxHeartbeats 50000 in
private theorem chartTensorWithWeakGradient {p : ℕ}
    (I : F₁ →L[ℝ] H₁) (inj : Function.Injective I)
    (A : F₁ →L[ℝ] F₁) (K : H₁ →L[ℝ] H₁) (cmp : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric) (Ω : Set (Space n)) (op : IsOpen Ω)
    (χ : Cutoff n) (sub : tsupport (⇑χ) ⊆ Ω) (V : Set (Space 3))
    (B : Lp (F₁ →L[ℝ] F₁) (⊤ : ENNReal) (volume : Measure (Space 3)))
    (R : energyGraph n I →L[ℝ] Column n H₁) (ζ c : ℝ)
    {u : Column 3 (Column n H₁)} (seed : YSeed I u)
    {Y : List (Fin n) → List (Fin 3) → Space n × Phys → H₁}
    (src : IsMixedSobolevJet p 2 Y)
    (law : ReceiverTestFromSeed I A Ω V B seed (rootSourceWith I K R ζ c seed.root (Y [] []))) :
    letI : InnerProductSpace ℝ (energyGraph n I) := GraphTransport.graphInner n I
    letI : CompleteSpace (energyGraph n I) := energyGraph_complete n I
    let J := energyValue (n := n) I
    let cut := tagCutMap (H := H₁) χ
    let X := tagCutEnergyMap I inj χ
    let comm : J.comp X = cut.comp J := ContinuousLinearMap.ext fun t => cutEnergy_value I χ t
    tensorResult J (receiverSeedXField (n := 3) (energyTransverse (n := n) I) B)
      (energyMaskMap I inj A K cmp) V X cut comm seed.root
      (chartSourceWith I K R ζ c χ seed.root (Y [] [])) := by
  have ht := localizedTensorFromSeed I inj A K cmp sym Ω op χ sub V B seed _ law
  have hw := rootChartWeakWith I inj K R ζ c χ seed src
  obtain ⟨dG, deriv⟩ := hw
  refine Exists.intro dG (And.intro deriv ?_)
  exact ht

end TestedBoundary
private def physicalTestFromSeed (F : PhysicalSecondTagFields Q a D B)
    (A : Q.Carrier →L[ℝ] Q.Carrier) {u : Column 3 (Column Nₓ H₀)} (seed : YSeed I₀ u)
    (rhs : Column 3 (Column Nₓ H₀)) (L : ℝ) :=
  ReceiverTestFromSeed (n := Nₓ) (F₁ := Q.Carrier) (H₁ := H₀)
    I₀ A (ball (0 : Space Nₓ) L) (ball (0 : Space 3) L) (F.lp 0 Fin.elim0) seed rhs

private def physicalJointPair (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)
    {u : Column 3 (Column Nₓ H₀)} (seed : YSeed I₀ u) :=
  letI : InnerProductSpace ℝ (energyGraph Nₓ I₀) := GraphTransport.graphInner Nₓ I₀
  letI : CompleteSpace (energyGraph Nₓ I₀) := energyGraph_complete Nₓ I₀
  WindowTransport.joint_outer (m := Nₓ) I₀ (F.lp 0 Fin.elim0)
    (F.varyingDomain (W.radius.trans_le la) hD) seed.root

private def physicalJointMeasured (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)
    (α : Cutoff Nₓ) (β : Cutoff 3)
    (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1)
    (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {f : ModeChart → H₀} (mf : MemLp f 2 volume)
    (seed : YSeed I₀ (topZeroBox α β f)) :=
  let joint := physicalJointPair (Q := Q) (d := d) W F la hD seed
  let r := Classical.choose joint
  let val := Classical.choose_spec joint
  seedPlateau α β hx hy ((I₀).comp_memLp' r.mem) mf (val.trans seed.value)

set_option maxHeartbeats 230000 in
set_option synthInstance.maxHeartbeats 80000 in
private def physicalJointReads (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    (radial : ∀ v, ⇑(Rₓ v) =ᵐ[volume] fun x => axisPoint (twoHoleKappa Z₀ d) 0 x
      (energyValue I₀ v x) (fun i => energyGradient I₀ i v x))
    {u : Column 3 (Column Nₓ H₀)} (seed : YSeed I₀ u) :=
  let joint := physicalJointPair (Q := Q) (d := d) W F la hD seed
  let r := Classical.choose joint
  let val := Classical.choose_spec joint
  rootPoint_read (m := Nₓ) I₀ (physicalEvaluation_injective Q) (J₀)
    (twoHoleKappa Z₀ d) ζ₀ C Rₓ radial seed.root r (ext.jetFull.memLp [] [] (by simp) (by simp)) val

set_option maxHeartbeats 245000 in
set_option synthInstance.maxHeartbeats 85000 in
private def physicalActualTest (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    (radial : ∀ v, ⇑(Rₓ v) =ᵐ[volume] fun x => axisPoint (twoHoleKappa Z₀ d) 0 x
      (energyValue I₀ v x) (fun i => energyGradient I₀ i v x))
    (A : Q.Carrier →L[ℝ] Q.Carrier) (cmp : (I₀).comp A = (J₀).comp I₀)
    (α : Cutoff Nₓ) (β : Cutoff 3)
    (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1)
    (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {f : ModeChart → H₀} (mf : MemLp f 2 volume)
    (fine : f =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (seed : YSeed I₀ (topZeroBox α β f))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (inside : tsupport φ ⊆ ball 0 L) :=
  letI : InnerProductSpace ℝ (energyGraph Nₓ I₀) := GraphTransport.graphInner Nₓ I₀
  letI : CompleteSpace (energyGraph Nₓ I₀) := energyGraph_complete Nₓ I₀
  let r := Classical.choose (physicalJointPair (Q := Q) (d := d) W F la hD seed)
  let p := physicalSeedRows (Q := Q) (d := d) seed
  let read := physicalJointReads (Q := Q) W F la hD ext Rₓ radial seed
  let measured := (physicalJointMeasured (Q := Q) (d := d) W F la hD α β hx hy mf seed).trans fine
  let G := rootSourceWith I₀ (J₀) Rₓ ζ₀ C seed.root (Y [] [])
  rootContract W F la ext A cmp r p.1 p.2 G read measured φ hs hc inside

set_option maxHeartbeats 235000 in
set_option synthInstance.maxHeartbeats 85000 in
private theorem physicalTestedOnly (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    (radial : ∀ v, ⇑(Rₓ v) =ᵐ[volume] fun x => axisPoint (twoHoleKappa Z₀ d) 0 x
      (energyValue I₀ v x) (fun i => energyGradient I₀ i v x))
    (A : Q.Carrier →L[ℝ] Q.Carrier) (cmp : (I₀).comp A = (J₀).comp I₀)
    (α : Cutoff Nₓ) (β : Cutoff 3)
    (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1)
    (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    {f : ModeChart → H₀} (mf : MemLp f 2 volume)
    (fine : f =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (seed : YSeed I₀ (topZeroBox α β f)) :
    let rhs := rootSourceWith I₀ (J₀) Rₓ ζ₀ C seed.root (Y [] [])
    physicalTestFromSeed F A seed rhs L :=
  physicalActualTest W F la hD ext Rₓ radial A cmp α β hx hy mf fine seed

set_option maxHeartbeats 460000 in
set_option synthInstance.maxHeartbeats 90000 in
/-- The same selected root satisfies the physical tensor law after one
interior X cut. The source and its first Y derivative are in L².
No differentiated form test or second X derivative is assumed. -/
theorem physicalRootTensorWith (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D)
    {i : Fin (2*d+1)} {Y : ModeSheet} (ext : DegreeExternal E hN g c R δ L d i Y)
    (Rₓ : energyGraph Nₓ I₀ →L[ℝ] Column Nₓ H₀)
    (radial : ∀ v, ⇑(Rₓ v) =ᵐ[volume] fun x => axisPoint (twoHoleKappa Z₀ d) 0 x
      (energyValue I₀ v x) (fun i => energyGradient I₀ i v x))
    (A : Q.Carrier →L[ℝ] Q.Carrier) (cmp : (I₀).comp A = (J₀).comp I₀)
    (α : Cutoff Nₓ) (β : Cutoff 3) (χ : Cutoff Nₓ)
    (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1)
    (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1) (sub : tsupport (⇑χ) ⊆ ball 0 L)
    {f : ModeChart → H₀} (mf : MemLp f 2 volume)
    (fine : f =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R Z₀ ζ₀ d i z))
    (seed : YSeed I₀ (topZeroBox α β f)) :
    let I := I₀
    letI : InnerProductSpace ℝ (energyGraph Nₓ I) := GraphTransport.graphInner Nₓ I
    letI : CompleteSpace (energyGraph Nₓ I) := energyGraph_complete Nₓ I
    let V := energyValue (n := Nₓ) I
    let P := energyTransverse (n := Nₓ) I
    let inj := physicalEvaluation_injective Q
    let X := tagCutEnergyMap I inj χ
    let U := tagCutMap (H := H₀) χ
    let cx : V.comp X = U.comp V := ContinuousLinearMap.ext fun t => cutEnergy_value I χ t
    let gate := energyMaskMap (m := Nₓ) I inj A J₀ cmp
    let G := chartSourceWith I J₀ Rₓ ζ₀ C χ seed.root (Y [] [])
    tensorResult (F := energyGraph Nₓ I) (H := Column Nₓ H₀) V
      (receiverSeedXField (n := 3) P (F.lp 0 Fin.elim0)) gate (ball 0 L) X U cx seed.root G := by
  let law := physicalTestedOnly W F la hD ext Rₓ radial A cmp α β hx hy mf fine seed
  exact chartTensorWithWeakGradient (n := Nₓ) (F₁ := Q.Carrier) (H₁ := H₀)
    I₀ (physicalEvaluation_injective Q) A J₀ cmp (physicalMask_symmetric E c R δ)
    (ball (0 : Space Nₓ) L) isOpen_ball χ sub (ball (0 : Space 3) L)
    (F.lp 0 Fin.elim0) Rₓ ζ₀ C seed ext.jetFull law


end ThermalCrystals.Ground.ColdGain
