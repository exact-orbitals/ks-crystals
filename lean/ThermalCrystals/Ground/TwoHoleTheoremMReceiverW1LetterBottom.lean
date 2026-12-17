import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointFine

/-! # One sharp bottom equation at the physical empty form row -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
local instance letterBottomGraphInner {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (n : ℕ) (I : A →L[ℝ] B) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)

@[instance_reducible]
private def letterBottomGraphNormed {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (I : A →L[ℝ] B) : NormedAddCommGroup ↥(energyGraph 3 I) :=
  inferInstance
private def letterBottomComposite {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (I : A →L[ℝ] B) {C : Lp (A →L[ℝ] A) ∞ (volume : Measure Phys)}
    (T : SecondTagDomainAt I C) : T.Carrier →L[ℝ] Column 3 B :=
  (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap


variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)
local notation "K" => ColumnSpace' S nₛ

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Keep the same scalar and Q witnesses for both the regular form
and the mixed kinetic derivatives. The unit G1 row at depth three
is read only at the empty word, before moving a gate to the field. -/
theorem m1_letter_bottom (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = nₛ+2}
    (green : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L C Bd Bs : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (inj : L ≤ greenInjectivityRadius S) (sep : cellPoint S R - cellPoint S c ≠ 0)
    (Q : E.NormingExteriorForm hN' green (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C)
    (cut : FieldTagCutoffs S) (hc : EqOn cut.χ 1 (closedBall c L))
    (hr : EqOn cut.η 1 (closedBall R L))
    (cont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN green c R (δ/2) z.1 z.2)
      (ball 0 L))
    (inc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet nₛ (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)),
        |E.twoHolePotentialIncrement hN' green (cellPoint S c) (cellPoint S R) z q| ≤ Bd)
    (sel : ∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement green (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs)
    {a D : ℝ} {B : ℕ → ℝ} (F : PhysicalSecondTagFields Q a D B)
    (ha : 0 < a) (hD : 1 ≤ D) (la : L ≤ a)
    (d : ℕ) (i : Fin (2*d+1)) (μ : NeutralSmear) (ρ : ℝ)
    (o : ℝ) {r₀ r s M₁ : ℝ} (lr₀ : L ≤ r₀) (lr : L ≤ r) (ls : L ≤ s)
    (U₁ : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    let O := ball (0 : Chart d) L
    let src := E.twoHoleLiftedSource hN green c R Z ζ (δ/2) d i
    let I := Q.evaluation.restrictScalars ℝ
    letI : NormedAddCommGroup ↥(energyGraph 3 I) := letterBottomGraphNormed I
    letI : NormedSpace ℝ ↥(energyGraph 3 I) :=
      (letterBottomGraphInner (n := 3) I).toNormedSpace
    let T : SecondTagDomainAt I (F.lp 0 Fin.elim0) := F.varyingDomain ha hD
    let J := letterBottomComposite I T
    TopZeroChartJet (d := d) (d+1) M₁ r s (fun z =>
      E.twoHoleDepthSmoothMask c R δ 3 (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) .one (src z))) U₁ →
    ∀ (f : Chart d → Q.Carrier), MemLp f 2 (volume.restrict O) →
      (fun z => Q.evaluation (f z)) =ᵐ[volume.restrict O] fine →
    ∀ (w₀ : energyGraph (2*d+3) J),
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 r₀ →
        ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r₀ → energyValue (n := 2*d+3) J w₀ x y = fine (x,y)) →
    ∀ (τ : Q.Carrier), Q.evaluation τ = E.twoHolePhysicalSmoothMask c R δ (Q.evaluation τ) →
    ∃ (U : Chart d → ℂ) (V : Chart d → Q.Carrier)
      (dx : Fin (2*d+3) → Chart d → ℂ) (dy : Fin 3 → Chart d → ℂ),
      MemLp U 2 volume ∧ MemLp V 2 volume ∧
      (∀ j, MemLp (dx j) 2 volume) ∧ (∀ j, MemLp (dy j) 2 volume) ∧
      HasMixedWeakGradientX U dx ∧ HasMixedWeakGradientY U dy ∧
      U =ᵐ[volume.restrict O] (fun z => inner ℂ (Q.evaluation τ)
        (E.twoHolePhysicalSmoothMask c R δ (mode z))) ∧
      (fun z => Q.evaluation (V z)) =ᵐ[volume.restrict O] fine ∧
      ∀ (φ : PartialWaveSpace d → ℝ) (β : Phys → ℝ),
        ContDiff ℝ ∞ φ → HasCompactSupport φ → ContDiff ℝ ∞ β → HasCompactSupport β →
        tsupport φ ×ˢ tsupport β ⊆ O →
        TopZero.energy κ ζ φ β U dx dy (fun z => m3ReceiverForm F τ z.2 (V z)) =
          TopZero.pair φ β (fun z => inner ℂ (Q.evaluation τ) (U₁ [] [] z)) := by
  intro Z ζ κ mode fine O src I T J wide f mf root w₀ read₀ τ fix
  have rows := E.m1_adjoint_fine_inputs hN green c R hδ lr₀ F ha hD τ Z ζ d i f mf root w₀ read₀
  obtain ⟨U,V,dx,dy,mu,mv,mx,my,wx,wy,scalar,measured⟩ := rows
  have bare := E.m1_adjoint_bottom_sharp hN green c R hδ hL inj sep Q cut hc hr cont inc sel
    d i τ τ fix
  have sharp := E.m1_adjoint_energy_sharp hN green c R hδ la F τ τ fix d i μ (o+ρ) lr ls U₁ U V dx dy
    mu mv mx my wx wy wide scalar measured bare
  exact ⟨U,V,dx,dy,mu,mv,mx,my,wx,wy,scalar,measured,sharp⟩

end ThermalCrystals.Ground.GroundCell
