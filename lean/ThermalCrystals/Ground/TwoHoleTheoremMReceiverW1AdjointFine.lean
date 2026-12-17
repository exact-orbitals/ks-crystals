import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointJoint
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointEnergy

/-! # Read the single-gate kinetic inputs from the fine empty graph -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
open ThermalCrystals.Ground.LiftRegularity in
local instance adjointFineGraphInner {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (n : ℕ) (I : A →L[ℝ] B) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)

open ThermalCrystals.Ground.LiftRegularity in
@[instance_reducible]
private def fineGraphNormed {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (I : A →L[ℝ] B) : NormedAddCommGroup ↥(energyGraph 3 I) :=
  inferInstance

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys

set_option maxHeartbeats 1250000 in
/-- Use R = T.toGraph from firstLift_graph_with_signed_source. The
local mass of f follows from the depth-four empty form preimage.
P pairs the single observation with I θ. Neither of the two first
gradients is requested from FirstLiftOrdered at the empty word. -/
theorem m1_adjoint_fine_rows (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (P : H →L[ℝ] ℂ) {L r : ℝ} (lr : L ≤ r)
    {f : Z → H} (mf : MemLp f 2 (volume.restrict (ball 0 L)))
    (w : energyGraph n ((energyValue (n := 3) I).comp R.toContinuousLinearMap)) :
    let J := (energyValue (n := 3) I).comp R.toContinuousLinearMap
    (∀ᵐ x ∂(volume : Measure (Space n)), x ∈ ball 0 r →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r → energyValue (n := n) J w x y = f (x,y)) →
    ∃ (U : Z → ℂ) (V : Z → Q) (dx : Fin n → Z → ℂ) (dy : Fin 3 → Z → ℂ),
      MemLp U 2 volume ∧ MemLp V 2 volume ∧
      (∀ i, MemLp (dx i) 2 volume) ∧ (∀ j, MemLp (dy j) 2 volume) ∧
      HasMixedWeakGradientX U dx ∧ HasMixedWeakGradientY U dy ∧
      U =ᵐ[volume.restrict (ball 0 L)] (fun z => P (f z)) ∧
      (fun z => I (V z)) =ᵐ[volume.restrict (ball 0 L)] f := by
  intro J read
  let K := energyValue (n := 3) I
  let t := R.toContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) (energyTransverse (n := n) J w)
  let d := fun i : Fin n => energyGradient (n := n) J i w
  have val : K.compLpL 2 (volume : Measure (Space n)) t = energyValue (n := n) J w :=
    fiber_comp (n := n) R.toContinuousLinearMap K (energyTransverse (n := n) J w)
  have weak : HasHilbertWeakGradientN (K.compLpL 2 volume t) (fun i => d i) := by
    rw [val]
    exact energyValue_gradient J w
  let u : energyGraph n K := energyOf (n := n) K t d weak
  obtain ⟨V,dx,dy,mv,mx,my,wx,wy,rep⟩ := m1_adjoint_empty_read_of_types (n := n) I u
  have hit : energyValue (n := n) K u = energyValue (n := n) J w := val
  rw [hit] at rep
  let O := ball (0 : Z) L
  have m₀ := I.comp_memLp' mv
  have mc : MemLp (O.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr mf
  have matchv : (fun z => I (V z)) =ᵐ[volume.restrict O] O.indicator f := by
    apply M1Tight.joint_match m₀ mc
    filter_upwards [read,rep] with x h hx
    by_cases inside : x ∈ ball (0 : Space n) L
    · filter_upwards [h (ball_subset_ball lr inside),hx] with y e hy ax ay
      have mem : (x,y) ∈ O := by
        change (x,y) ∈ ball (0 : Z) L
        rw [mem_ball_zero_iff,Prod.norm_def]
        exact max_lt (mem_ball_zero_iff.mp ax) (mem_ball_zero_iff.mp ay)
      exact hy.symm.trans ((e (ball_subset_ball lr ay)).trans (indicator_of_mem mem f).symm)
    · exact ae_of_all _ fun _ h => (inside h).elim
  have base : (fun z => I (V z)) =ᵐ[volume.restrict O] f :=
    matchv.trans ((ae_restrict_mem measurableSet_ball).mono fun _ h => indicator_of_mem h f)
  refine ⟨fun z => P (I (V z)),V,fun i z => P (dx i z),fun j z => P (dy j z),
    P.comp_memLp' m₀,mv,fun i => P.comp_memLp' (mx i),fun j => P.comp_memLp' (my j),
    wx.map_clm (m₀.locallyIntegrable (by norm_num))
      (fun i => (mx i).locallyIntegrable (by norm_num)) P,
    wy.map_clm (m₀.locallyIntegrable (by norm_num))
      (fun j => (my j).locallyIntegrable (by norm_num)) P,
    base.mono (fun _ h => congrArg P h),base⟩

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary Transport AxisBootstrap
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

private def adjointFineComposite {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (I : A →L[ℝ] B) {C : Lp (A →L[ℝ] A) ∞ (volume : Measure Phys)}
    (T : SecondTagDomainAt I C) : T.Carrier →L[ℝ] Column 3 B :=
  (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Specialize the joint readout to the physical fine graph. The
outputs are the ordinary and form inputs to m1_adjoint_energy_sharp
on exactly the same ball. Only the local mass of the empty preimage
is used from the ordered depth-four family. -/
theorem m1_adjoint_fine_inputs (hN : 2 ≤ M.q*l^3) {hN' : M.q*l^3 = nₛ+2}
    (g : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L r C a D : ℝ} {B : ℕ → ℝ} (hδ : 0 < δ) (lr : L ≤ r)
    {Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R) (δ/2/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    (θ : Q.Carrier) (Z ζ : ℝ) (d : ℕ) (i : Fin (2*d+1)) :
    let I := Q.evaluation.restrictScalars ℝ
    letI : NormedAddCommGroup ↥(energyGraph 3 I) := fineGraphNormed I
    letI : NormedSpace ℝ ↥(energyGraph 3 I) :=
      (adjointFineGraphInner (n := 3) I).toNormedSpace
    let T : SecondTagDomainAt I (F.lp 0 Fin.elim0) := F.varyingDomain ha hD
    let J := adjointFineComposite I T
    let O := ball (0 : Chart d) L
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (mode z)
    ∀ (f : Chart d → Q.Carrier), MemLp f 2 (volume.restrict O) →
      (fun z => Q.evaluation (f z)) =ᵐ[volume.restrict O] fine →
    ∀ (w : energyGraph (2*d+3) J),
      (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 r →
        ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r → energyValue (n := 2*d+3) J w x y = fine (x,y)) →
    ∃ (U : Chart d → ℂ) (V : Chart d → Q.Carrier)
      (dx : Fin (2*d+3) → Chart d → ℂ) (dy : Fin 3 → Chart d → ℂ),
      MemLp U 2 volume ∧ MemLp V 2 volume ∧
      (∀ j, MemLp (dx j) 2 volume) ∧ (∀ j, MemLp (dy j) 2 volume) ∧
      HasMixedWeakGradientX U dx ∧ HasMixedWeakGradientY U dy ∧
      U =ᵐ[volume.restrict O] (fun z => inner ℂ (Q.evaluation θ)
        (E.twoHolePhysicalSmoothMask c R δ (mode z))) ∧
      (fun z => Q.evaluation (V z)) =ᵐ[volume.restrict O] fine := by
  intro I T J O mode fine f mf ef w read
  letI : NormedAddCommGroup ↥(energyGraph 3 I) := fineGraphNormed I
  letI : NormedSpace ℝ ↥(energyGraph 3 I) :=
    (adjointFineGraphInner (n := 3) I).toNormedSpace
  let P := ((innerSL ℂ (Q.evaluation θ)).comp (E.twoHolePhysicalSmoothMask c R δ)).restrictScalars ℝ
  have mf' : MemLp (fun z => Q.evaluation (f z)) 2 (volume.restrict O) :=
    Q.evaluation.comp_memLp' mf
  have m : MemLp fine 2 (volume.restrict O) := MemLp.ae_eq ef mf'
  let Rgraph := T.toGraph
  have rows := m1_adjoint_fine_rows (n := 2*d+3) I Rgraph P lr m w read
  obtain ⟨U,V,dx,dy,mu,mv,mx,my,wx,wy,scalar,form⟩ := rows
  refine ⟨U,V,dx,dy,mu,mv,mx,my,wx,wy,scalar.trans ?_,form⟩
  exact ae_of_all _ fun z => congrArg (inner ℂ (Q.evaluation θ))
    (E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
      (show 2*(δ/2) ≤ δ by linarith) (mode z))

end ThermalCrystals.Ground.GroundCell
