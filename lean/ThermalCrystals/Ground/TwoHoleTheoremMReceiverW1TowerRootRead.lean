import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Root
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideField
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetter
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPairEntry
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphForm

/-! # Read the sharp graph in the retained field and count families -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport AxisBootstrap LiftRegularity GateKinetic ColumnEngine TransverseDomain
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N₂" => (M.q*l^(3:ℕ)-(2:ℕ))
local notation "K" => ColumnSpace' S N₂

/-- At the empty word, both observations absorb the fine graph mask.
They are read directly on the product ball, before either spatial cut. -/
theorem m1_window_root_read (hN : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ o : ℝ)
    (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    {δ L r rW A : ℝ} (hδ : 0 < δ) (lr : L ≤ r) (lw : L ≤ rW)
    (d : ℕ) (i : Fin (2*d+1)) (t : TwoHoleWeightW1)
    {U : List (Fin (2*d+3)) → List (Fin 3) → Chart d → K}
    (u : Column (2*d+3) (Column 3 K)) :
    let mode := E.twoHoleLiftedMode hN c R Z ζ d i
    let W := fun t => ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t)).restrictScalars ℝ
    M1TowerWide (d := d) rW A (fun z => W t (mode z)) U →
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), x ∈ ball 0 r →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
        u x y = E.twoHolePhysicalSmoothMask c R (δ/2) (mode (x,y))) →
    ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → W t (u x y) = U [] [] (x,y) := by
  intro mode W jet read
  let J₀ := E.twoHolePhysicalSmoothMask c R δ
  let M₀ := E.twoHoleWeightW1Mul μ c R Z ζ (o+ρ) t
  have eq (x : K) : W t x = M₀ (J₀ x) :=
    (E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ (o+ρ) δ t x).symm
  have root : U [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)] (fun z => W t (mode z)) :=
    ae_mono (Measure.restrict_mono_set volume (ball_subset_ball lw)) jet.2.2
  rw [EventuallyEq,ae_restrict_iff' measurableSet_ball,Measure.volume_eq_prod] at root
  filter_upwards [read,Measure.ae_ae_of_ae_prod root] with x h a
  by_cases hx : x ∈ ball (0 : PartialWaveSpace d) L
  · filter_upwards [h (ball_subset_ball lr hx),a] with y m b _ hy
    have xy : (x,y) ∈ ball (0 : Chart d) L := by
      rw [mem_ball_zero_iff,Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp hy)
    have same : J₀ (u x y) = J₀ (mode (x,y)) :=
      (congrArg J₀ (m (ball_subset_ball lr hy))).trans
        (E.twoHolePhysicalSmoothMask_comp_of_two_le c R (half_pos hδ)
          (show 2*(δ/2) ≤ δ by linarith) (mode (x,y)))
    exact (eq _).trans ((congrArg M₀ same).trans ((eq _).symm.trans (b xy).symm))
  · exact ae_of_all _ fun _ h => (hx h).elim

/-- A point of the product ball has both coordinates in the ball. -/
private theorem ball_prod_zero {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    {x : α} {y : β} {L : ℝ} (h : (x,y) ∈ ball (0 : α × β) L) : x ∈ ball 0 L ∧ y ∈ ball 0 L := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at h
  exact ⟨mem_ball_zero_iff.mpr h.1, mem_ball_zero_iff.mpr h.2⟩

/-- The reference graph and the x-graph form, composed over abstract Hilbert
spaces: a graph element read on a product set gives a global column there. -/
private theorem column_of_reference {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) ⊤ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    {D : ℝ} (hD : 1 ≤ D)
    (bounds : ∀ᵐ y ∂volume, ∀ z : F, (1/D) * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z ∧
      inner ℝ (B y z) z ≤ D * ‖z‖ ^ 2)
    (u : energyGraph n ((energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap))
    {O : Set (Space n × Phys)} (hO : MeasurableSet O)
    {g : Space n × Phys → H} (hg : MemLp g 2 volume)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys), (x,y) ∈ O →
      energyValue (n := n) ((energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap) u x y =
        g (x,y)) :
    ∃ q : Space n × Phys → F, MemLp q 2 volume ∧ (fun z => I (q z)) =ᵐ[volume.restrict O] g := by
  refine (topZero_reference_graph I B T hD bounds u).elim fun v hv => ?_
  refine (topZero_form_of_x_graph I v hO hg ?_).elim fun q hq => ⟨q, hq.1, hq.2.2⟩
  rw [hv.1]
  exact read

set_option backward.isDefEq.respectTransparency false in
/-- Recover the global Q column for the empty kinetic estimate from the
gated graph. The size of this representative never enters the estimate. -/
theorem PhysicalSecondTagFields.m1_window_root_column {Γ : GroundCell M l hl}
    {hN' : M.q*l^3 = N₂+2} {green : GreenLocalRepresentative S Γ.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN' green X Y σ C}
    (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a) (hD : 1 ≤ D)
    {d : ℕ} {L : ℝ} (P K₀ : K →L[ℝ] K) {f : Chart d → K} (mf : MemLp f 2 volume) :
    let I := Q.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let H := P.compLpL 2 (volume : Measure Phys)
    ∀ (A : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp A = H.comp J) (w : energyGraph (2*d+3) J),
    let gate := transverseMask (n := 2*d+3) J A H cmp
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → P (energyValue J w x y) = K₀ (f (x,y))) →
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → energyValue J (gate w) x y = K₀ (f (x,y))) ∧
    ∃ q : Chart d → Q.Carrier, MemLp q 2 volume ∧
      (fun z => I (q z)) =ᵐ[volume.restrict (ball 0 L)] (fun z => K₀ (f z)) := by
  intro I T J H A cmp w gate obs
  have val : energyValue J (gate w) = H.compLpL 2 volume (energyValue J w) :=
    transverseMask_value (n := 2*d+3) J A H cmp w
  have read : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ ball 0 L → y ∈ ball 0 L → energyValue J (gate w) x y = K₀ (f (x,y)) :=
    (topZero_double_map_ae P (energyValue J w)).mp (obs.mono fun x b a => (a.and b).mono
      fun y he hx hy => (congrArg (fun g : Column (2*d+3) (Column 3 K) => g x y) val).trans
        (he.1.trans (he.2 hx hy)))
  have pass : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)), ∀ᵐ y ∂(volume : Measure Phys),
      (x,y) ∈ ball (0 : Chart d) L → energyValue J (gate w) x y = K₀ (f (x,y)) :=
    read.mono fun x e => e.mono fun y h xy => h (ball_prod_zero xy).1 (ball_prod_zero xy).2
  exact ⟨read, column_of_reference (n := 2*d+3) I (F.lp 0 Fin.elim0) T hD (F.lp_comparison ha)
    (gate w) measurableSet_ball (K₀.comp_memLp' mf) pass⟩

end ThermalCrystals.Ground.GroundCell
