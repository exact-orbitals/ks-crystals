import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0RootCost

/-! # Retain the exact projected empty remainder before hiding the W₁ witness -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private principal_mask from ThermalCrystals.Ground.LiftPrincipalSecondTag
open private tower_mask_drift from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource

variable {d : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Here P is the unit W₁ gate and M is the inner J₀ observation.
G is exactly the remainder in m1_tower_empty_entry. The external
G2 box is separate and the dual remainder is zero. -/
theorem m2_receiver_root_remainder (hn : 2 < N)
    (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (L : F →L[ℝ] F) (P : H →L[ℝ] H) (act : I.comp L = P.comp I)
    (χ : Cutoff N) (ω : Cutoff 3) (κ ζ c : ℝ)
    {V : Space N × Phys → F} (mV : MemLp V 2 volume)
    {U : List (Fin N) → List (Fin 3) → Space N × Phys → H}
    (jet : IsMixedSobolevJet (d+3) 2 U)
    {C : ℝ} (hC : 0 ≤ C) (cap : mixedJetNormSq U (d+3) 2 ≤ C^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure (Space N × Phys)),
      U [] [] z = t (‖z.1‖,z.2))
    {O : Set (Space N × Phys)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑ω) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] U [] []) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    let Y := tagCutMap (H := H) ω
    let K := P.compLpL 2 (volume : Measure Phys)
    let E := (topZeroChartErrorMap I ω).comp R
    let D := topZeroReceiverCut I inj T ω
    let cut := transverseMask (n := N) J D Y (topZero_receiver_cut_value I inj T ω)
    ∀ (A : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp A = K.comp J),
    let gate := transverseMask (n := N) J A K cmp
    ∀ (w : energyGraph N J),
      (∀ᵐ x ∂(volume : Measure (Space N)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑ω) → energyValue J (gate w) x y = U [] [] (x,y)) →
      let kin := originalDriftForcing J κ (fun _ => 0) w +
        ((principalSecondTag I ζ c).comp R).compLpL 2 volume (energyTransverse J w)
      let rhs := Y.compLpL 2 volume (K.compLpL 2 volume kin) -
        K.compLpL 2 volume (E.compLpL 2 volume (energyTransverse J w))
      let G := cutColumn χ rhs - K.compLpL 2 volume (chartError J χ (cut w))
      ∀ (M : Column 3 H →L[ℝ] Column 3 H), ‖M‖ ≤ 1 →
      TopZeroHasRows (d+2) (M.compLpL 2 volume G) (m2ReceiverRootCost χ ω κ ζ c C) := by
  intro R J Y K E D cut A cmp gate w read kin rhs G M hm
  have jinj : Function.Injective J := (energyValue_injective I inj).comp T.toGraph.injective
  have graph (z : T.Carrier) : R (A z) = transverseMask I L P act (R z) := by
    apply energyValue_injective I inj
    rw [transverseMask_value]
    exact DFunLike.congr_fun cmp z
  let Q := (principalSecondTag I ζ c).comp R
  have eqQ : Q.comp A = K.comp Q := ContinuousLinearMap.ext fun z => by
    change principalSecondTag I ζ c (R (A z)) = K (principalSecondTag I ζ c (R z))
    rw [graph,principal_mask] <;> rfl
  have eqE : E.comp A = K.comp E := ContinuousLinearMap.ext fun z => by
    change topZeroChartErrorMap I ω (R (A z)) = K (topZeroChartErrorMap I ω (R z))
    rw [graph]
    exact (topZeroChartErrorMap_apply I ω _).trans ((chartError_masked I L P act ω (R z)).symm.trans
      (congrArg K (topZeroChartErrorMap_apply I ω (R z)).symm))
  have move (S : T.Carrier →L[ℝ] Column 3 H) (e : S.comp A = K.comp S) :
      S.compLpL 2 volume (energyTransverse J (gate w)) =
        K.compLpL 2 volume (S.compLpL 2 volume (energyTransverse J w)) := by
    exact (congrArg (S.compLpL 2 volume) (transverseMask_transverse J A K cmp w)).trans
      ((fiber_comp A S _).trans ((congrArg (fun X => X.compLpL 2 volume (energyTransverse J w)) e).trans
        (fiber_comp S K _).symm))
  have force : originalDriftForcing J κ (fun _ => 0) (gate w) +
      Q.compLpL 2 volume (energyTransverse J (gate w)) = K.compLpL 2 volume kin := by
    have x : originalDriftForcing J κ (fun _ => 0) (gate w) =
        K.compLpL 2 volume (originalDriftForcing J κ (fun _ => 0) w) :=
      tower_mask_drift hn J A K cmp κ w
    exact (congrArg₂ (· + ·) x (move Q eqQ)).trans ((K.compLpL 2 volume).map_add _ _).symm
  have comm : K.comp Y = Y.comp K := ContinuousLinearMap.ext fun v => cutColumn_compLp P ω v
  have commute : cut (gate w) = gate (cut w) := by
    apply energyValue_injective J jinj
    simp only [cut,gate,transverseMask_value]
    exact (fiber_comp K Y _).trans ((congrArg (fun X => X.compLpL 2 volume (energyValue J w)) comm.symm).trans
      (fiber_comp Y K _).symm)
  have rows := m2_receiver_root_cost hn I inj T χ ω κ ζ c mV jet hC cap rad hO sub bottom (gate w) read
  change TopZeroHasRows (d+2) (cutColumn χ (Y.compLpL 2 volume
    (originalDriftForcing J κ (fun _ => 0) (gate w) + Q.compLpL 2 volume (energyTransverse J (gate w))) -
    E.compLpL 2 volume (energyTransverse J (gate w))) - chartError J χ (cut (gate w))) _ at rows
  have error : chartError J χ (gate (cut w)) = K.compLpL 2 volume (chartError J χ (cut w)) :=
    (chartError_masked J A K cmp χ (cut w)).symm
  have eqG : cutColumn χ (Y.compLpL 2 volume
      (originalDriftForcing J κ (fun _ => 0) (gate w) + Q.compLpL 2 volume (energyTransverse J (gate w))) -
      E.compLpL 2 volume (energyTransverse J (gate w))) - chartError J χ (cut (gate w)) = G :=
    congrArg₂ (· - ·)
      (congrArg (cutColumn χ) (congrArg₂ (· - ·) (congrArg (Y.compLpL 2 volume) force) (move E eqE)))
      ((congrArg (chartError J χ) commute).trans error)
  have cost : TopZeroHasRows (d+2) G (m2ReceiverRootCost χ ω κ ζ c C) :=
    (congrArg (fun X => TopZeroHasRows (d+2) X (m2ReceiverRootCost χ ω κ ζ c C)) eqG).mp rows
  simpa only [one_mul] using topZero_rows_fiber M hm cost

end ThermalCrystals.Ground.LiftRegularity
