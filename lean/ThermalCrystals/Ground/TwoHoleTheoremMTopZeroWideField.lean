import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideTransfer
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS

/-! # Test the field equation with the inverse square on a smaller receiver chart -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem field_square_on_receiver (ψ η : Cutoff 3)
    (pad : ∀ y ∈ tsupport (⇑η), ψ y = 1)
    (W L P : H →L[ℝ] H) (cancel : ∀ v, W (W (L v)) = P (P v)) :
    let D := tagMaskedColumn ψ W
    let B := tagMaskedColumn η L
    let K := P.compLpL 2 (volume : Measure Phys)
    let Y := tagCutMap (H := H) η
    D.comp (D.comp B) = Y.comp (K.comp K) := by
  intro D B K Y
  apply ContinuousLinearMap.ext
  intro v
  show D (D (B v)) = Y (K (K v))
  refine Eq.trans ?_ (tagCutMap_apply (H := H) η (K (K v))).symm
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae ψ W (D (B v)), tagMaskedColumn_ae ψ W (B v),
    tagMaskedColumn_ae η L v, cutColumn_ae η (K (K v)),
    P.coeFn_compLpL (K v), P.coeFn_compLpL v] with y h₁ h₂ h₃ hy h₄ h₅
  change D (D (B v)) y = ψ y • W (D (B v) y) at h₁
  change D (B v) y = ψ y • W (B v y) at h₂
  change B v y = η y • L (v y) at h₃
  change K (K v) y = P (K v y) at h₄
  change K v y = P (v y) at h₅
  rw [h₁, h₂, h₃, hy, h₄, h₅]
  by_cases iy : y ∈ tsupport (⇑η)
  · simp only [pad y iy, one_smul, map_smul, cancel]
  · simp only [image_eq_zero_of_notMem_tsupport iy, zero_smul, map_zero, smul_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Restrict the actual squared field test to a supported, unweighted
one. L acts only on the test. Injectivity identifies the graph test from
its kinetic value, so the form norm of the inverse never enters. -/
theorem topZero_field_to_unit (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (Ω : Set (Space n)) (ψ η : Cutoff 3) (pad : ∀ y ∈ tsupport (⇑η), ψ y = 1)
    (W L P : H →L[ℝ] H) (cancel : ∀ v, W (W (L v)) = P (P v))
    (sym : P.toLinearMap.IsSymmetric) (lift : ∃ A : F →L[ℝ] F, I.comp A = L.comp I) :
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let C := topZeroReceiverCut I inj T η
    let Y := tagCutMap (H := H) η
    let recCut := transverseMask (n := n) J C Y (topZero_receiver_cut_value I inj T η)
    let D := tagMaskedColumn ψ W
    let K := P.compLpL 2 (volume : Measure Phys)
    ∀ (A₁ A₂ : T.Carrier →L[ℝ] T.Carrier) (cp : J.comp A₁ = K.comp J)
      (cw : J.comp A₂ = D.comp J),
    let gate := transverseMask (n := n) J A₁ K cp
    let field := transverseMask (n := n) J A₂ D cw
    ∀ (w : energyGraph n J) (Rhs : Column n (Column 3 H)),
      (∀ z : energyGraph n J, InteriorEnergyTest J Ω z →
        inner ℝ w (field (field z)) = inner ℝ Rhs (energyValue J (field (field z)))) →
      ∀ t : energyGraph n J, InteriorEnergyTest J Ω t →
        inner ℝ w (recCut (gate (gate t))) =
          inner ℝ (K.compLpL 2 volume Rhs) (energyValue J (recCut (gate t))) := by
  intro J C Y recCut D K A₁ A₂ cp cw gate field w Rhs law t it
  obtain ⟨A, compat⟩ := lift
  let V := varyingTagCut I inj η A L compat T
  let U := tagMaskedColumn η L
  have cu : J.comp V = U.comp J := varyingTagCut_compatible I inj η A L compat T
  let z := transverseMask J V U cu t
  have iz : InteriorEnergyTest J Ω z := transverseMask_interior J V U cu it
  have injJ : Function.Injective J := (energyValue_injective I inj).comp T.toGraph.injective
  have commute : Y.comp K = K.comp Y :=
    ContinuousLinearMap.ext fun v => (cutColumn_compLp P η v).symm
  have square : D.comp (D.comp U) = Y.comp (K.comp K) :=
    field_square_on_receiver ψ η pad W L P cancel
  -- Same argument as before, written as explicit `Eq.trans`/`congrArg` chains:
  -- no goal-wide `simp`/`rw`/`change` runs while implicit arguments are bumped
  -- to default transparency, so every defeq check left is a successful one.
  have tvD := transverseMask_value (n := n) J A₂ D cw
  have tvU := transverseMask_value (n := n) J V U cu
  have tvK := transverseMask_value (n := n) J A₁ K cp
  have tvY := transverseMask_value (n := n) J C Y (topZero_receiver_cut_value I inj T η)
  have coincide : field (field z) = recCut (gate (gate t)) := by
    apply energyValue_injective J injJ
    calc energyValue J (field (field z))
        = D.compLpL 2 volume (D.compLpL 2 volume (U.compLpL 2 volume (energyValue J t))) :=
          (tvD (field z)).trans (congrArg (fun x : Column n (Column 3 H) => D.compLpL 2 volume x)
            ((tvD z).trans (congrArg (fun x : Column n (Column 3 H) => D.compLpL 2 volume x)
              (tvU t))))
      _ = (D.comp (D.comp U)).compLpL 2 volume (energyValue J t) :=
          (congrArg (fun x : Column n (Column 3 H) => D.compLpL 2 volume x)
            (fiber_comp U D (energyValue J t))).trans (fiber_comp (D.comp U) D (energyValue J t))
      _ = (Y.comp (K.comp K)).compLpL 2 volume (energyValue J t) :=
          congrArg (fun M : Column 3 H →L[ℝ] Column 3 H =>
            M.compLpL 2 (volume : Measure (Space n)) (energyValue J t)) square
      _ = Y.compLpL 2 volume (K.compLpL 2 volume (K.compLpL 2 volume (energyValue J t))) :=
          (fiber_comp (K.comp K) Y (energyValue J t)).symm.trans
            (congrArg (fun x : Column n (Column 3 H) => Y.compLpL 2 volume x)
              (fiber_comp K K (energyValue J t)).symm)
      _ = energyValue J (recCut (gate (gate t))) :=
          (congrArg (fun x : Column n (Column 3 H) => Y.compLpL 2 volume x)
            ((congrArg (fun x : Column n (Column 3 H) => K.compLpL 2 volume x) (tvK t).symm).trans
              (tvK (gate t)).symm)).trans (tvY (gate (gate t))).symm
  have pull : energyValue J (recCut (gate (gate t))) =
      K.compLpL 2 volume (energyValue J (recCut (gate t))) :=
    calc energyValue J (recCut (gate (gate t)))
        = Y.compLpL 2 volume (K.compLpL 2 volume (energyValue J (gate t))) :=
          (tvY (gate (gate t))).trans
            (congrArg (fun x : Column n (Column 3 H) => Y.compLpL 2 volume x) (tvK (gate t)))
      _ = K.compLpL 2 volume (Y.compLpL 2 volume (energyValue J (gate t))) :=
          (fiber_comp K Y (energyValue J (gate t))).trans
            ((congrArg (fun M : Column 3 H →L[ℝ] Column 3 H =>
              M.compLpL 2 (volume : Measure (Space n)) (energyValue J (gate t))) commute).trans
              (fiber_comp Y K (energyValue J (gate t))).symm)
      _ = K.compLpL 2 volume (energyValue J (recCut (gate t))) :=
          congrArg (fun x : Column n (Column 3 H) => K.compLpL 2 volume x) (tvY (gate t)).symm
  calc inner ℝ w (recCut (gate (gate t)))
      = inner ℝ w (field (field z)) := congrArg (fun x => inner ℝ w x) coincide.symm
    _ = inner ℝ Rhs (energyValue J (field (field z))) := law z iz
    _ = inner ℝ Rhs (K.compLpL 2 volume (energyValue J (recCut (gate t)))) :=
        congrArg (fun x : Column n (Column 3 H) => inner ℝ Rhs x)
          ((congrArg (fun x => energyValue J x) coincide).trans pull)
    _ = inner ℝ (K.compLpL 2 volume Rhs) (energyValue J (recCut (gate t))) :=
        (symmetric_column_pair K (symmetric_column_pair P sym) Rhs _).symm

end ThermalCrystals.Ground.LiftRegularity
