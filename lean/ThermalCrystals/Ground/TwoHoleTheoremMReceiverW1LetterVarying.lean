import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRead
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterXDrift

/-! # The measured first receiver row inside the varying form -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private weak_on_open from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem letter_grad (I : Q →L[ℝ] H) (P : H →L[ℝ] H)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (J : F →L[ℝ] H) (u : energyGraph 3 I) (v : energyGraph 3 J)
    (h : P.compLpL 2 volume (energyValue I u) = energyValue J v) (i : Fin 3) :
    P.compLpL 2 volume (energyGradient I i u) = energyGradient J i v := by
  have weak := weakGradient_fiber P (energyValue I u) (fun j => energyGradient I j u)
    (energyValue_gradient I u)
  have eq : ⇑(P.compLpL 2 volume (energyValue I u)) =ᵐ[volume.restrict univ]
      ⇑(energyValue J v) :=
    Filter.EventuallyEq.of_eq (congrArg (fun f : Column 3 H => (⇑f : Phys → H)) h)
  apply Lp.ext
  simpa only [Measure.restrict_univ] using weak_on_open isOpen_univ weak (energyValue_gradient J v) eq i

/-- Take the representation from T.represents. Only the kinetic part
shares the two gates between the two arguments. The form term keeps
its twice-gated test exactly as in m1_letter_form. -/
theorem m1_letter_varying (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (B₀ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (pair : ∀ u v : E, inner ℝ u v = secondTagVaryingPair I B₀ (R u) (R v))
    (A : E →L[ℝ] E) (P : H →L[ℝ] H) («ω» : Cutoff 3)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    (W : Column n (energyGraph 3 IdH))
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ) (θ : Q) :
    let J := (energyValue (n := 3) I).comp R.toContinuousLinearMap
    let K := P.compLpL 2 (volume : Measure Phys)
    let z := R.symm (yGraphTest I ψ sy cy θ)
    let t := yGraphTest IdH ψ sy cy (P (I θ))
    let V := (energyValue (n := 3) IdH).compLpL 2 volume W
    J.comp A = K.comp J → K.toLinearMap.IsSymmetric →
    ∀ w : energyGraph n J,
      K.compLpL 2 volume (energyValue J w) = (tagCutMap «ω»).compLpL 2 volume V →
      let u := probe (H := E) b (energyTransverse J w)
      inner ℝ u (A (A z)) =
        inner ℝ (secondTagFormAction B₀ (energyTransverse I (R u)))
          (energyTransverse I (R (A (A z)))) +
        (1/2:ℝ) * ∑ i, inner ℝ (energyGradient IdH i (cutEnergy IdH «ω» (probe (H := energyGraph 3 IdH) b W)))
          (energyGradient IdH i t) := by
  intro J K z t V cmp sym w val u
  have test : energyValue I (R (A z)) = energyValue IdH t := by
    apply Lp.ext
    have rep := (m1_flux_test I R A P «ω» sy cy θ cmp).1
    exact rep.trans (yGraphTest_value IdH ψ sy cy (P (I θ))).symm
  have moved : K (energyValue I (R u)) =
      energyValue IdH (cutEnergy IdH «ω» (probe (H := energyGraph 3 IdH) b W)) := by
    have e : J u = probe (H := Column 3 H) b (energyValue J w) :=
      (ColumnTransport.probe_map J b (energyTransverse J w)).symm
    exact (DFunLike.congr_arg K e).trans ((ColumnTransport.probe_map K b _).symm.trans
      ((DFunLike.congr_arg (probe (H := Column 3 H) b) val).trans
        ((ColumnTransport.probe_map (tagCutMap (H := H) «ω») b V).trans
          ((congrArg (cutColumn «ω») (ColumnTransport.probe_map (energyValue (n := 3) IdH) b W)).trans
            (cutEnergy_value IdH «ω» _).symm))))
  have fixed : K (energyValue I (R (A z))) = energyValue I (R (A (A z))) :=
    (DFunLike.congr_fun cmp (A z)).symm
  have grad (i : Fin 3) : energyGradient I i (R (A z)) = energyGradient IdH i t := by
    have h : ⇑(energyValue I (R (A z))) =ᵐ[volume.restrict univ] ⇑(energyValue IdH t) :=
      Filter.EventuallyEq.of_eq (congrArg (fun f : Column 3 H => (⇑f : Phys → H)) test)
    apply Lp.ext
    simpa only [Measure.restrict_univ] using weak_on_open isOpen_univ
      (energyValue_gradient I (R (A z))) (energyValue_gradient IdH t) h i
  have row (i : Fin 3) : K (energyGradient I i (R u)) =
      energyGradient IdH i (cutEnergy IdH «ω» (probe (H := energyGraph 3 IdH) b W)) :=
    letter_grad I P IdH (R u) (cutEnergy IdH «ω» (probe (H := energyGraph 3 IdH) b W)) moved i
  have twice (i : Fin 3) : K (energyGradient I i (R (A z))) =
      energyGradient I i (R (A (A z))) := letter_grad I P I (R (A z)) (R (A (A z))) fixed i
  exact (pair u (A (A z))).trans (congrArg (fun s : ℝ =>
    inner ℝ (secondTagFormAction B₀ (energyTransverse I (R u))) (energyTransverse I (R (A (A z)))) +
      (1/2:ℝ) * s) (Finset.sum_congr rfl fun i _ =>
        (congrArg (fun r : Column 3 H => inner ℝ (energyGradient I i (R u)) r) (twice i).symm).trans
          ((sym _ _).symm.trans (congrArg₂ (fun r q : Column 3 H => inner ℝ r q) (row i) (grad i)))))

end ThermalCrystals.Ground.LiftRegularity
