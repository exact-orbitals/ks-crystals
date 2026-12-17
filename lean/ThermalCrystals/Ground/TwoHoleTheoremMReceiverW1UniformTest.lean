import ThermalCrystals.Ground.LiftChartCutoff
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS

/-! # Transfer a squared field test through the weight ratio -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem ratio_tag (ψ : Cutoff 3) (D V W : H →L[ℝ] H)
    (left : V.comp D = W) (right : D.comp V = W) :
    let P := tagMaskedColumn ψ D
    let N := V.compLpL 2 (volume : Measure Phys)
    let U := tagMaskedColumn ψ W
    P.comp N = U ∧ N.comp P = U := by
  intro P N U
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    change cutColumn ψ (D.compLpL 2 volume (V.compLpL 2 volume f)) =
      cutColumn ψ (W.compLpL 2 volume f)
    rw [fiber_comp V D,right]
  · apply ContinuousLinearMap.ext
    intro f
    change V.compLpL 2 volume (cutColumn ψ (D.compLpL 2 volume f)) =
      cutColumn ψ (W.compLpL 2 volume f)
    rw [cutColumn_compLp,fiber_comp D V,left]

/-- Use two copies of the ratio on the test. The original graph,
forcing, spatial cutoff and compact test domain are unchanged. -/
theorem m1_ratio_squared_test (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (ψ : Cutoff 3) (D V W : H →L[ℝ] H) (A : F →L[ℝ] F) (act : I.comp A = V.comp I)
    (left : V.comp D = W) (right : D.comp V = W) (Ω : Set (Space n)) :
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    ∀ (u : energyGraph n J) (rhs : Column n (Column 3 H))
      (G : T.Carrier →L[ℝ] T.Carrier) (cmp : J.comp G = (tagMaskedColumn ψ D).comp J),
      let field := transverseMask (n := n) J G (tagMaskedColumn ψ D) cmp
      (∀ t : energyGraph n J, InteriorEnergyTest J Ω t →
        inner ℝ u (field (field t)) = inner ℝ rhs (energyValue J (field (field t)))) →
      ∃ (G' : T.Carrier →L[ℝ] T.Carrier) (eq : J.comp G' = (tagMaskedColumn ψ W).comp J),
        let target := transverseMask (n := n) J G' (tagMaskedColumn ψ W) eq
        ∀ t : energyGraph n J, InteriorEnergyTest J Ω t →
          inner ℝ u (target (target t)) = inner ℝ rhs (energyValue J (target (target t))) := by
  intro J u rhs G cmp field law
  let P := tagMaskedColumn ψ D
  let N := V.compLpL 2 (volume : Measure Phys)
  let U := tagMaskedColumn ψ W
  let L := T.toGraph.symm.toContinuousLinearMap.comp
    ((energyMaskMap (m := 3) I inj A V act).comp T.toGraph.toContinuousLinearMap)
  have lifted : J.comp L = N.comp J := by
    apply ContinuousLinearMap.ext
    intro f
    change energyValue I (T.toGraph (T.toGraph.symm (energyMaskMap I inj A V act (T.toGraph f)))) =
      N (energyValue I (T.toGraph f))
    exact (congrArg (energyValue I) (T.toGraph.apply_symm_apply _)).trans
      (transverseMask_value I A V act (T.toGraph f))
  have pnp : P.comp N = U ∧ N.comp P = U := ratio_tag ψ D V W left right
  have pn := pnp.1
  have np := pnp.2
  have eq : J.comp (G.comp L) = U.comp J := by
    apply ContinuousLinearMap.ext
    intro f
    have a : J (G (L f)) = P (J (L f)) := DFunLike.congr_fun cmp (L f)
    have b : J (L f) = N (J f) := DFunLike.congr_fun lifted f
    exact a.trans ((congrArg P b).trans (DFunLike.congr_fun pn (J f)))
  refine ⟨G.comp L,eq,?_⟩
  intro target t it
  let v := transverseMask (n := n) J L N lifted
  have member : InteriorEnergyTest J Ω (v (v t)) :=
    transverseMask_interior J L N lifted (transverseMask_interior J L N lifted it)
  have ji : Function.Injective J := (energyValue_injective I inj).comp T.toGraph.injective
  have same : field (field (v (v t))) = target (target t) := by
    apply energyValue_injective J ji
    simp only [field,v,target,transverseMask_value]
    change P.compLpL 2 volume (P.compLpL 2 volume
      (N.compLpL 2 volume (N.compLpL 2 volume (energyValue J t)))) =
      U.compLpL 2 volume (U.compLpL 2 volume (energyValue J t))
    have pnY (y : Column n (Column 3 H)) : P.compLpL 2 volume (N.compLpL 2 volume y) = U.compLpL 2 volume y :=
      (fiber_comp N P y).trans (congrArg (fun T => T.compLpL 2 volume y) pn)
    have npY (y : Column n (Column 3 H)) : N.compLpL 2 volume (P.compLpL 2 volume y) = U.compLpL 2 volume y :=
      (fiber_comp P N y).trans (congrArg (fun T => T.compLpL 2 volume y) np)
    let x := N.compLpL 2 volume (energyValue J t)
    exact (congrArg (P.compLpL 2 volume) ((pnY x).trans (npY x).symm)).trans
      ((pnY (P.compLpL 2 volume x)).trans (congrArg (U.compLpL 2 volume) (pnY (energyValue J t))))
  exact (congrArg (fun s => inner ℝ u s = inner ℝ rhs (energyValue J s)) same).mp (law (v (v t)) member)

end ThermalCrystals.Ground.LiftRegularity
