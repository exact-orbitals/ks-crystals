import ThermalCrystals.Ground.LiftColumnFactor
import ThermalCrystals.Ground.LiftGraphRead
import ThermalCrystals.Ground.FirstLiftFluxGraph

/-! # Membership in the varying graph after fixing the form and Cartesian rows -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H F E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

attribute [local instance] GraphTransport.graphInner

/-- Pull a column back along a chart and then add its weak rows.
The argument uses only the chart equivalence, independently of
the construction of the source column. -/
theorem energyGraph_via (V : F →L[ℝ] H) (R : E ≃L[ℝ] F)
    (u : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (lift : ∃ w : Column n F, V.compLpL 2 volume w = u) :
    let J := V.comp R.toContinuousLinearMap
    ∃ z : energyGraph n J, energyValue J z = u := by
  intro J
  obtain ⟨w, read⟩ := lift
  let t := R.symm.toContinuousLinearMap.compLpL 2 volume w
  have e : J.compLpL 2 volume t = u :=
    (ColumnTransport.factor (n := n) R.symm.toContinuousLinearMap J V
      (fun z => congrArg V (R.apply_symm_apply z).symm) w).symm.trans read
  obtain ⟨z, _, value, _⟩ := energyGraph_of_rows J t u g e weak
  exact ⟨z, value⟩

/-- Once the form preimage and weak X rows are in L², exactly the
receiver gradient in the kinetic space remains. The comparison is
the actual equivalence of the varying chart with its reference graph. -/
theorem firstLift_seed_graph_iff (I : F →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (q : Column n (Column 3 F)) (u : Column n (Column 3 H))
    (g : Fin n → Column n (Column 3 H))
    (eq : ∀ᵐ x ∂volume, I.compLpL 2 volume (q x) = u x)
    (hx : HasHilbertWeakGradientN u (fun i => g i)) :
    let J := (energyValue (n := 3) I).comp R.toContinuousLinearMap
    (∃ z : energyGraph n J, energyValue J z = u) ↔
      ∃ v : Fin 3 → Column n (Column 3 H),
        ∀ᵐ x ∂volume, HasHilbertWeakGradientN (u x) (fun i => v i x) := by
  intro J
  constructor
  · rintro ⟨z, value⟩
    let t := energyTransverse J z
    have read : u = J.compLpL 2 volume t := value.symm.trans (energyValue_apply J z)
    let L := fun i : Fin 3 => (energyGradient (n := 3) I i).comp R.toContinuousLinearMap
    refine ⟨fun i => (L i).compLpL 2 volume t,?_⟩
    filter_upwards [J.coeFn_compLpL t,ae_all_iff.mpr (fun i => (L i).coeFn_compLpL t)]
      with x e a
    have hit : u x = energyValue I (R (t x)) :=
      (congrArg (fun a : Column n (Column 3 H) => a x) read).trans e
    rw [hit]
    have id : (fun i => ⇑((L i).compLpL 2 volume t x)) =
        (fun i => ⇑(energyGradient I i (R (t x)))) := by
      funext i
      exact congrArg (fun f : Column 3 H => ⇑f) (a i)
    rw [id]
    exact energyValue_gradient I (R (t x))
  · rintro ⟨v,h⟩
    exact energyGraph_via (n := n) (energyValue (n := 3) I) R u g hx
      (firstLift_seed_column (n := n) I q u v eq h)

end ThermalCrystals.Ground.LiftRegularity
