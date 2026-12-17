import ThermalCrystals.Ground.LiftGraphRead
import ThermalCrystals.Ground.LiftWeightedIMS

/-! # An L² column of kinetic receiver graphs from almost-everywhere weak rows -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Use one form column and three kinetic rows. Only the kinetic
specialization has the same space for all four inputs. -/
private def firstLiftRowsMap (R : F →L[ℝ] Y) (P : Fin 3 → H →L[ℝ] Y)
    (u : Column n F) (v : Fin 3 → Column n H) : Column n Y :=
  R.compLpL 2 volume u + (1/2 : ℝ) • ∑ l, (P l).compLpL 2 volume (v l)

private theorem firstLift_rows_ae (R : F →L[ℝ] Y) (P : Fin 3 → H →L[ℝ] Y)
    (u : Column n F) (v : Fin 3 → Column n H) :
    ∀ᵐ x ∂volume, firstLiftRowsMap R P u v x =
      R (u x) + (1/2 : ℝ) • ∑ l, P l (v l x) := by
  let a := fun l => (P l).compLpL 2 volume (v l)
  filter_upwards [Lp.coeFn_add (R.compLpL 2 volume u) ((1/2 : ℝ) • ∑ l, a l),
    R.coeFn_compLpL u,Lp.coeFn_smul (1/2 : ℝ) (∑ l, a l),Lp.coeFn_finsetSum Finset.univ a,
    ae_all_iff.mpr (fun l => (P l).coeFn_compLpL (v l))] with x e h s t k
  unfold firstLiftRowsMap
  simp only [a] at e s t
  rw [e,Pi.add_apply,h,s,Pi.smul_apply,t,Finset.sum_apply]
  exact congrArg (fun z => R (u x) + (1/2 : ℝ) • z) (Finset.sum_congr rfl (fun l _ => k l))

/-- The weighted inner product determines reconstruction from the
four projections, in any Hilbert space with this inner product law. -/
private theorem adjoint_rows_reconstruct (R : Y →L[ℝ] F) (P : Fin 3 → Y →L[ℝ] H)
    (law : ∀ z t : Y, inner ℝ z t = inner ℝ (R z) (R t) +
      (1/2 : ℝ) * ∑ i, inner ℝ (P i z) (P i t))
    (q : F) (v : Fin 3 → H) (z : Y) (tr : R z = q) (grad : ∀ i, P i z = v i) :
    R.adjoint q + (1/2 : ℝ) • ∑ i, (P i).adjoint (v i) = z := by
  apply ext_inner_right ℝ
  intro t
  rw [inner_add_left, real_inner_smul_left, sum_inner, adjoint_inner_left, law z t, tr]
  simp only [adjoint_inner_left, grad]

/-- The adjoint sum is the graph witness, by testing against every
graph vector. Read its projections using that single equality. -/
private theorem firstLift_rows_read (I : F →L[ℝ] H) (q : Column 3 F) (u : Column 3 H)
    (v : Fin 3 → Column 3 H) (eq : I.compLpL 2 volume q = u)
    (weak : HasHilbertWeakGradientN u (fun i => v i))
    (w : energyGraph 3 I)
    (row : w = (energyTransverse (n := 3) I).adjoint q +
      (1/2 : ℝ) • ∑ i, (energyGradient (n := 3) I i).adjoint (v i)) :
    energyValue I w = u ∧ ∀ i, energyGradient I i w = v i := by
  obtain ⟨z, tr, value, grad⟩ := energyGraph_of_rows I q u v eq weak
  have same := row.trans (adjoint_rows_reconstruct (energyTransverse (n := 3) I)
    (energyGradient (n := 3) I) (energy_inner (n := 3) I) q v z tr grad)
  exact ⟨(congrArg (energyValue (n := 3) I) same).trans value,
    fun i => (congrArg (energyGradient (n := 3) I i) same).trans (grad i)⟩

/-- Pointwise reconstruction identifies both projections of one L²
column. The varying form and identity inclusion share this argument. -/
private theorem firstLift_column_rows (I : F →L[ℝ] H)
    (q : Column n (Column 3 F)) (u : Column n (Column 3 H))
    (v : Fin 3 → Column n (Column 3 H))
    (eq : ∀ᵐ x ∂volume, I.compLpL 2 volume (q x) = u x)
    (weak : ∀ᵐ x ∂volume, HasHilbertWeakGradientN (u x) (fun i => v i x)) :
    let R := (energyTransverse (n := 3) I).adjoint
    let P := fun i : Fin 3 => (energyGradient (n := 3) I i).adjoint
    let w := firstLiftRowsMap R P q v
    (energyValue (n := 3) I).compLpL 2 volume w = u ∧
      ∀ i, (energyGradient (n := 3) I i).compLpL 2 volume w = v i := by
  intro R P w
  have read : ∀ᵐ x ∂volume, energyValue (n := 3) I (w x) = u x ∧
      ∀ i, energyGradient (n := 3) I i (w x) = v i x := by
    filter_upwards [eq, weak, firstLift_rows_ae R P q v] with x hx hgrad row
    exact firstLift_rows_read I (q x) (u x) (fun i => v i x) hx hgrad (w x) row
  constructor
  · exact Lp.ext (((energyValue (n := 3) I).coeFn_compLpL w).trans (read.mono fun _ h => h.1))
  · intro i
    exact Lp.ext (((energyGradient (n := 3) I i).coeFn_compLpL w).trans (read.mono fun _ h => h.2 i))

/-- A form preimage and its three ambient weak rows supply a graph
preimage without bounds on differences of the form column. -/
theorem firstLift_seed_column (I : F →L[ℝ] H)
    (q : Column n (Column 3 F)) (u : Column n (Column 3 H))
    (v : Fin 3 → Column n (Column 3 H))
    (eq : ∀ᵐ x ∂volume, I.compLpL 2 volume (q x) = u x)
    (weak : ∀ᵐ x ∂volume, HasHilbertWeakGradientN (u x) (fun i => v i x)) :
    ∃ w : Column n (energyGraph 3 I), (energyValue (n := 3) I).compLpL 2 volume w = u :=
  ⟨_, (firstLift_column_rows I q u v eq weak).1⟩

end ThermalCrystals.Ground.LiftRegularity
