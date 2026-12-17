import ThermalCrystals.Ground.LiftSecondTagForm
import ThermalCrystals.Ground.LiftPhysicalDriftSource

/-! # Build one receiver graph from the tested X rows -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.LiftRegularity

open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private rowsOf gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

variable {n m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem topZero_probe_ext {u v : Column m H}
    (eq : ∀ (φ : Space m → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ),
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      probe b u = probe b v) : u = v := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp u).locallyIntegrable (by norm_num))
    ((Lp.memLp v).locallyIntegrable (by norm_num))
  intro φ hφ cφ
  simpa only [probe_apply] using eq φ hφ cφ

private abbrev topZeroGraphInner (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)

attribute [local instance] topZeroGraphInner

/-- The graph has the physical half in its gradient pairing. Its
adjoints assemble the same half before the receiver test is chosen. -/
private def graphColumn (I : F →L[ℝ] H) (T : Column m (Column n F))
    (X : Fin n → Column m (Column n H)) : Column m (energyGraph n I) :=
  let R : Column n F →L[ℝ] energyGraph n I := (energyTransverse (n := n) I).adjoint
  let P (i : Fin n) : Column n H →L[ℝ] energyGraph n I := (energyGradient I i).adjoint
  R.compLpL (σ := RingHom.id ℝ) 2 (volume : Measure (Space m)) T +
    (1 / 2 : ℝ) • ∑ i : Fin n,
      (P i).compLpL (σ := RingHom.id ℝ) 2 (volume : Measure (Space m)) (X i)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 950000 in
private theorem graphColumn_test (I : F →L[ℝ] H) (T : Column m (Column n F))
    (X : Fin n → Column m (Column n H)) {φ : Space m → ℝ} (b : MemLp φ 2 volume)
    (weak : HasHilbertWeakGradientN (n := n) (H := H)
        (I.compLpL 2 (volume : Measure (Space n)) (probe (H := Column n F) b T))
        (fun i => ⇑(probe (H := Column n H) b (X i)))) :
    probe (H := energyGraph n I) b (graphColumn I T X) =
      energyOf I (probe b T) (fun i => probe b (X i)) weak := by
  apply ext_inner_right ℝ
  intro t
  let w := energyOf I (probe b T) (fun i => probe b (X i)) weak
  have tr : energyTransverse I w = probe b T := rfl
  have dx (i : Fin n) : energyGradient I i w = probe b (X i) :=
    gradient_rowsOf (probe b T) (fun i => probe b (X i)) i
  change _ = inner ℝ w t
  rw [energy_inner I w t]
  simp only [graphColumn, map_add, map_smul, map_sum, probe_fiber]
  simp only [inner_add_left, adjoint_inner_left, tr, dx]
  let v : Fin n → energyGraph n I := fun i =>
    (energyGradient I i).adjoint (probe (H := Column n H) b (X i))
  refine congrArg (fun s : ℝ => inner ℝ (probe (H := Column n F) b T)
    (energyTransverse (n := n) I t) + s) ?_
  refine (real_inner_smul_left (∑ i, v i) t (1 / 2 : ℝ)).trans ?_
  refine congrArg (fun s : ℝ => (1 / 2 : ℝ) * s) ?_
  refine (sum_inner (𝕜 := ℝ) Finset.univ v t).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    adjoint_inner_left (energyGradient I i) t (probe (H := Column n H) b (X i))

/-- Construct the receiver-outer graph from a form column and two
kinetic gradients. The X derivative is tested only after contraction
in y. No simultaneous pointwise choice for all X tests is needed. -/
theorem topZero_graph_of_tested_rows (I : F →L[ℝ] H) (T : Column m (Column n F))
    (X : Fin n → Column m (Column n H)) (Y : Fin m → Column m (Column n H))
    (wx : ∀ (φ : Space m → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ),
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      HasHilbertWeakGradientN (n := n) (H := H)
        (I.compLpL 2 (volume : Measure (Space n)) (probe (H := Column n F) b T))
        (fun i => ⇑(probe (H := Column n H) b (X i))))
    (wy : HasHilbertWeakGradientN (n := m) (H := Column n H)
      ((I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume T) (fun j => Y j)) :
    let J := energyValue (n := n) I
    ∃ w : energyGraph m J,
      (energyTransverse (n := n) I).compLpL 2 (volume : Measure (Space m))
        (energyTransverse (n := m) J w) = T ∧
      (∀ i : Fin n, (energyGradient I i).compLpL 2 (volume : Measure (Space m))
        (energyTransverse (n := m) J w) = X i) ∧
      (∀ j : Fin m, energyGradient (n := m) J j w = Y j) := by
  intro J
  let U := graphColumn I T X
  have tr : (energyTransverse (n := n) I).compLpL 2 (volume : Measure (Space m)) U = T := by
    apply topZero_probe_ext
    intro φ hφ cφ b
    refine (probe_fiber (energyTransverse (n := n) I) b U).trans ?_
    exact (congrArg (energyTransverse (n := n) I)
      (graphColumn_test I T X b (wx φ hφ cφ))).trans rfl
  have dx (i : Fin n) : (energyGradient I i).compLpL 2 volume U = X i := by
    apply topZero_probe_ext
    intro φ hφ cφ b
    refine (probe_fiber (energyGradient I i) b U).trans ?_
    exact (congrArg (energyGradient I i)
      (graphColumn_test I T X b (wx φ hφ cφ))).trans
        (gradient_rowsOf (probe b T) (fun k => probe b (X k)) i)
  have ev : J.compLpL 2 volume U =
      (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume T := by
    let L := I.compLpL 2 (volume : Measure (Space n))
    exact (fiber_comp (n := m) (energyTransverse (n := n) I) L U).symm.trans
      (congrArg (L.compLpL 2 volume) tr)
  rw [← ev] at wy
  exact ⟨energyOf (n := m) J U Y wy, tr, dx, fun j => gradient_rowsOf U Y j⟩

end ThermalCrystals.Ground.LiftRegularity
