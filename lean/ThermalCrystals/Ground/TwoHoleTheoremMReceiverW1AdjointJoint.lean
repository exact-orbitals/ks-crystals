import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Read
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.LiftWeakMatrixTests

/-! # Joint weak tests of the existing fine empty graph -/

noncomputable section
open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
universe u v

namespace ThermalCrystals.Ground.LiftRegularity
open private dir_eq_sum from ThermalCrystals.Ground.HilbertSobolevCutoff

variable {n : ℕ} {H : Type v} {Q : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
local notation "Z" => Space n × Phys

set_option maxHeartbeats 950000 in
/-- The converse of SliceTransport.gradient for square integrable representatives.
The test can depend jointly on X and y. -/
theorem m1_adjoint_joint_x {f : Z → H} {g : Fin n → Z → H}
    (mf : MemLp f 2 volume) (mg : ∀ i, MemLp (g i) 2 volume)
    (hw : HasHilbertWeakGradientN (topZeroSlices f) (fun i => topZeroSlices (g i))) :
    HasMixedWeakGradientX f g := by
  intro φ s c v
  let e := fun i : Fin n => EuclideanSpace.single i (1:ℝ)
  let p := fun (i : Fin n) (z : Z) => fderiv ℝ φ z (e i,0)
  have der (z : Z) : fderiv ℝ φ z (v,0) = ∑ i, v i * p i z := by
    have d (w : Space n) : fderiv ℝ (fun x => φ (x,z.2)) z.1 w = fderiv ℝ φ z (w,0) := by
      have h := (s.differentiable (by simp) (z.1,z.2)).hasFDerivAt.comp z.1
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
      exact congrArg (fun L : Space n →L[ℝ] ℝ => L w) h.fderiv
    rw [← d,dir_eq_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun t => v i * t) (d (e i))
  have lhs (i) : Integrable (fun z => v i • (p i z • f z)) :=
    ((mf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((s.continuous_fderiv (by simp)).clm_apply continuous_const) (c.fderiv_apply ℝ (e i,0))).smul (v i)
  have rhs (i) : Integrable (fun z => v i • (φ z • g i z)) :=
    (((mg i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      s.continuous c).smul (v i)
  have rearrange (z : Z) : φ z • ∑ i, v i • g i z = ∑ i, v i • (φ z • g i z) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have coord (i) : (∫ z, p i z • f z) = -∫ z, φ z • g i z :=
    SliceTransport.joint_coordinate mf mg hw s c i
  simp only [der,Finset.sum_smul,mul_smul,rearrange]
  rw [integral_finsetSum _ (fun i _ => lhs i),integral_finsetSum _ (fun i _ => rhs i)]
  simp only [integral_smul,coord,smul_neg,Finset.sum_neg_distrib]

local instance adjointGraphInner (I : Q →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

local instance adjointRowsSpace (I : Q →L[ℝ] H) :
    NormedSpace ℝ (EnergyRows n (energyGraph 3 I) (Column 3 H)) :=
  WithLp.instProdNormedSpace 2 ℝ (Column n (energyGraph 3 I))
    (PiLp 2 (fun _ : Fin n => Column n (Column 3 H)))

local instance adjointRowsModule (I : Q →L[ℝ] H) :
    Module ℝ (EnergyRows n (energyGraph 3 I) (Column 3 H)) :=
  (adjointRowsSpace (n := n) I).toModule

set_option maxHeartbeats 1000000 in
/-- Read both weak gradients of the empty row of a single fine graph.
This needs no receiver successor and takes no Cartesian derivative of
the regular form. -/
theorem m1_adjoint_empty_read_of_types (I : Q →L[ℝ] H)
    (u : energyGraph n (energyValue (n := 3) I)) :
    ∃ (V : Z → Q) (dx : Fin n → Z → H) (dy : Fin 3 → Z → H),
      MemLp V 2 volume ∧ (∀ i, MemLp (dx i) 2 volume) ∧ (∀ j, MemLp (dy j) 2 volume) ∧
      HasMixedWeakGradientX (fun z => I (V z)) dx ∧ HasMixedWeakGradientY (fun z => I (V z)) dy ∧
      ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        energyValue (n := n) (energyValue (n := 3) I) u x y = I (V (x,y)) := by
  let J := energyValue (n := 3) I
  have rows := m1_receiver_graph_read_of_types (m := n) I u
  let V := rows.choose
  have yrows := rows.choose_spec
  let dy := yrows.choose
  have spec := yrows.choose_spec
  have mv := spec.1
  have my := spec.2.2.1
  have wy := spec.2.2.2.1
  have read : ∀ᵐ x ∂(volume : Measure (Space n)),
      (fun y : Phys => energyValue (n := n) J u x y) =ᵐ[volume] fun y => I (V (x,y)) :=
    spec.2.2.2.2
  choose dx mx _ rep using fun i : Fin n =>
    m1_uncurry (m := n) (K := H) (energyGradient (n := n) J i u)
  have mf := I.comp_memLp' mv
  have base : topZeroSlices (fun z => I (V z)) = energyValue (n := n) J u := by
    apply Lp.ext
    filter_upwards [topZeroSlices_ae mf,read] with x a b
    exact Lp.ext (a.trans b.symm)
  have grad (i) : topZeroSlices (dx i) = energyGradient (n := n) J i u := by
    apply Lp.ext
    filter_upwards [topZeroSlices_ae (mx i),rep i] with x a b
    exact Lp.ext (a.trans b.symm)
  refine ⟨V,dx,dy,mv,mx,fun j => (my j).1,?_,wy,read⟩
  apply m1_adjoint_joint_x mf mx
  have compatible (col col' : Column n (Column 3 H)) (h : col = col') :
      (⇑col : Space n → Column 3 H) =ᵐ[volume] ⇑col' :=
    Filter.EventuallyEq.of_eq (congrArg (fun v : Column n (Column 3 H) =>
      (⇑v : Space n → Column 3 H)) h)
  exact weakGradient_congr_ae (energyValue_gradient (n := n) J u)
    (compatible _ _ base.symm) (fun i => compatible _ _ (grad i).symm)

section

variable {H Q : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

end

end ThermalCrystals.Ground.LiftRegularity
