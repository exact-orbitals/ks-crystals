module

public import ThermalCrystals.ForceBalancePairProfile
public import ThermalCrystals.ForceBalanceBareNuclearFold
public import ThermalCrystals.TaggedCoulombIncrement
public import ThermalCrystals.ElectronicKernelSampling

/-! # The gradient of a smooth pair energy in one electron -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.ForceBalance
open Interacting

/-- The directional derivative in electron `t` of its pair interactions. -/
theorem oriented_pair_derivative {N : ℕ} (S : Lattice) (P : WeightedDerivatives.Profile S)
    (q : SectorConfig N) (t : Fin N) (a : Fin 3) :
    let pos (r : ℝ) := toCell (toCoord S (r • EuclideanSpace.single a 1))+(q t).1
    HasDerivAt (fun r => orientedTagPairs P.val q t (pos r))
      (∑ i : Fin N, ∑ j ∈ Finset.Iio i, pairSign i j t * P.d a ((q i).1-(q j).1)) 0 := by
  intro pos
  let X r := sectorDisplace S (sectorAxis t a r) q
  have move r : (X r t).1 = pos r := by simp only [X,sectorDisplace,sectorAxis,Pi.single_eq_same,pos]
  have fixed r (i : Fin N) (h : i≠t) : (X r i).1 = (q i).1 := by
    simp only [X,sectorDisplace,sectorAxis,Pi.single_eq_of_ne h]
    change toCell (S.A⁻¹.mulVec 0)+(q i).1 = _
    rw [Matrix.mulVec_zero]
    exact zero_add _
  unfold orientedTagPairs
  apply HasDerivAt.fun_sum; intro i _
  apply HasDerivAt.fun_sum; intro j hj
  have ne := (Finset.mem_Iio.mp hj).ne
  have hd := (pairProfileDerivatives S i j ne P).first t a q 0
  change HasDerivAt (fun r => P.val ((X r i).1-(X r j).1))
    (pairSign i j t * P.d a ((X 0 i).1-(X 0 j).1)) 0 at hd
  rw [show X 0 = q from sectorDisplace_axis_zero S t a q] at hd
  by_cases it : i=t
  · subst i
    simpa only [ite_true,move,fixed _ j ne] using hd
  · by_cases jt : j=t
    · subst j
      simpa only [ite_eq_right it,ite_true,move,fixed _ i it] using hd
    · simp only [ite_eq_right it,ite_eq_right jt,show pairSign i j t = 0 by simp [pairSign,Ne.symm it,Ne.symm jt],zero_mul]
      exact hasDerivAt_const 0 0

/-- The sum of the pair forces is the gradient of the pair interactions of electron `t`. -/
theorem pair_jet_eq_gradient {N : ℕ} (S : Lattice) (P : WeightedDerivatives.Profile S) (q : SectorConfig N)
    (t : Fin N) (a : Fin 3) (v : Fin 3 → ℝ) (tag : (q t).1=toCell v)
    (diff : DifferentiableAt ℝ (fun z => orientedTagPairs P.val q t (toCell (v+toCoord S z))) 0) :
    (∑ i : Fin N, ∑ j ∈ Finset.Iio i, pairSign i j t * P.d a ((q i).1-(q j).1)) =
      gradient (fun z => orientedTagPairs P.val q t (toCell (v+toCoord S z))) 0 a := by
  let F (z : Phys) := orientedTagPairs P.val q t (toCell (v+toCoord S z))
  let e : Phys := EuclideanSpace.single a 1
  have d : HasDerivAt (fun r : ℝ => F (r • e)) (fderiv ℝ F 0 e) 0 := by
    simpa only [Function.comp_def,id_eq,zero_smul,one_smul] using
      (show HasFDerivAt F (fderiv ℝ F 0) ((0:ℝ) • e) by simpa only [zero_smul] using diff.hasFDerivAt).comp_hasDerivAt 0
        ((hasDerivAt_id (0:ℝ)).smul_const e)
  have h := oriented_pair_derivative S P q t a
  change HasDerivAt (fun r => orientedTagPairs P.val q t
    (toCell (toCoord S (r • e))+(q t).1)) _ 0 at h
  rw [tag] at h
  have move (r : ℝ) : toCell (toCoord S (r • e))+toCell v = toCell (v+toCoord S (r • e)) := by
    rw [add_comm]
    rfl
  simp_rw [move] at h
  have he := h.unique d
  rw [← inner_gradient_left,EuclideanSpace.inner_single_right] at he
  simpa [e,F] using he

end ThermalCrystals.ForceBalance
