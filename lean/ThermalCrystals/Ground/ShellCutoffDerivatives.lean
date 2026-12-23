module

public import ThermalCrystals.Ground.ShellLocalizationError
public import ThermalCrystals.OneElectronCutoff
public import ThermalCrystals.TaggedHessianShellTransfer

/-! # The derivatives of the shell cutoffs

Before normalization the cutoff of a shell is a cutoff of the local count times the product over the
spectators of a function that vanishes on the shell. -/

@[expose] public noncomputable section

open Finset
open scoped ContDiff
namespace ThermalCrystals.Ground.ShellSelection
open SmoothMultiplier RadialCountCutoff ForceBalance Interacting Interacting.TaggedHessian

variable {S : Lattice} {n : ℕ}

/-- The product over the spectators of a function of one position. -/
def holeProduct (h : C(Cell, ℝ)) : Rep n := ∏ k, tagCut k h

theorem holeProduct_apply (h : C(Cell, ℝ)) (q : SectorConfig n) :
    holeProduct h q = ∏ k, h (q k).1 := by
  simp only [holeProduct, ContinuousMap.prod_apply, tagCut, ContinuousMap.coe_mk]

/-- The product of the hole factors of all particles but the `i`-th. -/
def otherHolesProduct (h : C(Cell, ℝ)) (i : Fin n) : Rep n :=
  ∏ k ∈ univ.erase i, tagCut k h

private theorem otherHoles_along (h : C(Cell, ℝ)) (i : Fin n) (a : Fin 3)
    (q : SectorConfig n) (r : ℝ) :
    otherHolesProduct h i (sectorDisplace S (sectorAxis i a r) q) =
    otherHolesProduct h i (sectorDisplace S (sectorAxis i a 0) q) := by
  simp only [otherHolesProduct, ContinuousMap.prod_apply]
  apply prod_congr rfl
  intro k hk
  simp only [tagCut, ContinuousMap.coe_mk, sectorDisplace, sectorAxis,
    Pi.single_eq_of_ne (mem_erase.mp hk).1]

private theorem hole_along {h d : C(Cell, ℝ)} (P : WeightedDerivatives.Profile S) (i : Fin n) (a : Fin 3)
    (hd : WeightedDerivatives.Along S i a (tagCut i h) (tagCut i d)) :
    WeightedDerivatives.Along S i a (tagCut i h * otherHolesProduct P.val i) (tagCut i d * otherHolesProduct P.val i) := by
  intro q t
  let X := fun r => sectorDisplace S (sectorAxis i a r) q
  have hder : HasDerivAt (fun r => tagCut i h (X r)) (tagCut i d (X t)) t := hd q t
  change HasDerivAt (fun r => tagCut i h (X r) * otherHolesProduct P.val i (X r))
    (tagCut i d (X t) * otherHolesProduct P.val i (X t)) t
  simpa only [X, otherHoles_along (S := S) P.val i a q] using
    hder.mul_const (otherHolesProduct P.val i (sectorDisplace S (sectorAxis i a 0) q))

/-- The derivatives of the product: only the factor of the spectator that moves is differentiated.
-/
def holeProductJet (P : WeightedDerivatives.Profile S) : Derivatives S (holeProduct (n := n) P.val) where
  d i a := tagCut i (P.d a) * otherHolesProduct P.val i
  dd i a := tagCut i (P.dd a) * otherHolesProduct P.val i
  first i a := by
    have h := (tagCutJet i P).first i a
    simp only [tagCutJet, ite_true] at h
    have e : holeProduct P.val = tagCut i P.val * otherHolesProduct P.val i :=
      (mul_prod_erase univ (fun k => tagCut k P.val) (mem_univ i)).symm
    rw [e]
    exact hole_along P i a h
  second i a := by
    have h := (tagCutJet i P).second i a
    simp only [tagCutJet, ite_true] at h
    exact hole_along P i a h

/-- The cutoff of one shell before normalization: the cutoff of level `j` of the local count, times
the product of the factors that vanish on the shell, divided by the root of the number `J` of
shells. -/
def shellCutoff (χ H : WeightedDerivatives.Profile S) (j J : ℕ) : Rep n :=
  mapRep (fun x : ℝ => x / Real.sqrt J) (continuous_id.div_const _)
    (mapRep _ (shellCutoff_smooth j).continuous (profileCount χ.val) * holeProduct H.val)

/-- The derivatives of `shellCutoff`. -/
def shellCutoffDerivatives (χ H : WeightedDerivatives.Profile S) (j J : ℕ) :
    Derivatives S (shellCutoff (n := n) χ H j J) :=
  scalarJet (productJet (scalarJet (profileCountJet χ) (shellCutoff_smooth j)) (holeProductJet H))
    (contDiff_id.div_const _)

theorem shellCutoff_apply (χ H : WeightedDerivatives.Profile S) (j J : ℕ) (q : SectorConfig n) :
    shellCutoff χ H j J q =
      TaggedHessian.shellCutoff j (∑ k, χ.val (q k).1) * (∏ k, H.val (q k).1) / Real.sqrt J := by
  simp only [shellCutoff, mapRep, ContinuousMap.coe_mk, ContinuousMap.mul_apply, profileCount_value,
    holeProduct_apply]

theorem shellCutoffDerivatives_d (χ H : WeightedDerivatives.Profile S) (j J : ℕ) (i : Fin n) (a : Fin 3)
    (q : SectorConfig n) :
    (shellCutoffDerivatives χ H j J).d i a q =
      (deriv (TaggedHessian.shellCutoff j) (∑ k, χ.val (q k).1) * χ.d a (q i).1 * (∏ k, H.val (q k).1) +
       TaggedHessian.shellCutoff j (∑ k, χ.val (q k).1) * (H.d a (q i).1 * ∏ k ∈ univ.erase i, H.val (q k).1)) /
        Real.sqrt J := by
  have hc : (profileCountJet χ).d i a q = χ.d a (q i).1 := rfl
  simp only [shellCutoffDerivatives, scalarJet, mapRep, productJet, ContinuousMap.coe_mk, ContinuousMap.mul_apply,
    ContinuousMap.add_apply, hc, profileCount_value, holeProduct_apply, holeProductJet, otherHolesProduct,
    tagCut, ContinuousMap.prod_apply, deriv_div_const, deriv_id]
  ring

theorem shellCutoff_symmetric (χ H : WeightedDerivatives.Profile S) (j J : ℕ) (σ : Equiv.Perm (Fin n))
    (q : SectorConfig n) : shellCutoff χ H j J (q ∘ σ) = shellCutoff χ H j J q := by
  simp only [shellCutoff_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => χ.val (q i).1), Equiv.prod_comp σ (fun i => H.val (q i).1)]

theorem shellCutoff_indexed (χ : WeightedDerivatives.Profile S) (H : Index n → WeightedDerivatives.Profile S)
    (α : Index n) (q : SectorConfig n) :
    shellCutoff χ (H α) α.1.val (shellCount α.1.val) q =
      raw (∑ k, χ.val (q k).1) (fun b k => (H b).val (q k).1) α := shellCutoff_apply _ _ _ _ _

theorem shellCutoffDerivatives_indexed_d (χ : WeightedDerivatives.Profile S) (H : Index n → WeightedDerivatives.Profile S)
    (α : Index n) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (shellCutoffDerivatives χ (H α) α.1.val (shellCount α.1.val)).d i a q =
      rawD (∑ k, χ.val (q k).1) (fun b k => (H b).val (q k).1)
        (fun k d => χ.d d (q k).1) (fun b k d => (H b).d d (q k).1) α i a := by
  rw [shellCutoffDerivatives_d]
  unfold rawD productD
  ring

end ThermalCrystals.Ground.ShellSelection
