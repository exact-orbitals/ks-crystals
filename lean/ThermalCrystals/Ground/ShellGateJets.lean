import ThermalCrystals.Ground.ShellSelectionIMS
import ThermalCrystals.SharedWardPlateauPair
import ThermalCrystals.SharedTaggedHessianShellTransfer

/-! Physical first and diagonal second derivatives of the raw spectator shell selectors. -/

noncomputable section

open Finset
open scoped ContDiff
namespace ThermalCrystals.Ground.ShellSelection
open GateKinetic RadialCountGate SharedWard PhysicalBoundary PhysicalBoundary.TaggedHessian

variable {S : Lattice} {n : ℕ}

/-- The same one-particle excision profile is applied to every spectator. -/
def holeProduct (h : C(Cell, ℝ)) : Rep n := ∏ k, tagCut k h

theorem holeProduct_apply (h : C(Cell, ℝ)) (q : SectorConfig n) :
    holeProduct h q = ∏ k, h (q k).1 := by
  simp only [holeProduct, ContinuousMap.prod_apply, tagCut, ContinuousMap.coe_mk]

private def otherHoles (h : C(Cell, ℝ)) (i : Fin n) : Rep n :=
  ∏ k ∈ univ.erase i, tagCut k h

private theorem otherHoles_along (h : C(Cell, ℝ)) (i : Fin n) (a : Fin 3)
    (q : SectorConfig n) (r : ℝ) :
    otherHoles h i (sectorDisplace S (sectorAxis i a r) q) =
    otherHoles h i (sectorDisplace S (sectorAxis i a 0) q) := by
  simp only [otherHoles, ContinuousMap.prod_apply]
  apply prod_congr rfl
  intro k hk
  simp only [tagCut, ContinuousMap.coe_mk, sectorDisplace, sectorAxis,
    Pi.single_eq_of_ne (mem_erase.mp hk).1]

private theorem hole_along {h d : C(Cell, ℝ)} (P : WardPilot.Profile S) (i : Fin n) (a : Fin 3)
    (hd : WardPilot.Along S i a (tagCut i h) (tagCut i d)) :
    WardPilot.Along S i a (tagCut i h * otherHoles P.val i) (tagCut i d * otherHoles P.val i) := by
  intro q t
  let X := fun r => sectorDisplace S (sectorAxis i a r) q
  have hder : HasDerivAt (fun r => tagCut i h (X r)) (tagCut i d (X t)) t := hd q t
  change HasDerivAt (fun r => tagCut i h (X r) * otherHoles P.val i (X r))
    (tagCut i d (X t) * otherHoles P.val i (X t)) t
  simpa only [X, otherHoles_along (S := S) P.val i a q] using
    hder.mul_const (otherHoles P.val i (sectorDisplace S (sectorAxis i a 0) q))

/-- Along each physical axis only the profile at the translated spectator differentiates. -/
def holeProductJet (P : WardPilot.Profile S) : Derivatives S (holeProduct (n := n) P.val) where
  d i a := tagCut i (P.d a) * otherHoles P.val i
  dd i a := tagCut i (P.dd a) * otherHoles P.val i
  first i a := by
    have h := (tagCutJet i P).first i a
    simp only [tagCutJet, ite_true] at h
    have e : holeProduct P.val = tagCut i P.val * otherHoles P.val i :=
      (mul_prod_erase univ (fun k => tagCut k P.val) (mem_univ i)).symm
    rw [e]
    exact hole_along P i a h
  second i a := by
    have h := (tagCutJet i P).second i a
    simp only [tagCutJet, ite_true] at h
    exact hole_along P i a h

/-- The raw selector contains the shell count window, all spectator holes, and the
inverse square root of the number of radial intervals in that window. -/
def rawGate (χ H : WardPilot.Profile S) (j J : ℕ) : Rep n :=
  mapRep (fun x : ℝ => x / Real.sqrt J) (continuous_id.div_const _)
    (mapRep _ (shellGate_smooth j).continuous (profileCount χ.val) * holeProduct H.val)

def rawGateJet (χ H : WardPilot.Profile S) (j J : ℕ) :
    Derivatives S (rawGate (n := n) χ H j J) :=
  scalarJet (productJet (scalarJet (profileCountJet χ) (shellGate_smooth j)) (holeProductJet H))
    (contDiff_id.div_const _)

theorem rawGate_apply (χ H : WardPilot.Profile S) (j J : ℕ) (q : SectorConfig n) :
    rawGate χ H j J q =
      shellGate j (∑ k, χ.val (q k).1) * (∏ k, H.val (q k).1) / Real.sqrt J := by
  simp only [rawGate, mapRep, ContinuousMap.coe_mk, ContinuousMap.mul_apply, profileCount_value,
    holeProduct_apply]

theorem rawGateJet_d (χ H : WardPilot.Profile S) (j J : ℕ) (i : Fin n) (a : Fin 3)
    (q : SectorConfig n) :
    (rawGateJet χ H j J).d i a q =
      (deriv (shellGate j) (∑ k, χ.val (q k).1) * χ.d a (q i).1 * (∏ k, H.val (q k).1) +
       shellGate j (∑ k, χ.val (q k).1) * (H.d a (q i).1 * ∏ k ∈ univ.erase i, H.val (q k).1)) /
        Real.sqrt J := by
  have hc : (profileCountJet χ).d i a q = χ.d a (q i).1 := rfl
  simp only [rawGateJet, scalarJet, mapRep, productJet, ContinuousMap.coe_mk, ContinuousMap.mul_apply,
    ContinuousMap.add_apply, hc, profileCount_value, holeProduct_apply, holeProductJet, otherHoles,
    tagCut, ContinuousMap.prod_apply, deriv_div_const, deriv_id]
  ring

theorem rawGate_symmetric (χ H : WardPilot.Profile S) (j J : ℕ) (σ : Equiv.Perm (Fin n))
    (q : SectorConfig n) : rawGate χ H j J (q ∘ σ) = rawGate χ H j J q := by
  simp only [rawGate_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => χ.val (q i).1), Equiv.prod_comp σ (fun i => H.val (q i).1)]

theorem rawGate_indexed (χ : WardPilot.Profile S) (H : Index n → WardPilot.Profile S)
    (α : Index n) (q : SectorConfig n) :
    rawGate χ (H α) α.1.val (shellCount α.1.val) q =
      raw (∑ k, χ.val (q k).1) (fun b k => (H b).val (q k).1) α := rawGate_apply _ _ _ _ _

theorem rawGateJet_indexed_d (χ : WardPilot.Profile S) (H : Index n → WardPilot.Profile S)
    (α : Index n) (i : Fin n) (a : Fin 3) (q : SectorConfig n) :
    (rawGateJet χ (H α) α.1.val (shellCount α.1.val)).d i a q =
      rawD (∑ k, χ.val (q k).1) (fun b k => (H b).val (q k).1)
        (fun k d => χ.d d (q k).1) (fun b k d => (H b).d d (q k).1) α i a := by
  rw [rawGateJet_d]
  unfold rawD productD
  ring

end ThermalCrystals.Ground.ShellSelection
