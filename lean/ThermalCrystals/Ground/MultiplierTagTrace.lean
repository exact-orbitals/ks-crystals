module

public import ThermalCrystals.Ground.TwoColumnGraph
public import ThermalCrystals.ForceBalanceDirectionalGraph
public import ThermalCrystals.ForceBalancePairHardy
public import ThermalCrystals.Ground.TagKinetic

/-! # The tag Laplacian is the trace of three column derivatives -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting ForceBalance

/-- One tag derivative of an H² sector vector lies in H¹. This supplies
the family hypothesis for each of the two chart directions. -/
theorem graph_gradient_memH1 {N : ℕ} (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (a : Fin 3) : sectorMemH1 S (hardySectorGradient S u i a) := by
  rw [hardySectorGradient_eq_first S u hu.memH1]
  exact first_memH1 S u hu i a

/-- The exact three-component trace, with the factor −2 of the conducting kinetic operator. -/
theorem tag_gradient_trace {N : ℕ} (S : Lattice) (i : Fin N) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    (∑ a, hardySectorGradient S (hardySectorGradient S u i a) i a) = (-2:ℂ) • tagKinOp S i u := by
  apply sector_ext_coeff S
  intro s m
  change inner ℂ (sectorMode S s m) _ = inner ℂ (sectorMode S s m) _
  rw [inner_sum,inner_smul_right]
  change (∑ a, sectorCoeff S (hardySectorGradient S (hardySectorGradient S u i a) i a) s m) =
    (-2:ℂ)*sectorCoeff S (tagKinOp S i u) s m
  simp only [sectorCoeff_hardySectorGradient S _ (graph_gradient_memH1 S u hu i _),
    sectorCoeff_hardySectorGradient S u hu.memH1,sectorCoeff_tagKinOp S i hu,
    sectorGradFactor,Lattice.kin,Fin.sum_univ_three]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

private theorem twoLevelColumn_relation {ι : Type*} [Fintype ι] (hN : 2 ≤ N)
    (u : ι → ℕ → SpaceSpinL2 S N) (v : ℕ → SpaceSpinL2 S N) (a : ℂ)
    (h : ∀ k, (∑ j, u j k) = a • v k) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)), (∑ j, E.twoLevelColumn hN (u j) xy) = a • E.twoLevelColumn hN v xy := by
  let n := N-2
  have eqN : N = n+2 := by dsimp [n]; omega
  have e (k) : ∀ᵐ w ∂fermionConfigMeasure S N, (∑ j, u j k w) = a*(v k w) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => u j k),Lp.coeFn_smul a (v k)] with w hs hv
    change (∑ j, u j k) w = ∑ j, u j k w at hs
    rw [←hs,h k,hv]
    rfl
  have fibre := ae_all_iff.mpr fun k => ae_twoTagSlice S eqN (e k)
  have mem (w : ℕ → SpaceSpinL2 S N) := ae_memLp_slice (E.twoLevelColumnFun_stronglyMeasurable hN w) (E.twoLevelColumnFun_lintegral_lt_top hN w)
  filter_upwards [fibre,mem v,ae_all_iff.mpr (fun j => mem (u j))] with xy eq mv mu
  apply Lp.ext
  have hcol : ∀ᵐ p ∂twoTagColumnMeasure S n, (∑ j, E.twoLevelColumnFun hN (u j) xy p) = a*E.twoLevelColumnFun hN v xy p := by
    apply ae_columnMeasure'
    intro k
    filter_upwards [eq k] with t ht
    dsimp only [twoLevelColumnFun]
    rw [←Finset.mul_sum]
    change _*(∑ j, u j k (twoTagJoin eqN (((xy.1,t.1),(xy.2,t.2.1)),t.2.2))) = _
    change (∑ j, u j k (twoTagJoin eqN (((xy.1,t.1),(xy.2,t.2.1)),t.2.2))) =
      a*v k (twoTagJoin eqN (((xy.1,t.1),(xy.2,t.2.1)),t.2.2)) at ht
    rw [ht]
    ring
  filter_upwards [hcol,Lp.coeFn_fun_finsetSum Finset.univ (fun j => E.twoLevelColumn hN (u j) xy),
    Lp.coeFn_smul a (E.twoLevelColumn hN v xy),coeFn_curryL2 mv,ae_all_iff.mpr (fun j => coeFn_curryL2 (mu j))] with p eq sum smul val vals
  rw [sum,smul]
  change (∑ j, E.twoLevelColumn hN (u j) xy p) = a*E.twoLevelColumn hN v xy p
  change ∀ j, E.twoLevelColumn hN (u j) xy p = E.twoLevelColumnFun hN (u j) xy p at vals
  change E.twoLevelColumn hN v xy p = E.twoLevelColumnFun hN v xy p at val
  simp only [vals,val,eq]

/-- Taking the three second derivatives commutes with the weighted
ensemble and both tagged spin indices. Zero-weight levels are included. -/
theorem twoLevelColumn_tag_trace (hN : 2 ≤ N) (i : Fin N) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)),
    (∑ j, E.twoLevelColumn hN (fun k => hardySectorGradient S (hardySectorGradient S (E.cell.ψ k) i j) i j) xy) =
      (-2:ℂ) • E.twoLevelColumn hN (fun k => tagKinOp S i (E.cell.ψ k)) xy :=
  E.twoLevelColumn_relation hN _ _ _ (fun k => tag_gradient_trace S i _ (E.cell.graph k))

end GroundCell
end ThermalCrystals.Ground
