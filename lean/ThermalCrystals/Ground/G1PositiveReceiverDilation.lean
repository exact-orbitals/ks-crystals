import ThermalCrystals.Ground.G1EulerSymbolRowStatements
import ThermalCrystals.Ground.G1ReceiverRayRow
import ThermalCrystals.Ground.G1PhysicalMatrixDerivative
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! # Lift the selected-pair scalar to the tested Euler matrices -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground

open private g1_dirWord_contDiffOn g1_dirWord_eq_iteratedFDeriv
  from ThermalCrystals.Ground.G1ReceiverRayRow
open private g1_spectator_matrix_eq_integral from ThermalCrystals.Ground.G1PhysicalMatrixDerivative

private theorem g1_directionalWord_append (v w : List Phys) (F : Phys → ℝ) :
    g1DirectionalWord (v ++ w) F = g1DirectionalWord v (g1DirectionalWord w F) := by
  induction v with
  | nil => rfl
  | cons a v ih => simp only [List.cons_append, g1DirectionalWord, ih]

private theorem g1_pairRemainder_polar_eq_cartesian {V : Set Phys}
    (hV : IsOpen V) {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F V)
    (m : ℕ) (w : List Phys) (b : Phys) (hb : b ∈ V) (x : Phys) :
    g1PairReceiverRemainderWord F m ‖x‖ (-(‖x‖⁻¹ • x)) w b =
      g1PairReceiverRemainderWord F m 1 (-x) w b := by
  let r := ‖x‖
  let u := -(r⁻¹ • x)
  have hru : r • u = -x := by
    by_cases hx : x = 0
    · simp [hx, r, u]
    · simp [r, u, smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hD (j : ℕ) (v : Phys) :
      g1DirectionalWord (List.replicate j v ++ w) F b =
        iteratedFDeriv ℝ j (g1DirectionalWord w F) b (fun _ => v) := by
    rw [g1_directionalWord_append, ← List.ofFn_const]
    exact g1_dirWord_eq_iteratedFDeriv hV (g1_dirWord_contDiffOn hV hF w) j (fun _ => v) b hb
  have hscale (j : ℕ) :
      iteratedFDeriv ℝ j (g1DirectionalWord w F) b (fun _ => -x) =
        r ^ j * iteratedFDeriv ℝ j (g1DirectionalWord w F) b (fun _ => u) := by
    rw [← hru]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      (iteratedFDeriv ℝ j (g1DirectionalWord w F) b).map_smul_univ (fun _ => r) (fun _ => u)
  change g1PairReceiverRemainderWord F m r u w b = _
  unfold g1PairReceiverRemainderWord
  rw [hru, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 0
  · simp only [hj, ite_true]
  · simp only [hj, ite_false, hD, hscale, one_pow]
    ring

private theorem g1_pairRemainder_cartesian_contDiffOn {U V : Set Phys}
    (hV : IsOpen V) {F : Phys → ℝ} (hF : ContDiffOn ℝ ∞ F V)
    (m : ℕ) (w : List Phys) (b : Phys) (hb : b ∈ V)
    (hchart : ∀ x ∈ U, b - x ∈ V) :
    ContDiffOn ℝ ∞ (fun x : Phys => g1PairReceiverRemainderWord F m 1 (-x) w b) U := by
  have hD := g1_dirWord_contDiffOn hV hF w
  have hbase : ContDiffOn ℝ ∞ (fun x : Phys => g1DirectionalWord w F (b - x)) U :=
    hD.comp (contDiffOn_const.sub contDiffOn_id) hchart
  have ht (j : ℕ) : ContDiffOn ℝ ∞ (fun x : Phys =>
      g1DirectionalWord (List.replicate j (-x) ++ w) F b) U := by
    let T := iteratedFDeriv ℝ j (g1DirectionalWord w F) b
    have hc : ContDiff ℝ ∞ (fun x : Phys => T (fun _ => -x)) :=
      T.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id.neg)
    refine hc.contDiffOn.congr fun x _ => ?_
    rw [g1_directionalWord_append, ← List.ofFn_const]
    exact g1_dirWord_eq_iteratedFDeriv hV hD j (fun _ => -x) b hb
  simp only [g1PairReceiverRemainderWord, one_smul, ← sub_eq_add_neg]
  refine (hbase.sub contDiffOn_const).sub (ContDiffOn.sum fun j _ => ?_)
  by_cases hj : j = 0
  · simp [hj, contDiffOn_const]
  · simpa only [hj, ite_false] using contDiffOn_const.mul (ht j)

namespace GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

end GroundCell
end ThermalCrystals.Ground
