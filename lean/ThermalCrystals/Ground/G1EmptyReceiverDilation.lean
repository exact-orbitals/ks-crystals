import Mathlib.Topology.ContinuousMap.Compact
import ThermalCrystals.Ground.G1CompactDilationMatrix
import ThermalCrystals.Ground.G1PhysicalCartesianTaylor
import ThermalCrystals.Ground.G1ReceiverRayRow
import ThermalCrystals.Ground.TwoHoleRegularMultiplier
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-! # Pull back the compact one-tag and selected-pair model to the sharp symbol -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground

open private oneTag_model from ThermalCrystals.Ground.TwoHoleRegularMultiplier
open private g1_ray_iteratedDeriv_eq from ThermalCrystals.Ground.G1PhysicalCartesianTaylor

private theorem g1_emptyEuler_congr {U : Set Phys} (hU : IsOpen U)
    {f g : Phys → ℝ} (he : EqOn f g U) :
    ∀ j, EqOn (g1EulerSymbol j f) (g1EulerSymbol j g) U := by
  intro j
  induction j with
  | zero => exact he
  | succ j ih =>
      intro x hx
      have he : g1EulerSymbol j f =ᶠ[𝓝 x] g1EulerSymbol j g := by
        filter_upwards [hU.eventually_mem hx] with z hz
        exact ih hz
      change fderiv ℝ (g1EulerSymbol j f) x x = fderiv ℝ (g1EulerSymbol j g) x x
      rw [Filter.EventuallyEq.fderiv_eq he]

private theorem g1_emptyEuler_zero (j : ℕ) : g1EulerSymbol j (fun _ => 0) = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      funext x
      change fderiv ℝ (g1EulerSymbol j (fun _ => 0)) x x = 0
      simp only [ih, fderiv_const_apply, ContinuousLinearMap.zero_apply]

private def g1CompactRemainder {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (m : ℕ) (F : Phys → B) (x : Phys) : B :=
  F x - ∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹) •
    iteratedFDeriv ℝ j F 0 (fun _ => x)

private theorem g1_compactRemainder_smooth {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set Phys} {F : Phys → B} (hF : ContDiffOn ℝ ∞ F U) (m : ℕ) :
    ContDiffOn ℝ ∞ (g1CompactRemainder m F) U := by
  unfold g1CompactRemainder
  refine hF.sub (ContDiffOn.sum fun j _ => ContDiffOn.const_smul _ ?_)
  exact ((iteratedFDeriv ℝ j F 0).contDiff.comp
    (contDiff_pi.mpr fun _ => contDiff_id)).contDiffOn

private theorem g1_compactRemainder_ray_eval {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {U : Set Phys} (hU : IsOpen U) (h0 : (0 : Phys) ∈ U)
    {F : Phys → C(D, ℝ)} (hF : ContDiffOn ℝ ∞ F U)
    (q : D) (m : ℕ) (r : ℝ) (u : Phys) :
    g1CompactRemainder m F (r • u) q =
      F (r • u) q - g1RayTaylor m (fun s : ℝ => F (s • u) q) r := by
  let L : C(D, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
  have hL : ContDiffOn ℝ ∞ (L ∘ F) U := L.contDiff.comp_contDiffOn hF
  have hD (j : ℕ) : iteratedDeriv j (fun s : ℝ => F (s • u) q) (0 : ℝ) =
      iteratedFDeriv ℝ j F (0 : Phys) (fun _ => u) q := by
    change iteratedDeriv j (fun s : ℝ => (L ∘ F) (s • u)) (0 : ℝ) = _
    rw [g1_ray_iteratedDeriv_eq hU hL u j (0 : ℝ) (by simpa only [zero_smul] using h0), zero_smul,
      L.iteratedFDeriv_comp_left (hF.contDiffAt (hU.mem_nhds h0)) (by simp)] <;> rfl
  have hsum : (∑ j ∈ Finset.range m, ((j.factorial : ℝ)⁻¹) •
      iteratedFDeriv ℝ j F (0 : Phys) (fun _ => r • u)) q =
      g1RayTaylor m (fun s : ℝ => F (s • u) q) r := by
    rw [ContinuousMap.sum_apply, g1RayTaylor]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : iteratedFDeriv ℝ j F 0 (fun _ => r • u) =
        r ^ j • iteratedFDeriv ℝ j F 0 (fun _ => u) := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ j F 0).map_smul_univ (fun _ => r) (fun _ => u)
    rw [hs, hD j]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [g1CompactRemainder, ContinuousMap.sub_apply, hsum]

namespace GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

end GroundCell
end ThermalCrystals.Ground
