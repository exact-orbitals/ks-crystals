import ThermalCrystals.Ground.TheoremJProducerStatements
import ThermalCrystals.Ground.TheoremJNormingLate
import ThermalCrystals.Ground.TheoremJGreenRepresentative
import ThermalCrystals.Ground.TheoremJFormTransfer
import ThermalCrystals.Ground.TheoremJMaskNesting

/-!
# Theorem J glue for (T′): symbols, moments and geometry

Lemmas that identify the norming package's gate pair with the weights and bound the data of
the norming test.

* `GroundCell.twoHoleFieldSymbol_mono`: the field symbol increases with the observation radius.
* `normingPhysicalPair_le_of_jointSquare`: below the joint cap `8K²`, both gate symbols are at most
  `3K`.
* `twoHoleCentres_eventually`: for large volumes the centres lie in distinct cells and their
  displacement lies in the extended fundamental chart.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol Transport
open private observationField from ThermalCrystals.Ground.NormingPatchAmplitude
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

private theorem integral_obs_mono {S : Lattice} {H : Cell → ℝ} (hH : IsPeriodicGreen S H)
    (η : NeutralSmear) {I : Phys → Phys} (hI : Continuous I) {n : ℕ} (y : Fin n → Cell)
    {O O' : Set Phys} (hO' : IsCompact O') (h : O ⊆ O') :
    (∫ t in O, ‖observationField S H η I y t‖^2) ≤ ∫ t in O', ‖observationField S H η I y t‖^2 := by
  have hc : Continuous fun t => ‖observationField S H η I y t‖^2 := by
    have hp : Continuous (greenProjection S) := (greenProjection_openQuotient S).continuous
    exact ((hI.add ((neutralField_continuous S hH η _).comp hp)).norm).pow 2
  exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact hO')
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ h)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The field symbol increases with the observation radius. -/
theorem twoHoleFieldSymbol_mono (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ : ℝ) {r r' : ℝ} (h : r ≤ r') (p : ColumnIndex' (M.q * l ^ 3 - 2)) :
    E.twoHoleFieldSymbol η c R Z ζ r p ≤ E.twoHoleFieldSymbol η c R Z ζ r' p := by
  have hG := E.cell.green_eq
  unfold twoHoleFieldSymbol patchAmplitude
  apply Real.sqrt_le_sqrt
  have h1 := integral_obs_mono hG η
    (twoHoleRestoredIonic_smooth M hl hG η hη c Z).continuous (fun i => (p.2.2.2 i).1)
    (isCompact_closedBall c r') (closedBall_subset_closedBall h)
  have h2 := integral_obs_mono hG η
    (twoHoleRestoredIonic_smooth M hl hG η hη R ζ).continuous (fun i => (p.2.2.2 i).1)
    (isCompact_closedBall R r') (closedBall_subset_closedBall h)
  linarith

end GroundCell

/-- Below the joint cap, both symbols of a nonnegative pair are at most `3K`. -/
theorem normingPhysicalPair_le_of_jointSquare {n : ℕ} (s m : Rep n) {K : ℝ} (hK : 0 < K)
    (q : SectorConfig n) (h : normingJointSquare (normingPhysicalPair s m) q < 8 * K ^ 2) :
    s q ≤ 3 * K ∧ m q ≤ 3 * K := by
  have e : normingJointSquare (normingPhysicalPair s m) q = s q ^ 2 + m q ^ 2 := by
    simp [normingJointSquare, normingPhysicalPair, Fin.sum_univ_two]
  rw [e] at h
  constructor
  · nlinarith [sq_nonneg (m q), sq_nonneg (s q - 3 * K)]
  · nlinarith [sq_nonneg (s q), sq_nonneg (m q - 3 * K)]

/-- For large volumes, two distinct physical centres lie in distinct supercell cells, and their
displacement lies in the extended fundamental chart. -/
theorem twoHoleCentres_eventually (Λ : Lattice) {c R : Phys} (h : R ≠ c) :
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      (∀ j : Fin 3, |toCoord (Λ.supercell l hl) (c - R) j| ≤ 3 / 4) ∧
      cellPoint (Λ.supercell l hl) R - cellPoint (Λ.supercell l hl) c ≠ 0 := by
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge ((4 / 3) * ∑ j : Fin 3, |toCoord Λ (c - R) j|)
  refine ⟨L₀ + 1, fun l hl hL => ?_⟩
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have hLl : (4 / 3) * ∑ j : Fin 3, |toCoord Λ (c - R) j| ≤ l := by
    have : (L₀ : ℝ) ≤ l := by exact_mod_cast (show L₀ ≤ l by omega)
    linarith
  have chart (w : Phys) (hw : ∀ j, |toCoord Λ w j| ≤ ∑ j : Fin 3, |toCoord Λ (c - R) j|) (j : Fin 3) :
      |toCoord (Λ.supercell l hl) w j| ≤ 3 / 4 := by
    rw [toCoord_supercell_eq, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    linarith [hw j]
  have hsingle (j : Fin 3) : |toCoord Λ (c - R) j| ≤ ∑ j : Fin 3, |toCoord Λ (c - R) j| :=
    Finset.single_le_sum (f := fun j => |toCoord Λ (c - R) j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  refine ⟨chart (c - R) hsingle, ?_⟩
  intro h0
  apply h
  set S := Λ.supercell l hl
  have hsub : cellPoint S R - cellPoint S c = toCell (toCoord S (R - c)) := by
    have hlin : toCoord S (R - c) = toCoord S R - toCoord S c := by
      unfold toCoord
      rw [← Matrix.mulVec_sub]
      rfl
    rw [hlin]
    rfl
  have hRc : ∀ j, |toCoord S (R - c) j| ≤ 3 / 4 := by
    refine chart (R - c) (fun j => ?_)
    have hneg : toCoord Λ (R - c) j = -toCoord Λ (c - R) j := by
      unfold toCoord
      have e : (fun j => (R - c) j) = -(fun j => (c - R) j) := by
        funext j; simp
      rw [e, Matrix.mulVec_neg]
      rfl
    rw [hneg, abs_neg]
    exact hsingle j
  rw [hsub] at h0
  have hz : toCoord S (R - c) = 0 := by
    funext j
    have hj := congrFun h0 j
    change ((toCoord S (R - c) j : ℝ) : UnitAddCircle) = 0 at hj
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hj
    have hb := hRc j
    rw [← hk] at hb ⊢
    simp only [zsmul_eq_mul, mul_one] at hb ⊢
    have hk0 : k = 0 := by
      rw [abs_le] at hb
      have h1 : (k : ℝ) < 1 := by linarith [hb.2]
      have h2 : (-1 : ℝ) < k := by linarith [hb.1]
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    simp [hk0]
  have := fromCoord_toCoord S (R - c)
  rw [hz] at this
  have h0' : fromCoord S 0 = 0 := by
    unfold fromCoord
    simp
  rw [h0'] at this
  exact (sub_eq_zero.mp this.symm)



namespace NormingFormRealization
universe v u

end NormingFormRealization

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)


end GroundCell

namespace GroundCell

end GroundCell

end ThermalCrystals.Ground
