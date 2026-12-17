import ThermalCrystals.SharedTaggedHessianLongField
import ThermalCrystals.SharedTaggedHessianAnchorTerms

/-! # Physical long-field cost on a count-weighted shell

The macroscopic count gate and the energy collar stay fixed. At count cap K,
use tag-to-anchor spacing h₀/(√(Kᵐ) K). Apply the unweighted relocation
estimate at initial scale h₀/√(Kᵐ); the extra shell weight Kᵐ cancels
exactly against the square of this scale in the field term.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
namespace ThermalCrystals.PhysicalBoundary
open WardShell

/-- The tag-to-anchor scale on a shell with cap K and count weight Kᵐ. -/
def weightedShellSpacing (h₀ K : ℝ) (m : ℕ) : ℝ := h₀ / Real.sqrt (K^m) / K

/-- Count-weighted, squared *physical Hamiltonian* difference, averaged over
each anchor's own probability law. The same macroscopic patch supplies the
count cap at all exponents; the old-field coefficient is independent of K and m. -/
theorem weighted_tagged_long_anchor_square (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0:ℝ), ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (x : SectorConfig (M.q*l^3)) (p : Fin 3 → ℝ) (R h₀ K : ℝ) (m : ℕ) {O : Set Phys},
      let S := Λ.supercell l hl
      let b := toCell p
      let h := weightedShellSpacing h₀ K m
      let F := labels R h
      let φ := fullSmearChart B η x p
      let w := fun c (i : Fin (M.q*l^3)) => theta S b h c (x i).1
      let I := fun (i : Fin (M.q*l^3)) (z : Phys) =>
        let y := inputPoint S b (x i).1
        let H := S.lift (fun q => coulomb M l hl B.green (moveTag x i q))
        let V := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] H
        ∫ t, V (fromCoord S p+t) * (η.profile (t-z) - η.profile (t-y))
      0 < h₀ → 1 ≤ K → IsCompact O → WardPilot.patchN (patch S b R h₀) x ≤ K →
      (∀ c ∈ F, ∀ v ∈ Metric.closedBall (center h c) (4*h), ∀ t ∈ tsupport η.profile, v-t ∈ O) →
      ∀ (P : Index → Measure Phys), (∀ c, IsProbabilityMeasure (P c)) →
      (∀ c ∈ F, ∀ᵐ z ∂P c, z ∈ Metric.closedBall (center h c) (4*h)) →
      ENNReal.ofReal (K^(m+1)) * (∑ c ∈ F, ∑ i, ENNReal.ofReal ((w c i)^2) *
        ∫⁻ z, ENNReal.ofReal ((I i z)^2) ∂P c) ≤
      ENNReal.ofReal (125*(128*h₀^2*smearMass η.profile*fieldEnergy O φ + C*h₀^4)) := by
  obtain ⟨C,hC,anchor_bound⟩ := tagged_long_anchor_square Λ η
  refine ⟨C,hC,?_⟩
  intro M l hl β B x p R h₀ K m O S b h F φ w I hh₀ hK hO cap collar P prob anchors
  let scale := h₀ / Real.sqrt (K^m)
  have hKm := one_le_pow₀ hK (n := m)
  have hs : 1 ≤ Real.sqrt (K^m) := by simpa using Real.sqrt_le_sqrt hKm
  have hspos : 0 < Real.sqrt (K^m) := zero_lt_one.trans_le hs
  have hp : 0 < scale := div_pos hh₀ hspos
  have hsmall : scale ≤ h₀ := div_le_self hh₀.le hs
  have sub : patch S b R scale ⊆ patch S b R h₀ := by
    intro q hq d
    exact ⟨(hq d).1, (hq d).2.trans (by linarith)⟩
  have old := anchor_bound M l hl β B x p R scale K hp hK hO
    ((patchN_mono sub x).trans cap) collar P prob anchors
  have balance : K^m * scale^2 = h₀^2 := by
    unfold scale
    rw [div_pow, Real.sq_sqrt (pow_nonneg (zero_le_one.trans hK) _)]
    field_simp [ne_of_gt (zero_lt_one.trans_le hKm)]
  have fourth : K^m * scale^4 ≤ h₀^4 := calc
    K^m * scale^4 = (K^m * scale^2) * scale^2 := by ring
    _ ≤ h₀^2 * h₀^2 := by
      rw [balance]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hsmall 2) (sq_nonneg _)
    _ = _ := by ring
  rw [pow_succ, ENNReal.ofReal_mul (zero_le_one.trans hKm), mul_assoc]
  apply (mul_le_mul_right old (ENNReal.ofReal (K^m))).trans
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hKm)]
  apply ENNReal.ofReal_le_ofReal
  change K^m * (125*(128*scale^2*smearMass η.profile*fieldEnergy O φ + C*scale^4)) ≤ _
  calc
    _ = 125*(128*(K^m*scale^2)*smearMass η.profile*fieldEnergy O φ + C*(K^m*scale^4)) := by ring
    _ ≤ _ := by rw [balance]; gcongr

end ThermalCrystals.PhysicalBoundary
