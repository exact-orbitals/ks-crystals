import ThermalCrystals.FixedTargetCoolingSpatial
import ThermalCrystals.Uniqueness.ZoneDensity

/-! Comparing with an occupied band over a positive-volume neighborhood of Γ.
The bottom eigenvector may be chosen separately at each momentum. No
measurability of that choice is needed for the physical density comparison. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget

/-- Uniform lower comparison of an occupied orbital with the Γ ground on
nearby momenta yields a strong essential upper bound for the same ground. -/
theorem ground_upper_of_nearby_orbital {L : Lattice} {v d g : Cell → ℝ} {β η a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (B : BlochFDRep L β 0 v d)
    (hd : Integrable d μcell) (hg : MemLp g 2 μcell) {S : Set (Fin 3 → ℝ)}
    (hs : MeasurableSet S) (inside : S ⊆ BZ) (zone : 0 < volume.real S)
    (nearby : ∀ k ∈ S, ∃ i, η ≤ fd β 0 ((B.E k).ε i) ∧ ∀ᵐ x ∂μcell, a*g x^2 ≤ ‖(B.E k).φ i x‖^2) :
    ∀ᵐ x ∂μcell, g x^2 ≤ L.vol*d x/(volume.real S*η*a) := by
  have ig : Integrable (fun x => g x^2) μcell := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  let C := volume.real S * η * a
  have fin := (measure_mono inside).trans_lt (volume_BZ ▸ ENNReal.one_lt_top)
  let : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using fin⟩
  suffices hh : ∀ᵐ x ∂μcell, C*g x^2 ≤ L.vol*d x from hh.mono fun x hx =>
    (le_div_iff₀ (mul_pos (mul_pos zone hη) ha)).mpr (by simpa only [C,mul_comm (g x^2)] using hx)
  apply ae_le_of_forall_setIntegral_le (ig.const_mul C) (hd.const_mul L.vol)
  intro A _ _
  let w := fun k => ∫ x in A, fibreDensity β 0 (B.E k) x ∂μcell
  let m := ∫ x in A, g x^2 ∂μcell
  have iA := FixedTargetCooling.integrable_fibre_set B A
  have iw : IntegrableOn w BZ := iA.integral_prod_left
  have ref (k) (hk : k ∈ S) : ∀ᵐ x ∂μcell, η*(a*g x^2) ≤ fibreDensity β 0 (B.E k) x := by
    obtain ⟨i,oi,cmp⟩ := nearby k hk
    filter_upwards [cmp] with x hx
    apply (mul_le_mul oi hx (mul_nonneg ha.le (sq_nonneg _)) (fd_pos ..).le).trans
    exact (B.summable k (inside hk) x).le_tsum i (fun j _ => mul_nonneg (fd_pos ..).le (sq_nonneg _))
  have point : ∀ᵐ k ∂volume.restrict S, η*a*m ≤ w k := by
    filter_upwards [ae_restrict_mem hs,ae_mono (Measure.restrict_mono inside le_rfl) iA.prod_right_ae] with k hk ik
    have h := integral_mono_ae ((ig.integrableOn.const_mul a).const_mul η) ik (ae_restrict_of_ae (ref k hk))
    change (∫ x in A, η*(a*g x^2) ∂μcell) ≤ w k at h
    simpa only [integral_const_mul,m,mul_assoc] using h
  have h := integral_mono_ae (integrable_const (η*a*m)) (iw.mono_set inside) point
  have H : (volume.real S)*(η*a*m) ≤ ∫ k in BZ, w k := by
    apply (le_trans _ (setIntegral_mono_set iw (.of_forall fun k => integral_nonneg fun x =>
      Uniqueness.fibre_density_nonneg (B.E k) β 0 x) (Eventually.of_forall inside)))
    simpa only [setIntegral_const,smul_eq_mul] using h
  change (∫ x in A, C*g x^2 ∂μcell) ≤ ∫ x in A, L.vol*d x ∂μcell
  rw [integral_const_mul,integral_const_mul,←FixedTargetCooling.integrated_fibre_set B A]
  simpa only [C,w,m,mul_assoc] using H

end ThermalCrystals.ContinuumTarget
