import ThermalCrystals.Ground.FirstLiftCutSecond
import ThermalCrystals.Ground.MixedJetSlice
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # Strong Cartesian differences of the signed second receiver row -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground
open LiftRegularity
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget

section Slices

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem firstLift_weak_axes {f : Space n → H} {g : Fin n → Space n → H}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (axis : ∀ i, ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) • f x) = -∫ x, ψ x • g i x) :
    HasHilbertWeakGradientN f g := by
  intro ψ hd hc v
  let e (i : Fin n) := EuclideanSpace.single i (1 : ℝ)
  have expand : v = ∑ i, v i • e i := by
    simpa [e] using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  have der (x : Space n) : fderiv ℝ ψ x v = ∑ i, v i * fderiv ℝ ψ x (e i) := by
    conv_lhs => rw [expand, map_sum]
    simp only [map_smul, smul_eq_mul]
  have left (i : Fin n) : Integrable (fun x => fderiv ℝ ψ x (e i) • f x) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ (e i))
  have right (i : Fin n) : Integrable (fun x => ψ x • g i x) :=
    ((hg i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hd.continuous hc
  simp only [der, Finset.sum_smul, mul_smul, Finset.smul_sum, smul_comm (ψ _) (v _)]
  rw [integral_finsetSum Finset.univ
    (f := fun i x => v i • (fderiv ℝ ψ x (e i) • f x)) (fun i _ => (left i).smul (v i)),
    integral_finsetSum Finset.univ
    (f := fun i x => v i • (ψ x • g i x)) (fun i _ => (right i).smul (v i))]
  have step (i : Fin n) :
      (∫ x, fderiv ℝ ψ x (e i) • f x) = -∫ x, ψ x • g i x := axis i ψ hd hc
  simp only [integral_smul, step, smul_neg, Finset.sum_neg_distrib]

private theorem firstLift_global_slice {F : Space n × Phys → H} (hf : MemLp F 2 volume) :
    ∀ᵐ y ∂(volume : Measure Phys), MemLp (fun x => F (x,y)) 2 volume := by
  rw [Measure.volume_eq_prod (Space n) Phys] at hf
  filter_upwards [(hf.integrable_norm_pow (by norm_num)).prod_left_ae,
    hf.aestronglyMeasurable.prodMk_right] with y h m
  exact (memLp_two_iff_integrable_sq_norm m).2 h

private theorem firstLift_column_gradient {F : Space n × Phys → H}
    {G : Fin n → Space n × Phys → H}
    (hf : MemLp F 2 volume) (hg : ∀ i, MemLp (G i) 2 volume)
    (axis : ∀ i, ∀ᵐ y ∂(volume : Measure Phys),
      ∀ ψ : Space n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ x, fderiv ℝ ψ x (EuclideanSpace.single i 1) • F (x,y)) =
          -∫ x, ψ x • G i (x,y)) :
    HasHilbertWeakGradientN (jetColumn (mixedSlice F))
      (fun i => jetColumn (mixedSlice (G i))) := by
  have joint : HasMixedWeakGradientX F G := by
    apply mixedWeakGradientX_of_slices_holds (hf.locallyIntegrable (by norm_num))
      (fun i => (hg i).locallyIntegrable (by norm_num))
    filter_upwards [firstLift_global_slice hf,
      ae_all_iff.mpr (fun i => firstLift_global_slice (hg i)), ae_all_iff.mpr axis] with y m d h
    exact firstLift_weak_axes (g := fun i x => G i (x,y)) m d h
  exact weakGradient_congr_ae (joint.hasHilbertWeakGradientN_mixedSlice hf hg)
    (jetColumn_ae (memLp_mixedSlice hf)).symm
    (fun i => (jetColumn_ae (memLp_mixedSlice (hg i))).symm)

private theorem firstLift_column_mass {F : Space n × Phys → H} (hf : MemLp F 2 volume) :
    ‖jetColumn (mixedSlice F)‖^2 = ∫ z, ‖F z‖^2 :=
  (column_norm_sq (memLp_mixedSlice hf)).trans (integral_norm_sq_mixedSlice hf)

private theorem firstLift_column_read {F : Space n × Phys → H} (hf : MemLp F 2 volume) :
    ∀ᵐ x ∂volume, ⇑(jetColumn (mixedSlice F) x) =ᵐ[volume] fun y => F (x,y) := by
  filter_upwards [jetColumn_ae (memLp_mixedSlice hf), ae_memLp_mixedSlice hf] with x e h
  rw [show jetColumn (mixedSlice F) x = mixedSlice F x from e]
  exact coeFn_mixedSlice h

end Slices

attribute [local instance] InnerProductSpace.complexToReal

end ThermalCrystals.Ground
