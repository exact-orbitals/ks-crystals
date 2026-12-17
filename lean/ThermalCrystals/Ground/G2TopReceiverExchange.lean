import ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Receiver distributions of the last X derivative -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground
open DyadicAssembly
open private liftedDrift_iterated_mixed_identity from ThermalCrystals.Ground.TwoHoleLiftedDriftCommutator

namespace G2Top
variable {n p : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

def dx (i : Fin n) (φ : Space n × Phys → ℝ) (z : Space n × Phys) :=
  fderiv ℝ φ z (EuclideanSpace.single i 1,0)

def dy (j : Fin 3) (φ : Space n × Phys → ℝ) (z : Space n × Phys) :=
  fderiv ℝ φ z (0,EuclideanSpace.single j 1)

private theorem dx_dy (i : Fin n) (j : Fin 3) {φ : Space n × Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    dx i (dy j φ) = dy j (dx i φ) := by
  funext z
  have h (a b : Space n × Phys) :
      fderiv ℝ (fun x => fderiv ℝ φ x b) z a = fderiv ℝ (fderiv ℝ φ) z a b := by
    rw [fderiv_clm_apply ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const _)]
    simp
  unfold dx dy
  rw [h,h]
  exact ((hφ.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq _ _

private theorem x_support (w : List (Fin n)) (φ : Space n × Phys → ℝ) :
    tsupport (mixedTestDerivX w φ) ⊆ tsupport φ := by
  induction w generalizing φ with
  | nil => exact Subset.rfl
  | cons i w ih =>
    exact (ih (dx i φ)).trans (tsupport_fderiv_apply_subset ℝ _)

/-- The given joint top row differentiates the last available G1
row once. The source only has to agree with G1 inside the open chart. -/
theorem last_x {U : Set (Space n × Phys)}
    {J : List (Fin n) → List (Fin 3) → Space n × Phys → K} (hJ : IsMixedSobolevJet p 2 J)
    {w : List (Fin n)} (hw : w.length = p) (i : Fin n)
    {F f : Space n × Phys → K}
    (hbase : ∀ᵐ z ∂volume, z ∈ U → J [] [] z = F z)
    (hrow : ∀ φ : Space n × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (-1 : ℝ)^(i :: w).length • (∫ z, mixedTestDerivX (i :: w) φ z • F z) = ∫ z, φ z • f z)
    (φ : Space n × Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    (∫ z, dx i φ z • J w [] z) = -∫ z, φ z • f z := by
  have hJ' : IsMixedSobolevJet p 0 J :=
    ⟨fun u v hu hv => hJ.memLp u v hu (hv.trans (Nat.zero_le _)),
     fun u v hu hv => hJ.weakX u v hu (hv.trans (Nat.zero_le _)),
     fun _ _ _ hv => (Nat.not_lt_zero _ hv).elim⟩
  have hd : ContDiff ℝ ∞ (dx i φ) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h := liftedDrift_iterated_mixed_identity hJ' w [] (by simpa using hw.le)
    (dx i φ) hd (hc.fderiv_apply ℝ _)
  rw [List.append_nil] at h
  have he : (∫ z, mixedTestDerivX (i :: w) φ z • F z) =
      ∫ z, mixedTestDerivX w (dx i φ) z • J [] [] z := by
    apply integral_congr_ae
    filter_upwards [hbase] with z hz
    change mixedTestDerivX (i :: w) φ z • F z = mixedTestDerivX (i :: w) φ z • J [] [] z
    by_cases hmem : z ∈ tsupport (mixedTestDerivX (i :: w) φ)
    · rw [hz (hs (x_support _ _ hmem))]
    · rw [image_eq_zero_of_notMem_tsupport hmem,zero_smul,zero_smul]
  rw [← hrow φ hφ hc hs,he,List.length_cons,pow_succ',mul_smul,neg_one_smul,neg_neg,h]

end G2Top
end ThermalCrystals.Ground
