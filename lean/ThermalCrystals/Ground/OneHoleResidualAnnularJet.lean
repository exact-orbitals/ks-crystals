import ThermalCrystals.Ground.OneHoleResidualAnnularAdjoint
import ThermalCrystals.Ground.OneHoleResidualJetBase
import ThermalCrystals.Ground.OneHoleAmbientJetLift
import ThermalCrystals.Ground.GenericAngularCuspDirection
import ThermalCrystals.Ground.LiftPhysicalModeTests

/-! # The one-hole jet on annular radial tests

Two Cartesian integrations by parts give the radial adjoint of the kinetic
term. One gives the divergence of the drift. The test vanishes near zero.
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology InnerProductSpace

namespace ThermalCrystals.Ground.AnnularResidual

open CuspRadialTests ColumnEngine LiftRegularity
open private radial_compact from ThermalCrystals.Ground.LiftPhysicalModeTests

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n k : ℕ} {R : ℝ} {f : ℝ → ℝ}

private def axis (i : Fin n) : Eu n := EuclideanSpace.single i 1

private def flux (f : ℝ → ℝ) (i : Fin n) (x : Eu n) := f ‖x‖ * cuspDirection i x

private theorem radial_smooth (hf : Good R f) : ContDiff ℝ ∞ (fun x : Eu n => f ‖x‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have h₀ : (0 : ℝ) ∉ tsupport f := fun h => (lt_irrefl (0 : ℝ)) (hf.2.2 h).1
    have near := (notMem_tsupport_iff_eventuallyEq.mp h₀).comp_tendsto
      (show Tendsto (fun y : Eu n => ‖y‖) (𝓝 0) (𝓝 0) by
        simpa using (continuous_norm : Continuous (fun y : Eu n => ‖y‖)).tendsto 0)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq near
  exact hf.1.contDiffAt.comp x (contDiffAt_norm ℝ hx)

private theorem flux_smooth (hf : Good R f) (i : Fin n) : ContDiff ℝ ∞ (flux f i) := by
  have eq : flux f i = fun x : Eu n => (f ‖x‖ / ‖x‖) * x i := by
    funext x
    simp only [flux, cuspDirection, div_eq_mul_inv]
    ring
  rw [eq]
  exact (radial_smooth hf.div).mul (EuclideanSpace.proj i : Eu n →L[ℝ] ℝ).contDiff

private theorem flux_compact (hf : Good R f) (i : Fin n) : HasCompactSupport (flux f i) :=
  (radial_compact (n := n) hf.2.1).mul_right (f' := cuspDirection i)

private theorem radial_partial (hf : Good R f) (i : Fin n) {x : Eu n} (hx : x ≠ 0) :
    fderiv ℝ (fun y : Eu n => f ‖y‖) x (axis i) = flux (deriv f) i x := by
  have hd := (hf.1.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (cusp_norm_hasFDerivAt hx)
  change HasFDerivAt (fun y : Eu n => f ‖y‖) _ x at hd
  rw [hd.fderiv]
  simp [flux, axis, cuspDirection, EuclideanSpace.inner_single_right, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc]

private theorem flux_divergence (hf : Good R f) {x : Eu n} (hx : x ≠ 0) :
    (∑ i, fderiv ℝ (flux f i) x (axis i)) = divRad n f ‖x‖ := by
  have entry (i : Fin n) : fderiv ℝ (flux f i) x (axis i) =
      f ‖x‖ * cuspDirectionDerivative i i x + deriv f ‖x‖ * (cuspDirection i x)^2 := by
    have hi : DifferentiableAt ℝ (cuspDirection i) x := by
      have inv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x
        (cusp_norm_hasFDerivAt hx)
      change DifferentiableAt ℝ (fun y : Eu n => y i / ‖y‖) x
      simp only [div_eq_mul_inv]
      exact ((EuclideanSpace.proj i : Eu n →L[ℝ] ℝ).hasFDerivAt.mul inv).differentiableAt
    have hp : fderiv ℝ (cuspDirection i) x (axis i) = cuspDirectionDerivative i i x :=
      cuspDirection_partial i i hx
    unfold flux
    rw [fderiv_fun_mul ((radial_smooth hf).differentiable (by simp) x) hi]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hp, radial_partial hf i hx, flux]
    ring
  simp only [entry, Finset.sum_add_distrib, ← Finset.mul_sum,
    cuspDirection_sq_sum hx, cuspDirection_divergence hx, divRad, div_eq_mul_inv]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : List (Fin n) → Eu n → H} {p : ℕ}

private theorem component (hj : IsHilbertSobolevJet p J) (w : List (Fin n)) (hw : w.length < p)
    (i : Fin n) {φ : Eu n → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • J (i :: w) x) = -(∫ x, fderiv ℝ φ x (axis i) • J w x) := by
  rw [hj.weak w hw φ hs hc (axis i), neg_neg]
  simp [axis, PiLp.single_apply, ite_smul]

-- Strong measurability comes from MemLp. No measurable structure on H
-- or separability of the whole target is needed for these tests.
private theorem compact_test {u : Eu n → H} (hu : MemLp u 2 volume)
    {g : Eu n → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => g x • u x) volume :=
  (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hg hc

private theorem flux_ibp [NeZero n] (hj : IsHilbertSobolevJet p J) (hp : 0 < p) (hf : Good R f) :
    (∫ x, ∑ i, flux f i x • J [i] x) = -(∫ x, divRad n f ‖x‖ • J [] x) := by
  have hi (i : Fin n) : Integrable (fun x => flux f i x • J [i] x) volume :=
    compact_test (hj.memLp [i] (Nat.succ_le_of_lt hp))
      (flux_smooth hf i).continuous (flux_compact hf i)
  have hd (i : Fin n) : Integrable (fun x => fderiv ℝ (flux f i) x (axis i) • J [] x) volume :=
    compact_test (hj.memLp [] (Nat.zero_le _))
      (((flux_smooth hf i).continuous_fderiv (by simp)).clm_apply continuous_const)
      (((flux_compact hf i).fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Eu n →L[ℝ] ℝ => L (axis i)) (by simp))
  have h (i : Fin n) := component hj [] hp i (flux_smooth hf i) (flux_compact hf i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [h]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hd i)]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : Eu n)] with x hx
  rw [← Finset.sum_smul, flux_divergence hf hx]

private theorem lap_ibp [NeZero n] (hj : IsHilbertSobolevJet p J) (hp : 1 < p) (hf : Good R f) :
    (∫ x : Eu n, ∑ i, f ‖x‖ • J [i,i] x) = ∫ x, divRad n (deriv f) ‖x‖ • J [] x := by
  have hi (i : Fin n) : Integrable (fun x => f ‖x‖ • J [i,i] x) volume :=
    compact_test (hj.memLp [i,i] (Nat.succ_le_of_lt hp))
      (hf.1.continuous.comp continuous_norm) (radial_compact hf.2.1)
  have hd (i : Fin n) : Integrable (fun x => flux (deriv f) i x • J [i] x) volume :=
    compact_test (hj.memLp [i] (by simp <;> omega))
      (flux_smooth hf.deriv i).continuous (flux_compact hf.deriv i)
  have h (i : Fin n) : (∫ x : Eu n, f ‖x‖ • J [i,i] x) = -(∫ x, flux (deriv f) i x • J [i] x) := by
    rw [component hj [i] hp i (radial_smooth hf) (radial_compact hf.2.1)]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : Eu n)] with x hx
    rw [radial_partial hf i hx]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [h]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hd i),
    flux_ibp hj (by omega) hf.deriv, neg_neg]

private theorem rad_integrable (hf : Good R f) {u : Eu n → H} (hu : MemLp u 2 volume) :
    Integrable (fun x => f ‖x‖ • u x) volume :=
  compact_test hu (hf.1.continuous.comp continuous_norm) (radial_compact hf.2.1)

/-- The test may be any good profile of the original normalized annular function. -/
theorem jet_adjoint {J : List (Fin (2*k+3)) → PartialWaveSpace k → H}
    (hj : IsHilbertSobolevJet (k+4) J) (κ b : ℝ) (hf : Good R f) :
    (∫ x : PartialWaveSpace k, f ‖x‖ • oneHoleResidualJetBase κ b J x) =
      ∫ x : PartialWaveSpace k, adjointRad k κ b f ‖x‖ • J [] x := by
  letI : NeZero (2*k+3) := ⟨by omega⟩
  have m := hj.memLp [] (Nat.zero_le _)
  have h₀ := rad_integrable hf m
  have h₁ := rad_integrable (good_divRad (2*k+3) hf) m
  have h₂ := rad_integrable (good_divRad (2*k+3) hf.deriv) m
  have hL : Integrable (fun x : PartialWaveSpace k => ∑ i, f ‖x‖ • J [i,i] x) volume :=
    integrable_finsetSum _ fun i _ => rad_integrable hf (hj.memLp [i,i] (by simp <;> omega))
  have hD : Integrable (fun x : PartialWaveSpace k => ∑ i, flux f i x • J [i] x) volume :=
    integrable_finsetSum _ fun i _ => compact_test (hj.memLp [i] (by simp <;> omega))
      (flux_smooth hf i).continuous (flux_compact hf i)
  have initial (x : PartialWaveSpace k) : f ‖x‖ • oneHoleResidualJetBase κ b J x =
      (1 / 2 : ℝ) • (∑ i, f ‖x‖ • J [i,i] x) -
      κ • (∑ i, flux f i x • J [i] x) + b • (f ‖x‖ • J [] x) := by
    simp only [oneHoleResidualJetBase, smul_add, smul_sub, Finset.smul_sum, smul_smul,
      flux, cuspDirection, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have final (x : PartialWaveSpace k) : adjointRad k κ b f ‖x‖ • J [] x =
      (1 / 2 : ℝ) • (divRad (2*k+3) (deriv f) ‖x‖ • J [] x) +
      κ • (divRad (2*k+3) f ‖x‖ • J [] x) + b • (f ‖x‖ • J [] x) := by
    simp only [adjointRad, add_smul, mul_smul]
  have hLap : Integrable (fun x : PartialWaveSpace k =>
      (1 / 2 : ℝ) • ∑ i, f ‖x‖ • J [i,i] x) volume := hL.smul (1 / 2 : ℝ)
  have hDrift : Integrable (fun x : PartialWaveSpace k =>
      κ • ∑ i, flux f i x • J [i] x) volume := hD.smul κ
  have hBase : Integrable (fun x => b • (f ‖x‖ • J [] x)) volume := h₀.smul b
  have hLap' : Integrable (fun x =>
      (1 / 2 : ℝ) • (divRad (2*k+3) (deriv f) ‖x‖ • J [] x)) volume := h₂.smul (1 / 2 : ℝ)
  have hDrift' : Integrable (fun x =>
      κ • (divRad (2*k+3) f ‖x‖ • J [] x)) volume := h₁.smul κ
  have hLeft : Integrable (fun x : PartialWaveSpace k =>
      (1 / 2 : ℝ) • (∑ i, f ‖x‖ • J [i,i] x) - κ • (∑ i, flux f i x • J [i] x)) volume :=
    hLap.sub hDrift
  have hRight : Integrable (fun x =>
      (1 / 2 : ℝ) • (divRad (2*k+3) (deriv f) ‖x‖ • J [] x) +
      κ • (divRad (2*k+3) f ‖x‖ • J [] x)) volume := hLap'.add hDrift'
  simp_rw [initial, final]
  rw [integral_add hLeft hBase, integral_sub hLap hDrift,
    integral_add hRight hBase, integral_add hLap' hDrift']
  simp only [integral_smul, lap_ibp hj (by omega) hf, flux_ibp hj (by omega) hf,
    smul_neg, sub_neg_eq_add]

end ThermalCrystals.Ground.AnnularResidual
