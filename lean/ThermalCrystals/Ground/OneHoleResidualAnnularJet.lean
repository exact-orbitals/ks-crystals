module

public import ThermalCrystals.Ground.OneHoleResidualAnnularAdjoint
public import ThermalCrystals.Ground.OneHoleResidualJetBounds
public import ThermalCrystals.Ground.OneHoleAmbientJetLift
public import ThermalCrystals.Ground.AngularCuspDirection
public import ThermalCrystals.Ground.LiftModeTests

/-! # The one-hole jet on annular radial tests

Two Cartesian integrations by parts give the radial adjoint of the kinetic
term. One gives the divergence of the drift. The test vanishes near zero.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology InnerProductSpace

namespace ThermalCrystals.Ground.AnnularResidual

open CuspRadialTests ColumnRegularity LiftRegularity

variable {n k : ℕ} {R : ℝ} {f : ℝ → ℝ}

/-- The unit vector in the i-th Cartesian direction. -/
private def axis (i : Fin n) : Euclid n := EuclideanSpace.single i 1

/-- The i-th component of the radial vector field with profile f. -/
private def flux (f : ℝ → ℝ) (i : Fin n) (x : Euclid n) := f ‖x‖ * cuspDirection i x

private theorem radial_smooth (hf : IsRadialTest R f) : ContDiff ℝ ∞ (fun x : Euclid n => f ‖x‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have h₀ : (0 : ℝ) ∉ tsupport f := fun h => (lt_irrefl (0 : ℝ)) (hf.2.2 h).1
    have near := (notMem_tsupport_iff_eventuallyEq.mp h₀).comp_tendsto
      (show Tendsto (fun y : Euclid n => ‖y‖) (𝓝 0) (𝓝 0) by
        simpa using (continuous_norm : Continuous (fun y : Euclid n => ‖y‖)).tendsto 0)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq near
  exact hf.1.contDiffAt.comp x (contDiffAt_norm ℝ hx)

private theorem flux_smooth (hf : IsRadialTest R f) (i : Fin n) : ContDiff ℝ ∞ (flux f i) := by
  have eq : flux f i = fun x : Euclid n => (f ‖x‖ / ‖x‖) * x i := by
    funext x
    simp only [flux, cuspDirection, div_eq_mul_inv]
    ring
  rw [eq]
  exact (radial_smooth hf.div).mul (EuclideanSpace.proj i : Euclid n →L[ℝ] ℝ).contDiff

private theorem flux_compact (hf : IsRadialTest R f) (i : Fin n) : HasCompactSupport (flux f i) :=
  (radial_compact (n := n) hf.2.1).mul_right (f' := cuspDirection i)

private theorem radial_partial (hf : IsRadialTest R f) (i : Fin n) {x : Euclid n} (hx : x ≠ 0) :
    fderiv ℝ (fun y : Euclid n => f ‖y‖) x (axis i) = flux (deriv f) i x := by
  have hd := (hf.1.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_euclidean_norm hx)
  change HasFDerivAt (fun y : Euclid n => f ‖y‖) _ x at hd
  rw [hd.fderiv]
  simp [flux, axis, cuspDirection, EuclideanSpace.inner_single_right, div_eq_mul_inv,
    mul_comm, mul_left_comm]

private theorem flux_divergence (hf : IsRadialTest R f) {x : Euclid n} (hx : x ≠ 0) :
    (∑ i, fderiv ℝ (flux f i) x (axis i)) = divRad n f ‖x‖ := by
  have entry (i : Fin n) : fderiv ℝ (flux f i) x (axis i) =
      f ‖x‖ * cuspDirectionDerivative i i x + deriv f ‖x‖ * (cuspDirection i x)^2 := by
    have hi : DifferentiableAt ℝ (cuspDirection i) x := by
      have inv := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x
        (hasFDerivAt_euclidean_norm hx)
      change DifferentiableAt ℝ (fun y : Euclid n => y i / ‖y‖) x
      simp only [div_eq_mul_inv]
      exact ((EuclideanSpace.proj i : Euclid n →L[ℝ] ℝ).hasFDerivAt.mul inv).differentiableAt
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
    {J : List (Fin n) → Euclid n → H} {p : ℕ}

omit [CompleteSpace H] in
private theorem component (hj : IsHilbertSobolevJet p J) (w : List (Fin n)) (hw : w.length < p)
    (i : Fin n) {φ : Euclid n → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x • J (i :: w) x) = -(∫ x, fderiv ℝ φ x (axis i) • J w x) := by
  rw [hj.weak w hw φ hs hc (axis i), neg_neg]
  simp [axis, PiLp.single_apply, ite_smul]

-- Square integrability supplies strong measurability of the tested columns.

omit [CompleteSpace H] in
private theorem compact_test {u : Euclid n → H} (hu : MemLp u 2 volume)
    {g : Euclid n → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => g x • u x) volume :=
  (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hg hc

omit [CompleteSpace H] in
private theorem flux_ibp [NeZero n] (hj : IsHilbertSobolevJet p J) (hp : 0 < p) (hf : IsRadialTest R f) :
    (∫ x, ∑ i, flux f i x • J [i] x) = -(∫ x, divRad n f ‖x‖ • J [] x) := by
  have hi (i : Fin n) : Integrable (fun x => flux f i x • J [i] x) volume :=
    compact_test (hj.memLp [i] (Nat.succ_le_of_lt hp))
      (flux_smooth hf i).continuous (flux_compact hf i)
  have hd (i : Fin n) : Integrable (fun x => fderiv ℝ (flux f i) x (axis i) • J [] x) volume :=
    compact_test (hj.memLp [] (Nat.zero_le _))
      (((flux_smooth hf i).continuous_fderiv (by simp)).clm_apply continuous_const)
      (((flux_compact hf i).fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : Euclid n →L[ℝ] ℝ => L (axis i)) (by simp))
  have h (i : Fin n) := component hj [] hp i (flux_smooth hf i) (flux_compact hf i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [h]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hd i)]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : Euclid n)] with x hx
  rw [← Finset.sum_smul, flux_divergence hf hx]

omit [CompleteSpace H] in
private theorem lap_ibp [NeZero n] (hj : IsHilbertSobolevJet p J) (hp : 1 < p) (hf : IsRadialTest R f) :
    (∫ x : Euclid n, ∑ i, f ‖x‖ • J [i,i] x) = ∫ x, divRad n (deriv f) ‖x‖ • J [] x := by
  have hi (i : Fin n) : Integrable (fun x => f ‖x‖ • J [i,i] x) volume :=
    compact_test (hj.memLp [i,i] (Nat.succ_le_of_lt hp))
      (hf.1.continuous.comp continuous_norm) (radial_compact hf.2.1)
  have hd (i : Fin n) : Integrable (fun x => flux (deriv f) i x • J [i] x) volume :=
    compact_test (hj.memLp [i] (by simp; omega))
      (flux_smooth hf.deriv i).continuous (flux_compact hf.deriv i)
  have h (i : Fin n) : (∫ x : Euclid n, f ‖x‖ • J [i,i] x) = -(∫ x, flux (deriv f) i x • J [i] x) := by
    rw [component hj [i] hp i (radial_smooth hf) (radial_compact hf.2.1)]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : Euclid n)] with x hx
    rw [radial_partial hf i hx]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [h]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hd i),
    flux_ibp hj (by omega) hf.deriv, neg_neg]

omit [CompleteSpace H] in
private theorem rad_integrable (hf : IsRadialTest R f) {u : Euclid n → H} (hu : MemLp u 2 volume) :
    Integrable (fun x => f ‖x‖ • u x) volume :=
  compact_test hu (hf.1.continuous.comp continuous_norm) (radial_compact hf.2.1)

omit [CompleteSpace H] in
/-- The test may be any good profile of the original normalized annular function. -/
theorem jet_adjoint {J : List (Fin (2*k+3)) → MixedSobolev.PartialWaveSpace k → H}
    (hj : IsHilbertSobolevJet (k+4) J) (κ b : ℝ) (hf : IsRadialTest R f) :
    (∫ x : MixedSobolev.PartialWaveSpace k, f ‖x‖ • oneHoleResidualJetBase κ b J x) =
      ∫ x : MixedSobolev.PartialWaveSpace k, adjointRad k κ b f ‖x‖ • J [] x := by
  let : NeZero (2*k+3) := ⟨by omega⟩
  have m := hj.memLp [] (Nat.zero_le _)
  have h₀ := rad_integrable hf m
  have h₁ := rad_integrable (isRadialTest_divRad (2*k+3) hf) m
  have h₂ := rad_integrable (isRadialTest_divRad (2*k+3) hf.deriv) m
  have hL : Integrable (fun x : MixedSobolev.PartialWaveSpace k => ∑ i, f ‖x‖ • J [i,i] x) volume :=
    integrable_finsetSum _ fun i _ => rad_integrable hf (hj.memLp [i,i] (by simp))
  have hD : Integrable (fun x : MixedSobolev.PartialWaveSpace k => ∑ i, flux f i x • J [i] x) volume :=
    integrable_finsetSum _ fun i _ => compact_test (hj.memLp [i] (by simp))
      (flux_smooth hf i).continuous (flux_compact hf i)
  have initial (x : MixedSobolev.PartialWaveSpace k) : f ‖x‖ • oneHoleResidualJetBase κ b J x =
      (1 / 2 : ℝ) • (∑ i, f ‖x‖ • J [i,i] x) -
      κ • (∑ i, flux f i x • J [i] x) + b • (f ‖x‖ • J [] x) := by
    simp only [oneHoleResidualJetBase, smul_add, smul_sub, Finset.smul_sum, smul_smul,
      flux, cuspDirection, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have final (x : MixedSobolev.PartialWaveSpace k) : adjointRad k κ b f ‖x‖ • J [] x =
      (1 / 2 : ℝ) • (divRad (2*k+3) (deriv f) ‖x‖ • J [] x) +
      κ • (divRad (2*k+3) f ‖x‖ • J [] x) + b • (f ‖x‖ • J [] x) := by
    simp only [adjointRad, add_smul, mul_smul]
  have hLap : Integrable (fun x : MixedSobolev.PartialWaveSpace k =>
      (1 / 2 : ℝ) • ∑ i, f ‖x‖ • J [i,i] x) volume := hL.smul (1 / 2 : ℝ)
  have hDrift : Integrable (fun x : MixedSobolev.PartialWaveSpace k =>
      κ • ∑ i, flux f i x • J [i] x) volume := hD.smul κ
  have hBase : Integrable (fun x => b • (f ‖x‖ • J [] x)) volume := h₀.smul b
  have hLap' : Integrable (fun x =>
      (1 / 2 : ℝ) • (divRad (2*k+3) (deriv f) ‖x‖ • J [] x)) volume := h₂.smul (1 / 2 : ℝ)
  have hDrift' : Integrable (fun x =>
      κ • (divRad (2*k+3) f ‖x‖ • J [] x)) volume := h₁.smul κ
  have hLeft : Integrable (fun x : MixedSobolev.PartialWaveSpace k =>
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
