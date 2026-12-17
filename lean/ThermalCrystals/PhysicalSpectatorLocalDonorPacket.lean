import ThermalCrystals.LocalBlobCellWindow
import ThermalCrystals.UniformSelfSource
import ThermalCrystals.FermionSector

/-! A positive smooth physical packet captures every momentum in a prescribed
energy ball. The squared frame constant contains exactly one inverse
supercell volume. -/
noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff
namespace ThermalCrystals.PhysicalSpectator
open BlobBudget

private theorem character_deficit (S : Lattice) (k : Fin 3 → ℤ) (x : Phys) :
    1 - (UnitAddTorus.mFourier k (greenProjection S x)).re ≤ S.kin 0 k * ‖x‖^2 := by
  let t := ∑ i, S.momentum 0 k i * x i
  have he : (UnitAddTorus.mFourier k (greenProjection S x)).re = Real.cos t := by
    change (S.lift (fun θ => UnitAddTorus.mFourier k θ) x).re = _
    rw [Uniqueness.lift_mFourier_exp]
    have eqn : (∑ i, Complex.I * (S.momentum 0 k i : ℂ) * (x i : ℂ)) = (t : ℂ)*Complex.I := by
      simp [t, Fin.sum_univ_three]; ring
    rw [eqn, Complex.exp_mul_I]; simp [← Complex.ofReal_cos]
  rw [he]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S.momentum 0 k) (fun i => x i)
  have nv : (∑ i, (x i)^2) = ‖x‖^2 := by rw [EuclideanSpace.real_norm_sq_eq]
  rw [nv] at cs
  have hc := Real.cos_two_mul_eq_one_sub (t/2)
  rw [show 2*(t/2) = t by ring] at hc
  unfold Lattice.kin
  nlinarith only [Real.sin_sq_le_sq (x:=t/2),hc,cs]

private theorem packet_test {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0<a) :
    blobRoot u a 0 ∈ CoulombSystems.testFns univ := by
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') (0:Phys)
  exact ⟨contDiff_const.mul ht.1,ht.2.1.mul_left,subset_univ _⟩

/-- The same smooth packet on each physical torus, expressed in reduced
coordinates. -/
def donorSpatialPacket {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice) {a : ℝ} (ha : 0<a) : C(Cell,ℂ) :=
  ⟨fun θ => (periodizedSmear S (blobRoot u a 0) θ : ℂ),
    Complex.continuous_ofReal.comp (continuous_of_isSmoothCell
      (periodizedSmear_smooth S (packet_test hu ha).1 (packet_test hu ha).2.1))⟩

theorem donorSpatialPacket_unit {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice) {a : ℝ}
    (ha : 0<a) (hr : a ≤ greenInjectivityRadius S) :
    (∫ θ, ‖donorSpatialPacket hu S ha θ‖^2 ∂cellMeasure S) = 1 := by
  have h := cellWindowPair_mass hu S ha hr 1 0 0
  have zero (θ : Cell) : periodizedSmear S (fun _ => 0) θ = 0 := by
    obtain ⟨x,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
      ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ
    change periodizedSmear S (fun _ => 0) (toCell x) = 0
    rw [periodizedSmear_toCell]
    simp
  simpa [donorSpatialPacket,cellWindowPair,cellWindowPhase,zero,Complex.norm_real] using h

theorem donorSpatialPacket_mass_pos {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0<a) :
    0 < ∫ x, blobRoot u a 0 x := by
  have ht := packet_test hu ha
  have pos x : 0 ≤ blobRoot u a 0 x := mul_nonneg (Real.sqrt_nonneg _) (hu.root_nonneg _)
  have exists_x : ∃ x, blobRoot u a 0 x ≠ 0 := by
    by_contra! zero
    have h := blob_mass hu ha (0:Phys)
    simp [zero] at h
  obtain ⟨x,hx⟩ := exists_x
  exact ht.1.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero ht.2.1 pos hx

/-- Uniform low-energy Fourier weight, including the physical volume factor
from the normalization of the canonical one-particle plane waves. -/
theorem donorSpatialPacket_fourier {u : Phys → ℝ} (hu : UnitBlob u) (S : Lattice) {a E : ℝ}
    (ha : 0<a) (hr : a ≤ greenInjectivityRadius S) (small : E*a^2 ≤ 1/2)
    (k : Fin 3 → ℤ) (hk : S.kin 0 k ≤ E) :
    ((∫ x, blobRoot u a 0 x)/2)^2 / S.vol ≤
    ‖coeff (donorSpatialPacket hu S ha) (-k)/constantOrbitalValue S‖^2 := by
  let f := blobRoot u a 0
  let P := periodizedSmear S f
  have nonneg x : 0 ≤ f x := mul_nonneg (Real.sqrt_nonneg _) (hu.root_nonneg _)
  have point θ : P θ/2 ≤ (UnitAddTorus.mFourier k θ).re * P θ := by
    rcases cellWindow_common_lift hu S ha hr 0 θ with h|⟨x,rfl,hx,h⟩
    · have hz : P θ=0 := by simpa [P,f] using h (fun _ => 1)
      simp [hz]
    · have he : P (greenProjection S x)=f x := by simpa [P,f] using h (fun _ => 1)
      rw [he]
      have hnorm : ‖x‖≤a := by simpa using hx.le
      have b := mul_le_mul hk (sq_le_sq₀ (norm_nonneg _) ha.le |>.mpr hnorm)
        (sq_nonneg _) (le_trans (kin_nonneg S 0 k) hk)
      have hchar := character_deficit S k x
      linarith only [mul_le_mul_of_nonneg_right (show 1/2 ≤ (UnitAddTorus.mFourier k (greenProjection S x)).re by linarith) (nonneg x)]
  have hp := continuous_of_isSmoothCell (periodizedSmear_smooth S (packet_test hu ha).1 (packet_test hu ha).2.1)
  have hi : Integrable (fun θ => UnitAddTorus.mFourier k θ * (P θ : ℂ)) μcell :=
    ((UnitAddTorus.mFourier k).continuous.mul (Complex.continuous_ofReal.comp hp)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have mass := periodizedSmear_mass S (packet_test hu ha).1 (packet_test hu ha).2.1
  have hv := vol_pos S
  change (∫ θ, P θ ∂cellMeasure S) = ∫ x, f x at mass
  rw [cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal hv.le,smul_eq_mul] at mass
  have cmp := integral_mono (hp.integrable_of_hasCompactSupport (μ:=μcell) (.of_compactSpace _)|>.div_const 2)
    (((Complex.continuous_re.comp (UnitAddTorus.mFourier k).continuous).mul hp).integrable_of_hasCompactSupport (.of_compactSpace _)) point
  have realCoeff : (coeff (donorSpatialPacket hu S ha) (-k)).re = ∫ θ, (UnitAddTorus.mFourier k θ).re * P θ ∂μcell := by
    rw [coeff,neg_neg]
    change (∫ θ, UnitAddTorus.mFourier k θ * (P θ:ℂ) ∂μcell).re = _
    exact (integral_re hi).symm.trans (integral_congr_ae (ae_of_all _ (fun θ => by change ((UnitAddTorus.mFourier k θ)*(P θ:ℂ)).re = _; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero])))
  change (∫ θ, P θ/2 ∂μcell) ≤ ∫ θ, (UnitAddTorus.mFourier k θ).re * P θ ∂μcell at cmp
  rw [integral_div,←realCoeff] at cmp
  have co := cmp.trans (Complex.re_le_norm _)
  have lo : (∫ x, f x)/2 ≤ ‖coeff (donorSpatialPacket hu S ha) (-k)‖*S.vol := by
    rw [←mass]
    linarith only [mul_le_mul_of_nonneg_right co hv.le]
  have sq := (sq_le_sq₀ (div_nonneg (integral_nonneg nonneg) (by norm_num) : 0 ≤ (∫ x, f x)/2)
    (mul_nonneg (norm_nonneg _) hv.le)).mpr lo
  rw [norm_div,div_pow (‖coeff _ _‖) (‖constantOrbitalValue S‖)]
  have val : ‖constantOrbitalValue S‖^2 = S.vol⁻¹ := by
    simp [constantOrbitalValue,Complex.norm_real,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,Real.sq_sqrt hv.le]
  rw [val,div_inv_eq_mul]
  apply (div_le_iff₀ hv).mpr
  exact sq.trans_eq (by ring)

end ThermalCrystals.PhysicalSpectator
