module

public import ThermalCrystals.PrescribedDensitySpectralProduct
public import ThermalCrystals.PrescribedDensitySpectralGradientTail
public import ThermalCrystals.PrescribedDensitySpectralCompression
public import ThermalCrystals.PrescribedDensitySpectralGradientEstimate
public import ThermalCrystals.PrescribedDensitySpectralMomentEstimate

/-! The squared gradients of the orbitals of one Bloch fibre, summed with their Fermi–Dirac
occupations, as functions in `L²`. They are bounded, and approximated by finitely many Fourier
modes, uniformly for potentials in an `L²` ball. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit ForwardRegularity ThermalCrystals.Quotient
local notation "X" => Lp ℂ 4 μcell
local notation "V" => Lp ℝ 2 μcell
local notation "Mode" => Fin 3 → ℤ

theorem gradientH1 {L : Lattice} {v : V} {k : BZ} (E : Eigenbasis L v k.val) (i : ℕ) (a : Fin 3) :
    MemH1 (covGrad L k.val (E.eigen i).1.1 a : Cell → ℂ) :=
  ((Response.gradient_energy_ball L (norm_nonneg v)).choose_spec.2 v le_rfl k E i a).1

/-- The component `a` of `(∇ + ik) φᵢ` in `L⁴`. -/
def fibreGradient {L : Lattice} {v : V} {k : BZ} (E : Eigenbasis L v k.val) (i : ℕ) (a : Fin 3) : X :=
  quarticClass (gradientH1 E i a)

/-- The sum `Σᵢ f(εᵢ) |((∇ + ik) φᵢ)ₐ|²` in `L²`. -/
def gradientDiagonal {L : Lattice} {v : V} {k : BZ} (E : Eigenbasis L v k.val) (β μ : ℝ) (a : Fin 3) : V :=
  ∑' i, fd β μ (E.ε i) • gradientPair (fibreGradient E i a) (fibreGradient E i a)

/-- The Fourier symbol `i (Gₘ + k)ₐ` of the component `a` of `∇ + ik`. -/
def gradWeight (L : Lattice) (k : BZ) (a : Fin 3) (m : Mode) : ℂ := Complex.I * (L.momentum k.val m a : ℂ)

theorem continuous_gradWeight (L : Lattice) (a : Fin 3) : Continuous (fun k => gradWeight L k a) := by
  apply continuous_pi
  intro m
  unfold gradWeight Lattice.momentum Matrix.mulVec dotProduct
  simp only [Pi.smul_apply,smul_eq_mul]
  apply continuous_const.mul
  apply Complex.continuous_ofReal.comp
  apply continuous_const.mul
  exact continuous_finsetSum (f:=fun j (k : BZ) => L.A⁻¹.transpose a j * ((m j:ℝ)+k.val j)) Finset.univ
    (fun j _ => continuous_const.mul (continuous_const.add ((continuous_apply j).comp continuous_subtype_val)))

private theorem gradProjection (L : Lattice) {v : V} {k : BZ} (E : Eigenbasis L v k.val)
    (i a) (Q : Finset Mode) (x : Cell) :
    fourierSection Q (covGrad L k.val (E.eigen i).1.1 a) x =
      ∑ m ∈ Q, gradWeight L k a m*UnitAddTorus.mFourier m x*coeff (E.φ i) m := by
  simp only [fourierSection,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,coeff_covGrad,gradWeight]
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem pairNorm (u : X) : ‖gradientPair u u‖ ≤ ‖gradientPair‖*‖u‖^2 := by
  simpa only [sq,mul_assoc] using (((gradientPair u).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (gradientPair.le_opNorm u) (norm_nonneg _)))

private theorem squareGradientNorm {c : ℝ} (f : ℕ → X) (m q : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hf : ∀ i, ‖f i‖ ≤ c*q i) (hs : Summable fun i => m i*(q i)^2) :
    Summable (fun i => ‖m i • gradientPair (f i) (f i)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hs.mul_left (‖gradientPair‖*c^2))
  rw [norm_smul,Real.norm_of_nonneg (hm i)]
  have b := (pairNorm (f i)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2) (norm_nonneg gradientPair))
  exact (mul_le_mul_of_nonneg_left b (hm i)).trans_eq (by ring)

theorem fibreGradient_ae {L : Lattice} {v : V} {k : BZ} (E : Eigenbasis L v k.val) (i : ℕ) (a : Fin 3) :
    (fibreGradient E i a : Cell → ℂ) =ᵐ[μcell] (covGrad L k.val (E.eigen i).1.1 a : Cell → ℂ) :=
  quarticClass_ae (gradientH1 E i a)

/-- The series of squared gradients converges absolutely in `L²`. -/
theorem summable_gradient_norm {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : V} {k : BZ}
    (E : Eigenbasis L v k.val) (a : Fin 3) :
    Summable fun i => ‖fd β μ (E.ε i) • gradientPair (fibreGradient E i a) (fibreGradient E i a)‖ := by
  obtain ⟨D,hD,hG⟩ := Response.gradient_energy_ball L (norm_nonneg v)
  obtain ⟨C,hC,emb⟩ := fourier_h1_lpNorm_four
  let c := C*Real.sqrt D
  have bound i : ‖fibreGradient E i a‖ ≤ c*(1+|E.ε i|) := by
    rw [fibreGradient,quarticClass_norm]
    have h := (emb _ (gradientH1 E i a)).2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hG v le_rfl k E i a).2) hC.le)
    simpa [c,Real.sqrt_mul hD,Real.sqrt_sq (show 0 ≤ 1+|E.ε i| by positivity),mul_assoc] using h
  exact squareGradientNorm _ _ _ (fun i => (fd_pos β μ (E.ε i)).le) bound
    (fd_polynomial_moment hβ μ (Lp.memLp v) k.property E 2)

theorem gradientDiagonal_hasSum {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : V} {k : BZ}
    (E : Eigenbasis L v k.val) (a : Fin 3) :
    HasSum (fun i => fd β μ (E.ε i) • gradientPair (fibreGradient E i a) (fibreGradient E i a))
      (gradientDiagonal E β μ a) :=
  (summable_gradient_norm hβ E a).of_norm.hasSum

/-- Almost everywhere, the sum in `L²` is the pointwise sum of the squared gradients. -/
theorem gradientDiagonal_ae {L : Lattice} {β μ : ℝ} (hβ : 0 < β) {v : V} {k : BZ}
    (E : Eigenbasis L v k.val) (a : Fin 3) :
    (gradientDiagonal E β μ a : Cell → ℝ) =ᵐ[μcell] fun x =>
      ∑' i, fd β μ (E.ε i)*‖covGrad L k.val (E.eigen i).1.1 a x‖^2 := by
  have s := summable_gradient_norm (μ:=μ) hβ E a
  refine (Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr s)).trans ?_
  apply (ae_all_iff.mpr (fun i => (Lp.coeFn_smul (fd β μ (E.ε i)) (gradientPair (fibreGradient E i a) (fibreGradient E i a))).and
    ((gradientPair_square_ae (fibreGradient E i a)).and (quarticClass_ae (gradientH1 E i a))))).mono
  intro x hx
  apply tsum_congr
  intro i
  rcases hx i with ⟨hm,hs,hf⟩
  change fibreGradient E i a x = _ at hf
  rw [hm]
  change fd β μ (E.ε i)*(gradientPair (fibreGradient E i a) (fibreGradient E i a)) x = _
  rw [hs]
  exact congrArg (fun z : ℂ => fd β μ (E.ε i)*‖z‖^2) hf

/-- These sums are bounded in `L²`, uniformly for potentials in an `L²` ball and all quasimomenta.
-/
theorem gradientDiagonal_ball (L : Lattice) {β W : ℝ} (hβ : 0 < β) (μ : ℝ) (hW : 0 ≤ W) :
    ∃ K ≥ (0:ℝ), ∀ (v : V), ‖v‖ ≤ W → ∀ k : BZ, ∀ E : Eigenbasis L v k.val, ∀ a,
      ‖gradientDiagonal E β μ a‖ ≤ K := by
  obtain ⟨D,hD,hG⟩ := Response.gradient_energy_ball L hW
  obtain ⟨C,hC,emb⟩ := fourier_h1_lpNorm_four
  obtain ⟨M,hM⟩ := fd_polynomial_moment_ball L hβ μ hW 2
  let c := C*Real.sqrt D
  let t := ‖gradientPair‖*c^2
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨t*|M|,by positivity,?_⟩
  intro v hv k E a
  let q i := 1+|E.ε i|
  have hq i : 0 ≤ q i := by dsimp [q]; positivity
  have b i : ‖fibreGradient E i a‖ ≤ c*q i := by
    rw [fibreGradient,quarticClass_norm]
    have h := (emb _ (gradientH1 E i a)).2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hG v hv k E i a).2) hC.le)
    simpa [c,q,Real.sqrt_mul hD,Real.sqrt_sq (hq i),mul_assoc] using h
  have h i : ‖fd β μ (E.ε i) • gradientPair (fibreGradient E i a) (fibreGradient E i a)‖ ≤
      t*(fd β μ (E.ε i)*(q i)^2) := by
    rw [norm_smul,Real.norm_of_nonneg (fd_pos ..).le]
    have z := (pairNorm (fibreGradient E i a)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (b i) 2) (norm_nonneg gradientPair))
    exact (mul_le_mul_of_nonneg_left z (fd_pos ..).le).trans_eq (by dsimp only [t]; ring)
  have hm := (fd_polynomial_moment hβ μ (Lp.memLp v) k.property E 2).mul_left t
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hm
  exact (norm_tsum_le_tsum_norm hs).trans (((hs.tsum_le_tsum h hm).trans_eq (tsum_mul_left (a:=t))).trans
    (mul_le_mul_of_nonneg_left ((hM v (Lp.memLp v) hv k E).trans (le_abs_self _)) t0))

/-- One finite set of Fourier modes approximates all these sums to within `ε` in `L²`, uniformly
for potentials in an `L²` ball and all quasimomenta. -/
theorem gradient_approx_ball (L : Lattice) {β W : ℝ} (hβ : 0 < β) (μ : ℝ) (hW : 0 ≤ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Finset Mode, ∀ (v : V), ‖v‖ ≤ W → ∀ k : BZ, ∀ E : Eigenbasis L v k.val, ∀ a,
      ∀ s : Summable (fun i => fd β μ (E.ε i)),
      ‖gradientDiagonal E β μ a - ContinuousMap.toLp 2 μcell ℝ
        (compressedDiagonal Q (gradWeight L k a) (fdMatrix β μ E s).operator)‖ < ε := by
  obtain ⟨D,hD,hG⟩ := Response.gradient_energy_ball L hW
  obtain ⟨C,hC,emb⟩ := fourier_h1_lpNorm_four
  obtain ⟨M,hM⟩ := fd_polynomial_moment_ball L hβ μ hW 2
  let c := C*Real.sqrt D
  have hc : 0 ≤ c := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have ct : Continuous (fun t : ℝ => (‖gradientPair‖*t*(2*c+t))*M) := by fun_prop
  have small : Tendsto (fun t : ℝ => (‖gradientPair‖*t*(2*c+t))*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hsmall⟩ := (pos.and (small.eventually_lt_const hε)).exists
  change 0 < t at ht
  obtain ⟨Q,hQ⟩ := fourier_h1_scaled_quartic D ht
  refine ⟨Q,?_⟩
  intro v hv k E a s
  let q i := 1+|E.ε i|
  let m i := fd β μ (E.ε i)
  let g i := (covGrad L k.val (E.eigen i).1.1 a : Cell → ℂ)
  let u i := fibreGradient E i a
  let p i := quarticProjection Q (g i)
  let f (z : X) := gradientPair z z
  have hq i : 0 < q i := by dsimp [q]; positivity
  have hm i : 0 ≤ m i := (fd_pos ..).le
  have b i : ‖u i‖ ≤ c*q i := by
    change ‖quarticClass _‖ ≤ _
    rw [quarticClass_norm]
    have h := (emb _ (gradientH1 E i a)).2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hG v hv k E i a).2) hC.le)
    simpa [c,q,Real.sqrt_mul hD,Real.sqrt_sq (hq i).le,mul_assoc] using h
  have e i : ‖u i-p i‖ ≤ t*q i := by
    change ‖quarticClass _-quarticProjection Q _‖ ≤ _
    rw [quartic_projection_error]
    exact hQ _ (gradientH1 E i a) (hq i) (hG v hv k E i a).2
  have bp i : ‖p i‖ ≤ (c+t)*q i := by
    have h := norm_sub_norm_le (p i) (u i)
    rw [norm_sub_rev] at h
    linarith only [h,b i,e i]
  have moment := fd_polynomial_moment hβ μ (Lp.memLp v) k.property E 2
  have su := squareGradientNorm u m q hm b moment
  have sp := squareGradientNorm p m q hm bp moment
  let A := (fdMatrix β μ E s).operator
  let T := compressedDiagonal Q (gradWeight L k a) A
  have rep : (∑' i, m i • f (p i)) = ContinuousMap.toLp 2 μcell ℝ T := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr sp),
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μcell T,
      ae_all_iff.mpr (fun i => (Lp.coeFn_smul (m i) (f (p i))).and
        (gradientProjection_square_ae Q (g i)))] with x hx he hh
    rw [hx,he,←(compressed_fd_hasSum E Q (gradWeight L k a) β μ s x).tsum_eq]
    apply tsum_congr
    intro i
    rw [(hh i).1]
    change m i*(f (p i) x) = _
    rw [(hh i).2,gradProjection]
  let K := ‖gradientPair‖*t*(2*c+t)
  have K0 : 0 ≤ K := by dsimp [K]; positivity
  have dh i : ‖m i • f (u i) - m i • f (p i)‖ ≤ K*(m i*(q i)^2) := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (hm i)]
    have d := (gradientPair_difference (u i) (p i)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (e i) (norm_nonneg gradientPair))
      (show 2*‖u i‖+‖u i-p i‖ ≤ (2*c+t)*q i by linarith only [b i,e i])
      (by positivity) (by positivity))
    exact (mul_le_mul_of_nonneg_left d (hm i)).trans_eq (by dsimp only [K]; ring)
  change ‖(∑' i, m i • f (u i))-ContinuousMap.toLp 2 μcell ℝ T‖ < _
  rw [←rep,←su.of_norm.tsum_sub sp.of_norm]
  have sn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) dh (moment.mul_left K)
  apply (norm_tsum_le_tsum_norm sn).trans_lt
  have mm := (sn.tsum_le_tsum dh (moment.mul_left K)).trans_eq (tsum_mul_left (a:=K))
  exact (mm.trans (mul_le_mul_of_nonneg_left (hM v (Lp.memLp v) hv k E) K0)).trans_lt hsmall

end ThermalCrystals.PrescribedDensity
