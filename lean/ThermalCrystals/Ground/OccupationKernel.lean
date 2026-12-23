module

public import ThermalCrystals.Ground.BlochCoefficientsSummable
public import ThermalCrystals.Ground.GroundEnergy
public import ThermalCrystals.Uniqueness.SpectralEnergy
public import ThermalCrystals.MeasurableEigen

/-!
# The averaged kernel of a ground occupation

For an `L²` potential the occupied orbitals have absolutely summable Fourier coefficients, with
one bound over the zone. The kernel `γ(κ; x, y) = ∑ᵢ nᵢ φᵢ(x) conj φᵢ(y)` of almost every fibre
is therefore an absolutely convergent double Fourier series. It is jointly measurable, continuous
in `(x, y)` and bounded by a multiple of the trace. Its zone average is continuous, and on the
diagonal it is the density.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace ThermalCrystals.DensityMatrix

open Ground Uniqueness

local notation "Modes" => Fin 3 → ℤ

/-- One term of the double Fourier series of the kernel. -/
def kernelTerm (γ : DensityMatrix) (a : ℕ × Modes × Modes) (p : Cell × Cell) : ℂ :=
  (γ.n a.1 : ℂ) * (coeff (γ.φ a.1) a.2.1 * UnitAddTorus.mFourier a.2.1 p.1 *
    conj (coeff (γ.φ a.1) a.2.2 * UnitAddTorus.mFourier a.2.2 p.2))

/-- The kernel of a density matrix as a double Fourier series. -/
def kernel (γ : DensityMatrix) (p : Cell × Cell) : ℂ := ∑' a, γ.kernelTerm a p

/-- The occupied orbitals have absolutely summable Fourier coefficients, with sum at most `M`. -/
def FourierBounded (γ : DensityMatrix) (M : ℝ) : Prop :=
  ∀ i, γ.n i ≠ 0 → Summable (fun m => ‖coeff (γ.φ i) m‖) ∧ (∑' m, ‖coeff (γ.φ i) m‖) ≤ M

variable {γ : DensityMatrix} {M : ℝ}

theorem norm_kernelTerm (a : ℕ × Modes × Modes) (p : Cell × Cell) :
    ‖γ.kernelTerm a p‖ = γ.n a.1 * (‖coeff (γ.φ a.1) a.2.1‖ * ‖coeff (γ.φ a.1) a.2.2‖) := by
  simp only [kernelTerm, norm_mul, RCLike.norm_conj, norm_mFourier_apply, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (γ.occ_nonneg _)]

namespace FourierBounded

theorem hasSum_norm (h : γ.FourierBounded M) :
    Summable (fun a : ℕ × Modes × Modes =>
      γ.n a.1 * (‖coeff (γ.φ a.1) a.2.1‖ * ‖coeff (γ.φ a.1) a.2.2‖)) ∧
    (∑' a : ℕ × Modes × Modes,
      γ.n a.1 * (‖coeff (γ.φ a.1) a.2.1‖ * ‖coeff (γ.φ a.1) a.2.2‖)) ≤ M ^ 2 * γ.trace := by
  have hrow (i : ℕ) : HasSum (fun b : Modes × Modes =>
      γ.n i * (‖coeff (γ.φ i) b.1‖ * ‖coeff (γ.φ i) b.2‖))
      (γ.n i * (∑' m, ‖coeff (γ.φ i) m‖) ^ 2) := by
    by_cases hi : γ.n i = 0
    · simp [hi]
    · have hs := (h i hi).1
      have hp := hs.mul_of_nonneg hs (fun _ => norm_nonneg _) fun _ => norm_nonneg _
      rw [sq, hs.tsum_mul_tsum hs hp]
      exact hp.hasSum.mul_left _
  have hle (i : ℕ) : γ.n i * (∑' m, ‖coeff (γ.φ i) m‖) ^ 2 ≤ M ^ 2 * γ.n i := by
    by_cases hi : γ.n i = 0
    · simp [hi]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tsum_nonneg fun _ => norm_nonneg _)
        (h i hi).2 2) (γ.occ_nonneg i)
  have h0 (a : ℕ × Modes × Modes) :
      0 ≤ γ.n a.1 * (‖coeff (γ.φ a.1) a.2.1‖ * ‖coeff (γ.φ a.1) a.2.2‖) :=
    mul_nonneg (γ.occ_nonneg _) (by positivity)
  have hsum : Summable fun i => γ.n i * (∑' m, ‖coeff (γ.φ i) m‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) hle
      (γ.trace_summable.mul_left _)
  have hs := (summable_prod_of_nonneg h0).mpr ⟨fun i => (hrow i).summable,
    hsum.congr fun i => (hrow i).tsum_eq.symm⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' fun i => (hrow i).summable, trace, ← tsum_mul_left]
  refine (hsum.congr fun i => (hrow i).tsum_eq.symm).tsum_le_tsum (fun i => ?_)
    (γ.trace_summable.mul_left _)
  exact (hrow i).tsum_eq.trans_le (hle i)

theorem summable (h : γ.FourierBounded M) (p : Cell × Cell) :
    Summable fun a => γ.kernelTerm a p :=
  Summable.of_norm_bounded h.hasSum_norm.1 fun a => (norm_kernelTerm a p).le

theorem continuous (h : γ.FourierBounded M) : Continuous γ.kernel :=
  continuous_tsum (fun a => by unfold kernelTerm; fun_prop) h.hasSum_norm.1
    fun a p => (norm_kernelTerm a p).le

theorem norm_le (h : γ.FourierBounded M) (p : Cell × Cell) :
    ‖γ.kernel p‖ ≤ M ^ 2 * γ.trace :=
  (tsum_of_norm_bounded h.hasSum_norm.1.hasSum fun a => (norm_kernelTerm a p).le).trans
    h.hasSum_norm.2

theorem ae_eq_rep (h : γ.FourierBounded M) :
    ∀ᵐ x ∂μcell, ∀ i, γ.n i ≠ 0 → γ.φ i x = fourierRep (γ.φ i) x :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ae_eq_fourierRep (γ.memL2 i) (h i hi).1

/-- The kernel is the sum over the orbitals. -/
theorem kernel_hasSum (h : γ.FourierBounded M) {p : Cell × Cell}
    (h1 : ∀ i, γ.n i ≠ 0 → γ.φ i p.1 = fourierRep (γ.φ i) p.1)
    (h2 : ∀ i, γ.n i ≠ 0 → γ.φ i p.2 = fourierRep (γ.φ i) p.2) :
    HasSum (fun i => (γ.n i : ℂ) * (γ.φ i p.1 * conj (γ.φ i p.2))) (γ.kernel p) := by
  convert (h.summable p).hasSum.prod_fiberwise fun i =>
    ((h.summable p).prod_factor i).hasSum using 1
  · funext i
    by_cases hi : γ.n i = 0
    · simp [kernelTerm, hi]
    · have hs (x : Cell) : Summable fun m => ‖coeff (γ.φ i) m * UnitAddTorus.mFourier m x‖ :=
        (h i hi).1.congr fun m => by rw [norm_mul, norm_mFourier_apply, mul_one]
      simp only [kernelTerm]
      rw [tsum_mul_left, h1 i hi, h2 i hi, fourierRep, fourierRep, Complex.conj_tsum,
        tsum_mul_tsum_of_summable_norm (hs p.1) (by simpa only [RCLike.norm_conj] using hs p.2)]
  · rfl

/-- On the diagonal the kernel is the density. -/
theorem kernel_diagonal (h : γ.FourierBounded M) :
    ∀ᵐ x ∂μcell, γ.kernel (x, x) = γ.density x := by
  filter_upwards [h.ae_eq_rep] with x hx
  rw [← (h.kernel_hasSum (p := (x, x)) hx hx).tsum_eq, γ.density_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

end FourierBounded

end ThermalCrystals.DensityMatrix

namespace ThermalCrystals.Ground

open Uniqueness DensityMatrix

local notation "Modes" => Fin 3 → ℤ

/-- A property with a null-measurable set may be tested on either family of sections. -/
theorem ae_ae_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X × Y → ℂ} (hf : AEStronglyMeasurable f (μ.prod ν))
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = 0) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = 0 := by
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, hf.mk f (x, y) = 0 := by
    filter_upwards [h, Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x a b
    filter_upwards [a, b] with y c d using d ▸ c
  have h2 := (Measure.ae_ae_comm
    (hf.stronglyMeasurable_mk.measurableSet_eq_fun stronglyMeasurable_const)).mp h1
  have h3 : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, f (x, y) = hf.mk f (x, y) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf.ae_eq_mk)
  filter_upwards [h2, h3] with y a b
  filter_upwards [a, b] with x c d using d.trans c

namespace GroundOccupation

variable {L : Lattice} {v : Cell → ℝ} {μ q : ℝ} (G : GroundOccupation L v μ q)

/-- The occupied orbitals of an `L²` potential have absolutely summable Fourier coefficients,
with one bound over the zone. -/
theorem fourierBounded (hv : MemLp v 2 μcell) :
    ∃ M, ∀ᵐ κ ∂zoneMeasure, (G.matrix κ).FourierBounded M := by
  obtain ⟨M, hM⟩ := eigen_coeff_uniform L hv μ
  refine ⟨M, ?_⟩
  filter_upwards [zone_ae_mem_BZ, G.spectral] with κ hκ ⟨E, hE, rule⟩ i hi
  rw [hE]
  refine hM κ hκ _ (E.ε i) (E.eigen i) ?_ (le_of_not_gt fun h => hi ((rule i).2 h))
  rw [← hE]
  exact (G.matrix κ).orbital_integral_norm_sq i

theorem measurable_coeff (i : ℕ) (m : Modes) :
    AEStronglyMeasurable (fun κ => coeff ((G.matrix κ).φ i) m) zoneMeasure := by
  have he : MemLp (fun x => UnitAddTorus.mFourier m x) 2 μcell :=
    MemLp.of_bound (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (norm_mFourier_apply m x).le)
  refine (aestronglyMeasurable_const (b := he.toLp _)).inner (G.measurable_vector i) |>.congr
    (Eventually.of_forall fun κ => (MeasurableEigen.inner_toLp_eq_inner2 he ((G.matrix κ).memL2 i)).trans ?_)
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [UnitAddTorus.mFourier_neg])

/-- The kernel is measurable jointly in the quasi-momentum and the two points. -/
theorem measurable_kernel {M : ℝ} (hM : ∀ᵐ κ ∂zoneMeasure, (G.matrix κ).FourierBounded M)
    {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {k : Ω → Fin 3 → ℝ}
    (hk : QuasiMeasurePreserving k m zoneMeasure) {g : Ω → Cell × Cell}
    (hg : Measurable g) :
    AEStronglyMeasurable (fun ω => (G.matrix (k ω)).kernel (g ω)) m := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (ℕ × Modes × Modes)))
    (f := fun s ω => ∑ a ∈ s, (G.matrix (k ω)).kernelTerm a (g ω))
    (fun s => Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_)
    ((hk.ae hM).mono fun ω h => (h.summable (g ω)).hasSum)
  have hc (n : Modes) := (G.measurable_coeff a.1 n).comp_quasiMeasurePreserving hk
  have he (n : Modes) : Measurable fun x : Cell => UnitAddTorus.mFourier n x :=
    (UnitAddTorus.mFourier n).continuous.measurable
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
    ((G.measurable_occupation a.1).comp_quasiMeasurePreserving hk)).mul
    (((hc _).mul ((he _).comp (measurable_fst.comp hg)).aestronglyMeasurable).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((hc _).mul ((he _).comp (measurable_snd.comp hg)).aestronglyMeasurable)))

/-- The zone average of the kernels of the fibres. -/
def averagedKernel (p : Cell × Cell) : ℂ :=
  (L.vol : ℂ)⁻¹ * ∫ κ, (G.matrix κ).kernel p ∂zoneMeasure

theorem averagedKernel_continuous (hv : MemLp v 2 μcell) : Continuous G.averagedKernel := by
  obtain ⟨M, hM⟩ := G.fourierBounded hv
  refine continuous_const.mul (continuous_of_dominated (bound := fun κ => M ^ 2 *
    (G.matrix κ).trace) (fun p => ?_) (fun p => hM.mono fun κ h => h.norm_le p)
    (G.integrable_trace.const_mul _) (hM.mono fun κ h => h.continuous))
  exact G.measurable_kernel hM (QuasiMeasurePreserving.id _) (measurable_const (a := p))

/-- On the diagonal the averaged kernel is the density. -/
theorem averagedKernel_diagonal (hv : MemLp v 2 μcell) :
    ∀ᵐ x ∂μcell, G.averagedKernel (x, x) = G.density x := by
  obtain ⟨M, hM⟩ := G.fourierBounded hv
  have h := ae_ae_swap (μ := zoneMeasure) (ν := μcell)
    (f := fun p => (G.matrix p.1).kernel (p.2, p.2) - ((G.matrix p.1).density p.2 : ℂ))
    ((G.measurable_kernel hM Measure.quasiMeasurePreserving_fst (by fun_prop)).sub
      (Complex.continuous_ofReal.comp_aestronglyMeasurable G.measurable_diagonal))
    (hM.mono fun κ h => h.kernel_diagonal.mono fun x hx => sub_eq_zero.mpr hx)
  filter_upwards [h] with x hx
  rw [averagedKernel, density, integral_congr_ae (hx.mono fun κ h => sub_eq_zero.mp h),
    integral_complex_ofReal]
  push_cast
  rfl

/-- A potential difference that commutes with almost every fibre kernel commutes with the
averaged kernel. -/
theorem averagedKernel_commute (hv : MemLp v 2 μcell) {f : Cell → ℝ}
    (hf : AEStronglyMeasurable f μcell)
    (h : ∀ᵐ κ ∂zoneMeasure, ∀ᵐ p ∂(μcell.prod μcell),
      ((f p.1 : ℂ) - f p.2) * (G.matrix κ).kernel p = 0) :
    ∀ᵐ p ∂(μcell.prod μcell), ((f p.1 : ℂ) - f p.2) * G.averagedKernel p = 0 := by
  obtain ⟨M, hM⟩ := G.fourierBounded hv
  have hF := Complex.continuous_ofReal.comp_aestronglyMeasurable hf
  have hs := ae_ae_swap (μ := zoneMeasure) (ν := μcell.prod μcell)
    (f := fun z => ((f z.2.1 : ℂ) - f z.2.2) * (G.matrix z.1).kernel z.2)
    ((((hF.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hF.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
      (G.measurable_kernel hM Measure.quasiMeasurePreserving_fst measurable_snd)) h
  filter_upwards [hs] with p hp
  rw [averagedKernel, mul_left_comm, ← integral_const_mul, integral_congr_ae hp]
  simp

end GroundOccupation

end ThermalCrystals.Ground
