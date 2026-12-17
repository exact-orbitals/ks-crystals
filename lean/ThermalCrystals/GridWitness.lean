import ThermalCrystals.OperatorLayerDefs
import ThermalCrystals.H1Basics

/-!
# Fourier projection and heat weights for the feasibility witness

The finite projection
is mixed with a normalized, strictly positive Fourier heat multiplier. The definitions
here describe the actual generating functions and their quadratic form; conversion to
the operator-layer spectral representation is a separate step.
-/

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace

noncomputable section

namespace ThermalCrystals.GridMinimizer

/-- Normalized nonnegative Fourier multiplier weights. -/
structure FourierWeights where
  w : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  hasSum_one : HasSum w 1

namespace FourierWeights

theorem le_one (p : FourierWeights) (i : ℕ) : p.w i ≤ 1 := by
  rw [← p.hasSum_one.tsum_eq]
  exact p.hasSum_one.summable.le_tsum i (fun j _ => p.nonneg j)

/-- Uniform weights on the first N Fourier modes, giving the projection part. -/
def uniform (N : ℕ) (hN : 0 < N) : FourierWeights where
  w i := if i < N then (N : ℝ)⁻¹ else 0
  nonneg i := by split_ifs <;> positivity
  hasSum_one := by
    have hs : HasSum (fun i : ℕ => if i < N then (N : ℝ)⁻¹ else 0)
        (∑ i ∈ Finset.range N, if i < N then (N : ℝ)⁻¹ else 0) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by
        have hni : ¬i < N := by simpa only [Finset.mem_range] using hi
        simp [hni])
    have he : (∑ i ∈ Finset.range N, if i < N then (N : ℝ)⁻¹ else 0) = 1 := by
      calc
        _ = ∑ _i ∈ Finset.range N, (N : ℝ)⁻¹ :=
          Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
        _ = 1 := by simp [Nat.cast_ne_zero.mpr hN.ne']
    simpa only [he] using hs

/-- Convex mixing of two normalized Fourier multipliers. -/
def mix (p q : FourierWeights) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : FourierWeights where
  w i := (1 - t) * p.w i + t * q.w i
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (p.nonneg i))
    (mul_nonneg ht0 (q.nonneg i))
  hasSum_one := by simpa using (p.hasSum_one.mul_left (1 - t)).add (q.hasSum_one.mul_left t)

theorem mix_pos {p q : FourierWeights} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hq : ∀ i, 0 < q.w i) (i : ℕ) : 0 < (mix p q t ht0.le ht1).w i := by
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) (p.nonneg i))
    (mul_pos ht0 (hq i))

theorem uniform_le {N : ℕ} (hN : 0 < N) (i : ℕ) : (uniform N hN).w i ≤ (N : ℝ)⁻¹ := by
  dsimp [uniform]
  split_ifs
  · exact le_rfl
  · positivity

/-- A small heat admixture preserves a strict cap after choosing enough modes. -/
theorem mix_uniform_le {N : ℕ} (hN : 0 < N) (q : FourierWeights) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ℕ) :
    (mix (uniform N hN) q t ht0 ht1).w i ≤ (N : ℝ)⁻¹ + t := by
  have h1 := uniform_le hN i
  have h2 := q.le_one i
  have h3 := (uniform N hN).nonneg i
  dsimp [mix]
  nlinarith

end FourierWeights

/-- A strictly positive Fourier heat sequence in reduced coordinates. -/
def heatSeed (i : ℕ) : ℝ := ∏ a : Fin 3, Real.exp (-((freeEnum i a : ℝ) ^ 2))

theorem heatSeed_pos (i : ℕ) : 0 < heatSeed i :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem heatSeed_summable : Summable heatSeed := by
  have hs : Summable (fun n : Fin 3 → ℤ => ∏ a : Fin 3, Real.exp (-((n a : ℝ) ^ 2))) := by
    simpa only [one_mul] using summable_prod_exp_neg_mul_sq (a := 1) one_pos
  exact freeEnum.summable_iff.mpr hs

/-- The positive finite heat trace normalizes the diagonal. Summability is proved above. -/
def heatZ : ℝ := ∑' i, heatSeed i

theorem heatZ_pos : 0 < heatZ := heatSeed_summable.tsum_pos
  (fun i => (heatSeed_pos i).le) 0 (heatSeed_pos 0)

/-- Normalized faithful heat weights. -/
def heatWeights : FourierWeights where
  w i := heatSeed i / heatZ
  nonneg i := div_nonneg (heatSeed_pos i).le heatZ_pos.le
  hasSum_one := by
    have hs := heatSeed_summable.hasSum.div_const heatZ
    change HasSum (fun i => heatSeed i / heatZ) (heatZ / heatZ) at hs
    rwa [div_self heatZ_pos.ne'] at hs

theorem heatWeights_pos (i : ℕ) : 0 < heatWeights.w i := div_pos (heatSeed_pos i) heatZ_pos

/-- Fourier generating functions of the multiplication sandwich by √σ. -/
def densityFeature (σ : Cell → ℝ) (i : ℕ) (θ : Cell) : ℂ :=
  (Real.sqrt (σ θ) : ℂ) * UnitAddTorus.mFourier (freeEnum i) θ

theorem densityFeature_norm_sq {σ : Cell → ℝ} (hσ : ∀ θ, 0 ≤ σ θ) (i : ℕ) (θ : Cell) :
    ‖densityFeature σ i θ‖ ^ 2 = σ θ := by
  simp only [densityFeature, norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hσ θ)]

/-- Weighted Fourier coefficients are absolutely summable: every weight is at most one,
and Parseval supplies the unweighted square sum. -/
theorem witnessQuadratic_summable (p : FourierWeights) {σ : Cell → ℝ} {f : Cell → ℂ}
    (hf : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) 2 μcell) :
    Summable (fun i => p.w i * ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) (freeEnum i)‖ ^ 2) := by
  have hp := freeEnum.summable_iff.mpr (parseval hf).summable
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (p.nonneg i) (sq_nonneg _))
    (fun i => ?_) hp
  exact mul_le_of_le_one_left (sq_nonneg _) (p.le_one i)

/-- Quadratic form of the actual Fourier multiplication sandwich. The `L²` premise makes
all Fourier coefficient integrals meaningful, and the preceding lemma gives the series. -/
def witnessQuadratic (p : FourierWeights) (σ : Cell → ℝ) (f : Cell → ℂ)
    (_hf : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) 2 μcell) : ℝ :=
  ∑' i, p.w i * ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) (freeEnum i)‖ ^ 2

/-- Fourier completeness proves faithfulness of the sandwich when the multiplier and
all heat-mixed weights are strictly positive. -/
theorem witnessQuadratic_eq_zero_iff (p : FourierWeights) (hp : ∀ i, 0 < p.w i)
    {σ : Cell → ℝ} (hσ : ∀ θ, 0 < σ θ) {f : Cell → ℂ}
    (hf : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) 2 μcell) :
    witnessQuadratic p σ f hf = 0 ↔ f =ᵐ[μcell] 0 := by
  constructor
  · intro hz
    have hterms : ∀ i, p.w i * ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) (freeEnum i)‖ ^ 2 = 0 :=
      fun i => by
        have h := (witnessQuadratic_summable p hf).le_tsum i
          (fun j _ => mul_nonneg (p.nonneg j) (sq_nonneg _))
        change _ ≤ witnessQuadratic p σ f hf at h
        rw [hz] at h
        exact le_antisymm h (mul_nonneg (p.nonneg i) (sq_nonneg _))
    have hcoeff (n : Fin 3 → ℤ) : coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) n = 0 := by
      have h := hterms (freeEnum.symm n)
      rw [freeEnum.apply_symm_apply] at h
      have hs : ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) n‖ ^ 2 = 0 :=
        (mul_eq_zero.mp h).resolve_left (hp _).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have hroot : (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) =ᵐ[μcell] 0 := by
      apply (freeEigenbasis (Lattice.mk 1 (by simp)) 0).complete _ hf
      intro i
      rw [show (freeEigenbasis (Lattice.mk 1 (by simp)) 0).φ i =
        UnitAddTorus.mFourier (freeEnum i) from rfl, inner2_eq_coeff, hcoeff]
    filter_upwards [hroot] with θ hθ
    exact (mul_eq_zero.mp hθ).resolve_left (by exact_mod_cast (Real.sqrt_pos.mpr (hσ θ)).ne')
  · intro hz
    unfold witnessQuadratic
    calc
      _ = ∑' _i : ℕ, (0 : ℝ) := by
        apply tsum_congr
        intro i
        have he : (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) =ᵐ[μcell] 0 := by
          filter_upwards [hz] with θ hθ
          simp [hθ]
        rw [coeff_congr_ae he]
        simp [coeff]
      _ = 0 := tsum_zero


/-- The Pauli-cap estimate is the Bessel/Parseval bound for the multiplied Fourier modes.
The L² and nonnegative-density premises make the integral comparison meaningful. -/
theorem witnessQuadratic_le (p : FourierWeights) {a M : ℝ} (ha : 0 ≤ a)
    (hcap : ∀ i, p.w i ≤ a) {σ : Cell → ℝ} (hσ : ∀ θ, 0 ≤ σ θ)
    (hM : ∀ θ, σ θ ≤ M) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (hroot : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) 2 μcell) :
    witnessQuadratic p σ f hroot ≤ a * M * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
  have hparse : HasSum (fun i => ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ)
      (freeEnum i)‖ ^ 2) (∫ θ, ‖(Real.sqrt (σ θ) : ℂ) * f θ‖ ^ 2 ∂μcell) :=
    freeEnum.hasSum_iff.mpr (parseval hroot)
  have hq : witnessQuadratic p σ f hroot ≤
      a * (∫ θ, ‖(Real.sqrt (σ θ) : ℂ) * f θ‖ ^ 2 ∂μcell) := by
    calc
      _ ≤ ∑' i, a * ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ) (freeEnum i)‖ ^ 2 := by
        exact (witnessQuadratic_summable p hroot).tsum_le_tsum
          (fun i => mul_le_mul_of_nonneg_right (hcap i) (sq_nonneg _))
          (hparse.summable.mul_left a)
      _ = _ := by rw [tsum_mul_left, hparse.tsum_eq]
  have hI : (∫ θ, ‖(Real.sqrt (σ θ) : ℂ) * f θ‖ ^ 2 ∂μcell) ≤
      M * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
    rw [← integral_const_mul]
    apply integral_mono hroot.norm.integrable_sq (hf.norm.integrable_sq.const_mul M)
    intro θ
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hσ θ)]
    exact mul_le_mul_of_nonneg_right (hM θ) (sq_nonneg _)
  exact hq.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hI ha)

end ThermalCrystals.GridMinimizer
