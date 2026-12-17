import ThermalCrystals.Ground.TwoHoleTailYShiftRow
import ThermalCrystals.Ground.PhysicalSecondTagChart

/-!
# The spectator form under the cut-off y-shift

The physical chart form pairs two transverse columns by the pointwise reference pair
`p_x(y) = referenceChartPair Q · · (x,y)`. Moving the cut-off y-shift `τ̃_h = M_η ∘ τ_h` from the
second argument to the first changes the kernel from `p_x(y)` to `p_x(y+h)`:

`∫ p_x(y)(a y, τ̃_h b y) = ∫ p_x(y)(τ̃_{-h} a y, b y) + ∫ (p_x(y) - p_x(y+h))(a y, τ̃_h b y)`,

and the kernel difference is at most `K₁ |h| Cη ‖a‖ ‖b‖`, where `K₁` bounds the first jet of the
reference pair and `Cη` bounds the cutoff.

* `scalarKernel_cutShift`: the identity and the bound for a scalar kernel that is real-homogeneous
  in each argument, bounded and Lipschitz in `y` on a set `Y₀` that carries both vectors. Only the
  real homogeneity is used, so no sesquilinear packaging is needed.
* `GroundCell.referenceChartPair_cutShift`: the physical instance, with the bounds from
  `PhysicalSecondTagChart.jets` at orders 0 and 1 (mean value inequality on the closed ball).
* `integral_norm_mul_le`, `norm_cutShift_le`: Cauchy–Schwarz on `L²` and the norm of a cut-off shift.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

section generic
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- Cauchy–Schwarz for the pointwise norms of two `L²` vectors. -/
theorem integral_norm_mul_le (a c : Lp B 2 volY) : ∫ y, ‖a y‖ * ‖c y‖ ≤ ‖a‖ * ‖c‖ := by
  have ma : MemLp (fun y => a y) (ENNReal.ofReal 2) volY := by simpa using Lp.memLp a
  have mc : MemLp (fun y => c y) (ENNReal.ofReal 2) volY := by simpa using Lp.memLp c
  have hs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ma mc
  have e (u : Lp B 2 volY) : (∫ y, ‖u y‖ ^ (2:ℝ)) ^ (1/(2:ℝ)) = ‖u‖ := by
    have i : ∫ y, ‖u y‖ ^ (2:ℝ) = ‖u‖^2 := by
      rw [norm_sq_eq_integral]
      exact integral_congr_ae (.of_forall fun y => Real.rpow_two _)
    rw [i, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rwa [e a, e c] at hs

/-- A cut-off shift with a cutoff bounded by `Cη` has norm at most `Cη`. -/
theorem norm_cutShift_le (η : Phys → ℝ) {Cη : ℝ} (hη : ∀ y, |η y| ≤ Cη) (h : Phys)
    (mη : MemLp (fun y => (η y : ℂ)) ∞ volY) (b : Lp B 2 volY) :
    ‖cutShift _ mη h b‖ ≤ Cη * ‖b‖ := by
  have c0 : 0 ≤ Cη := (abs_nonneg _).trans (hη 0)
  have sqI : Integrable (fun y => ‖cutShift _ mη h b y‖^2) volY :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have bI : Integrable (fun y => ‖b y‖^2) volY :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have pt : ∀ᵐ y ∂volY, ‖cutShift _ mη h b y‖^2 ≤ Cη^2 * ‖b (y+h)‖^2 := by
    filter_upwards [cutShift_ae _ mη h b] with y hy
    rw [hy, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [neg_abs_le (η y), hη y])
      (le_of_abs_le (hη y))) (sq_nonneg _)
  have sq : ‖cutShift _ mη h b‖^2 ≤ (Cη * ‖b‖)^2 := by
    rw [norm_sq_eq_integral, mul_pow, norm_sq_eq_integral, ← integral_const_mul]
    refine (integral_mono_ae sqI ((bI.comp_add_right h).const_mul _) pt).trans_eq ?_
    rw [integral_const_mul, integral_const_mul, integral_add_right_eq_self (fun z => ‖b z‖^2) h]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg c0 (norm_nonneg _)) two_ne_zero).mp sq

/-- **A scalar kernel under the cut-off shift.** For a kernel that is real-homogeneous in each
argument, bounded on `Y₀` and Lipschitz in `y` on `Y₀` (with constant `L |h|`), and for two `L²`
vectors that vanish off `Y₀`, moving the cut-off shift from the second argument to the first changes
the kernel at `y` to the kernel at `y+h`, and the difference is at most `L |h| Cη ‖a‖ ‖b‖`. -/
theorem scalarKernel_cutShift (p : Phys → B → B → ℂ) (Y₀ : Set Phys) {C L Cη : ℝ} (hL : 0 ≤ L)
    (smulL : ∀ z (s : ℝ) u v, p z ((s:ℂ) • u) v = s * p z u v)
    (smulR : ∀ z (s : ℝ) u v, p z u ((s:ℂ) • v) = s * p z u v)
    (bd : ∀ z ∈ Y₀, ∀ u v, ‖p z u v‖ ≤ C * (‖u‖ * ‖v‖))
    (h : Phys) (lip : ∀ z ∈ Y₀, z + h ∈ Y₀ → ∀ u v, ‖p z u v - p (z+h) u v‖ ≤ L * ‖h‖ * (‖u‖ * ‖v‖))
    (η : Phys → ℝ) (hη : ∀ y, |η y| ≤ Cη) (mη : MemLp (fun y => (η y : ℂ)) ∞ volY)
    (mη' : MemLp (fun y => (η (y-h) : ℂ)) ∞ volY) (a b : Lp B 2 volY)
    (ha : ∀ᵐ y ∂volY, y ∉ Y₀ → a y = 0) (hb : ∀ᵐ y ∂volY, y ∉ Y₀ → b y = 0)
    (m1 : AEStronglyMeasurable (fun y => p y (a y) (cutShift _ mη h b y)) volY)
    (m2 : AEStronglyMeasurable (fun y => p (y+h) (a y) (cutShift _ mη h b y)) volY) :
    (∫ y, p y (a y) (cutShift _ mη h b y)) =
        (∫ y, p y (cutShift _ mη' (-h) a y) (b y)) +
          ∫ y, (p y (a y) (cutShift _ mη h b y) - p (y+h) (a y) (cutShift _ mη h b y)) ∧
      ‖∫ y, (p y (a y) (cutShift _ mη h b y) - p (y+h) (a y) (cutShift _ mη h b y))‖ ≤
        L * ‖h‖ * Cη * (‖a‖ * ‖b‖) := by
  set c := cutShift _ mη h b with hc
  have tr := measurePreserving_add_right volY h
  have hb' : ∀ᵐ y ∂volY, y + h ∉ Y₀ → b (y+h) = 0 := tr.quasiMeasurePreserving.tendsto_ae.eventually hb
  have zeroL (z : Phys) (v : B) : p z 0 v = 0 := by simpa using smulL z 0 0 v
  have zeroR (z : Phys) (u : B) : p z u 0 = 0 := by simpa using smulR z 0 u 0
  have prod : Integrable (fun y => ‖a y‖ * ‖c y‖) volY :=
    (Lp.memLp a).norm.integrable_mul (Lp.memLp c).norm
  -- off `Y₀ ∩ (Y₀ - h)` one of the two vectors vanishes at `y`
  have split : ∀ᵐ y ∂volY, (y ∈ Y₀ ∧ y + h ∈ Y₀) ∨ (a y = 0 ∨ c y = 0) := by
    filter_upwards [ha, hb', cutShift_ae _ mη h b] with y h1 h2 h3
    by_cases y1 : y ∈ Y₀
    · by_cases y2 : y + h ∈ Y₀
      · exact Or.inl ⟨y1, y2⟩
      · exact Or.inr (Or.inr (by rw [h3, h2 y2, smul_zero]))
    · exact Or.inr (Or.inl (h1 y1))
  have I1 : Integrable (fun y => p y (a y) (c y)) volY := by
    refine (prod.const_mul C).mono' m1 ?_
    filter_upwards [split] with y s
    rcases s with ⟨y1, _⟩ | z | z
    · exact (bd y y1 _ _).trans_eq rfl
    · simp [z, zeroL]
    · simp [z, zeroR]
  have I2 : Integrable (fun y => p (y+h) (a y) (c y)) volY := by
    refine (prod.const_mul C).mono' m2 ?_
    filter_upwards [split] with y s
    rcases s with ⟨_, y2⟩ | z | z
    · exact (bd _ y2 _ _).trans_eq rfl
    · simp [z, zeroL]
    · simp [z, zeroR]
  have first : (∫ y, p y (cutShift _ mη' (-h) a y) (b y)) = ∫ y, p (y+h) (a y) (c y) := by
    have e1 : (fun z => p z (cutShift _ mη' (-h) a z) (b z)) =ᵐ[volY]
        fun z => p z (((η (z-h) : ℝ) : ℂ) • a (z-h)) (b z) := by
      filter_upwards [cutShift_ae _ mη' (-h) a] with z hz
      rw [hz, sub_eq_add_neg]
    rw [integral_congr_ae e1, ← integral_add_right_eq_self (fun z => p z (((η (z-h) : ℝ) : ℂ) • a (z-h)) (b z)) h]
    apply integral_congr_ae
    filter_upwards [cutShift_ae _ mη h b] with y hy
    simp only [add_sub_cancel_right]
    rw [hy, smulL, smulR]
  have diff : (∫ y, (p y (a y) (c y) - p (y+h) (a y) (c y))) =
      (∫ y, p y (a y) (c y)) - ∫ y, p (y+h) (a y) (c y) := integral_sub I1 I2
  refine ⟨by rw [diff, first]; ring, ?_⟩
  have pt : ∀ᵐ y ∂volY, ‖p y (a y) (c y) - p (y+h) (a y) (c y)‖ ≤ L * ‖h‖ * (‖a y‖ * ‖c y‖) := by
    filter_upwards [split] with y s
    rcases s with ⟨y1, y2⟩ | z | z
    · exact lip y y1 y2 _ _
    · simp [z, zeroL]
    · simp [z, zeroR]
  refine (norm_integral_le_of_norm_le (prod.const_mul _) pt).trans ?_
  rw [integral_const_mul]
  have nh : 0 ≤ L * ‖h‖ := mul_nonneg hL (norm_nonneg _)
  calc L * ‖h‖ * ∫ y, ‖a y‖ * ‖c y‖ ≤ L * ‖h‖ * (‖a‖ * ‖c‖) := by
        gcongr; exact integral_norm_mul_le a c
    _ ≤ L * ‖h‖ * (‖a‖ * (Cη * ‖b‖)) := by
        gcongr; exact norm_cutShift_le η hη h mη b
    _ = _ := by ring

end generic

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine.TransverseDomain

local notation "volY" => (volume : Measure Phys)

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ}

/-- The reference pair is real-homogeneous in each argument. -/
theorem referenceChartPair_smul_real (Q : Γ.NormingExteriorForm hN gr X Y δ C) (z : Phys × Phys)
    (s t : ℝ) (u v : Q.Carrier) :
    referenceChartPair Q ((s:ℂ) • u) ((t:ℂ) • v) z = s * t * referenceChartPair Q u v z := by
  unfold referenceChartPair
  simp only [map_smul]
  rw [Γ.twoHoleShiftedFormPair_smul, Complex.conj_ofReal]

/-- **The reference pair is Lipschitz in the transverse variable** on the closed ball where its
first jet is bounded: `|p(x,y) − p(x,y+h)| ≤ K₁ |h| ‖u‖ ‖v‖`. -/
theorem referenceChartPair_lipschitz {Q : Γ.NormingExteriorForm hN gr X Y δ C} {a D : ℝ}
    {K : ℕ → ℝ} (chart : PhysicalSecondTagChart Q a D K) {x y h : Phys} (hx : ‖x‖ ≤ a)
    (hy : ‖y‖ ≤ a) (hyh : ‖y+h‖ ≤ a) (u v : Q.Carrier) :
    ‖referenceChartPair Q u v (x,y) - referenceChartPair Q u v (x,y+h)‖ ≤ K 1 * ‖h‖ * (‖u‖ * ‖v‖) := by
  have mem (w : Phys × Phys) (hw : ‖w‖ ≤ a) : w ∈ closedBall (0 : Phys × Phys) a := mem_closedBall_zero_iff.mpr hw
  have n1 : ‖((x,y) : Phys × Phys)‖ ≤ a := by simp [Prod.norm_def, hx, hy]
  have n2 : ‖((x,y+h) : Phys × Phys)‖ ≤ a := by simp [Prod.norm_def, hx, hyh]
  have mv := (convex_closedBall (0 : Phys × Phys) a).norm_image_sub_le_of_norm_fderiv_le
    (f := referenceChartPair Q u v) (C := K 1 * (‖u‖ * ‖v‖))
    (fun w hw => ((chart.regular u v w (mem_closedBall_zero_iff.mp hw)).differentiableAt (by simp)))
    (fun w hw => by
      rw [← norm_iteratedFDeriv_one]
      exact chart.jets 1 u v w (mem_closedBall_zero_iff.mp hw))
    (mem _ n2) (mem _ n1)
  have d : ‖((x,y) : Phys × Phys) - (x,y+h)‖ = ‖h‖ := by
    simp [Prod.norm_def]
  rw [d] at mv
  linarith [mv]

/-- **The physical spectator form under the cut-off y-shift.** For two transverse
columns vanishing off `Y₀ ⊆ closedBall 0 a`, at `‖x‖ ≤ a`, moving the cut-off shift from the second
argument of the reference pair to the first changes the kernel from `(x,y)` to `(x,y+h)`, and the
kernel difference is at most `K₁ |h| Cη ‖u‖ ‖v‖`. The measurability of the two integrands is taken
as a hypothesis (`PhysicalSecondTagFields.jointJets_measurable` supplies it on the physical chart). -/
theorem referenceChartPair_cutShift {Q : Γ.NormingExteriorForm hN gr X Y δ C} {a D : ℝ}
    {K : ℕ → ℝ} (chart : PhysicalSecondTagChart Q a D K) (hK : 0 ≤ K 1) {Y₀ : Set Phys}
    (cap : ∀ y ∈ Y₀, ‖y‖ ≤ a) {x : Phys} (hx : ‖x‖ ≤ a) (h : Phys)
    (η : Phys → ℝ) {Cη : ℝ} (hη : ∀ y, |η y| ≤ Cη) (mη : MemLp (fun y => (η y : ℂ)) ∞ volY)
    (mη' : MemLp (fun y => (η (y-h) : ℂ)) ∞ volY) (u v : Lp Q.Carrier 2 volY)
    (hu : ∀ᵐ y ∂volY, y ∉ Y₀ → u y = 0) (hv : ∀ᵐ y ∂volY, y ∉ Y₀ → v y = 0)
    (m1 : AEStronglyMeasurable (fun y => referenceChartPair Q (u y) (cutShift _ mη h v y) (x,y)) volY)
    (m2 : AEStronglyMeasurable (fun y => referenceChartPair Q (u y) (cutShift _ mη h v y) (x,y+h)) volY) :
    (∫ y, referenceChartPair Q (u y) (cutShift _ mη h v y) (x,y)) =
        (∫ y, referenceChartPair Q (cutShift _ mη' (-h) u y) (v y) (x,y)) +
          ∫ y, (referenceChartPair Q (u y) (cutShift _ mη h v y) (x,y) -
            referenceChartPair Q (u y) (cutShift _ mη h v y) (x,y+h)) ∧
      ‖∫ y, (referenceChartPair Q (u y) (cutShift _ mη h v y) (x,y) -
            referenceChartPair Q (u y) (cutShift _ mη h v y) (x,y+h))‖ ≤
        K 1 * ‖h‖ * Cη * (‖u‖ * ‖v‖) := by
  have bd0 (z : Phys) (hz : z ∈ Y₀) (s t : Q.Carrier) :
      ‖referenceChartPair Q s t (x,z)‖ ≤ K 0 * (‖s‖ * ‖t‖) := by
    have j := chart.jets 0 s t (x,z) (by simp [Prod.norm_def, hx, cap z hz])
    rwa [norm_iteratedFDeriv_zero] at j
  exact scalarKernel_cutShift (fun z s t => referenceChartPair Q s t (x,z)) Y₀ hK
    (fun z s u v => by simpa using referenceChartPair_smul_real Q (x,z) s 1 u v)
    (fun z s u v => by simpa using referenceChartPair_smul_real Q (x,z) 1 s u v)
    bd0 h (fun z hz hzh s t => referenceChartPair_lipschitz chart hx (cap z hz) (cap _ hzh) s t)
    η hη mη mη' u v hu hv m1 m2

end ThermalCrystals.Ground.GroundCell
