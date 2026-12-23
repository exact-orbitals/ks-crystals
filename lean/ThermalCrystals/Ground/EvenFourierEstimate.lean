module

public import ThermalCrystals.Ground.CriticalFourierWeight

/-!
# An even function near the origin, from its weighted Fourier transform

For `g ∈ L²(ℝ^(n+1); H)` the integral `∫ (cos(2π ξ·X) - 1) weight(ξ) g(ξ) dξ` has norm at most a
constant times `‖g‖₂ ‖X‖^(3/2)`. It is the difference of the values at `X` and at the origin of an
even function with weighted Fourier transform `g`.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.EvenFourier

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The norm of `g` in `L²`. -/
def l2Size (g : Space n → H) : ℝ := Real.sqrt (∫ ξ, ‖g ξ‖^2)

/-- The integral `∫ (cos(2π ξ·X) - 1) weight(ξ) g(ξ) dξ`. -/
def remainder (g : Space n → H) (X : Space n) : H :=
  ∫ ξ, (phase X ξ*weight n ξ) • g ξ

/-- The constant of the estimate in dimension `n + 1`. -/
def constant (n : ℕ) : ℝ := phaseConstant*Real.sqrt (∫ ξ : Space n, kernelSq n 1 ξ)

private theorem phaseWeight_measurable (X : Space n) : Measurable (fun ξ => phase X ξ*weight n ξ) := by
  have hp : Measurable (phase X) := by unfold phase;fun_prop
  have hw : Measurable (weight n) := (measurable_const.add (measurable_norm.pow_const (2:ℕ))).pow_const _
  exact hp.mul hw

private theorem phaseWeight_L2 (X : Space n) (hx : 0<‖X‖) :
    MemLp (fun ξ => phase X ξ*weight n ξ) 2 volume ∧
    Real.sqrt (∫ ξ, (phase X ξ*weight n ξ)^2) ≤ constant n*‖X‖^(3/2:ℝ) := by
  have cap := kernelSq_integral n hx
  have im := cap.1.const_mul (phaseConstant^2)
  have point := phase_weight_sq X
  have hi : Integrable (fun ξ => (phase X ξ*weight n ξ)^2) volume :=
    im.mono' ((phaseWeight_measurable X).pow_const (2:ℕ)).aestronglyMeasurable
      (.of_forall fun ξ => by simpa only [Real.norm_eq_abs,abs_sq] using point ξ)
  refine ⟨(memLp_two_iff_integrable_sq (phaseWeight_measurable X).aestronglyMeasurable).2 hi,?_⟩
  have est := Real.sqrt_le_sqrt (integral_mono hi im point)
  rw [integral_const_mul,cap.2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq phaseConstant_pos.le,
    Real.sqrt_mul (pow_nonneg hx.le 3)] at est
  have eh : Real.sqrt (‖X‖^3) = ‖X‖^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast ‖X‖ 3,←Real.rpow_mul hx.le]
    norm_num
  rw [eh] at est
  exact est.trans_eq (by dsimp only [constant];ring)

/-- The integrand of `remainder g X` is integrable. -/
theorem remainder_integrable {g : Space n → H} (hg : MemLp g 2 volume) (X : Space n) :
    Integrable (fun ξ => (phase X ξ*weight n ξ) • g ξ) volume := by
  by_cases hx : X=0
  · simp [hx,phase]
  · exact memLp_one_iff_integrable.mp ((phaseWeight_L2 X (norm_pos_iff.mpr hx)).1.smul hg)

/-- **The bound** `‖remainder g X‖ ≤ C ‖g‖₂ ‖X‖^(3/2)`. -/
theorem remainder_le (g : Space n → H) (hg : MemLp g 2 volume) (X : Space n) :
    ‖remainder g X‖ ≤ constant n*l2Size g*‖X‖^(3/2:ℝ) := by
  by_cases hx : X=0
  · simp [hx,remainder,phase]
  obtain ⟨m,b⟩ := phaseWeight_L2 X (norm_pos_iff.mpr hx)
  let k (ξ : Space n) := phase X ξ*weight n ξ
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Space n)))
    (p := (2:ℝ)) (q := (2:ℝ)) (by norm_num [Real.holderConjugate_iff])
    (.of_forall (fun ξ => norm_nonneg (k ξ))) (.of_forall (fun ξ => norm_nonneg (g ξ)))
    (by simpa only [ENNReal.ofReal_ofNat] using (show MemLp (fun ξ => ‖k ξ‖) 2 volume from m.norm)) (by simpa using hg.norm)
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,←Real.sqrt_eq_rpow] at cs
  calc ‖remainder g X‖ ≤ ∫ ξ, ‖k ξ • g ξ‖ := norm_integral_le_integral_norm _
       _ = ∫ ξ, ‖k ξ‖*‖g ξ‖ := by simp only [norm_smul]
       _ ≤ (Real.sqrt (∫ ξ, (k ξ)^2))*l2Size g := cs
       _ ≤ _ := (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)).trans_eq (by dsimp only [l2Size];ring)

end ThermalCrystals.Ground.EvenFourier
