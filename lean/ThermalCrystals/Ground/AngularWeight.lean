module

public import ThermalCrystals.Ground.AngularHardy

/-! # Regularized inverse radial weights for the generic angular estimate -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Exponent for the tail above degree `k-1`. -/
def angularExponent (k : ℕ) (ε : ℝ) := (k:ℝ) + 1/2 - ε

/-- All radii and regularization parameters use the physical chart coordinates. The
unweighted base is the same function with exponent zero. -/
def angularWeight (a δ r : ℝ) : ℝ := (r^2+δ^2)^(-a/2 : ℝ)

@[simp] theorem angularWeight_zero (δ r : ℝ) : angularWeight 0 δ r = 1 := by simp [angularWeight]

theorem angularWeight_pos (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 < angularWeight a δ r :=
  Real.rpow_pos_of_pos (by positivity) _

theorem angularWeight_le_of_le (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r) :
    angularWeight a δ r ≤ ρ^(-a) := by
  have hb : 0 < ρ^2 := by positivity
  calc angularWeight a δ r ≤ (ρ^2)^(-a/2 : ℝ) := by
         apply Real.rpow_le_rpow_of_nonpos hb _ (by linarith)
         nlinarith [sq_nonneg δ, mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+ρ by linarith)]
       _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_mul hρ.le]; congr 1; push_cast; ring

/-- The pointwise localization cost of the radial factor. No constant deteriorates as `δ ↓ 0`. -/
theorem angularWeight_deriv (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (angularWeight a δ) (-(a*r)/(r^2+δ^2)*angularWeight a δ r) r := by
  have hp : 0 < r^2+δ^2 := by positivity
  have h := (((hasDerivAt_id r).pow 2).add_const (δ^2)).rpow_const (p := -a/2) (Or.inl hp.ne')
  convert h using 1
  · rfl
  · simp only [id_eq,Nat.cast_ofNat, Nat.reduceSubDiff,pow_one,mul_one]
    change _ = 2*r*(-a/2)* (r^2+δ^2)^(-a/2-1)
    rw [Real.rpow_sub_one hp.ne']
    unfold angularWeight
    ring

/-- The derivative of the radial weight costs at most its value times the exponent divided by the
radius. -/
theorem angularWeight_deriv_le {a δ r : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hr : 0 < r) :
    |deriv (angularWeight a δ) r| ≤ a/r*angularWeight a δ r := by
  rw [(angularWeight_deriv a hδ r).deriv,abs_mul,abs_div,abs_neg,abs_mul,
    abs_of_nonneg ha,abs_of_pos hr,abs_of_pos (by positivity : 0 < r^2+δ^2),
    abs_of_pos (angularWeight_pos a hδ r)]
  apply mul_le_mul_of_nonneg_right _ (angularWeight_pos a hδ r).le
  apply (div_le_div_iff₀ (by positivity) hr).mpr
  nlinarith [mul_nonneg ha (sq_nonneg δ)]

end ThermalCrystals.Ground.ColumnRegularity
