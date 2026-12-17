import ThermalCrystals.Ground.NormingColumnWeight

/-! # Exponential separation on the physical spectator configurations -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
variable {S : Lattice} {n : ℕ}

/-- The actual continuous spectator exponential used on both sides of the resolvent. -/
def normingColumnExponential (φ : Rep n) (α : ℝ) : Rep n :=
  ⟨fun q => Real.exp (α*φ q),Real.continuous_exp.comp (continuous_const.mul φ.continuous)⟩

/-- Differentiate the exponential along every periodic Cartesian flow. -/
def normingColumnExponentialDerivatives {φ : Rep n} (D : FirstDerivatives S φ) (α : ℝ) :
    FirstDerivatives S (normingColumnExponential φ α) where
  d i j := ⟨fun q => normingColumnExponential φ α q * (α * D.d i j q),
    (normingColumnExponential φ α).continuous.mul (continuous_const.mul (D.d i j).continuous)⟩
  first i j q t := ((D.first i j q t).const_mul α).exp

theorem normingColumnExponential_gradient {φ : Rep n} (D : FirstDerivatives S φ) (α : ℝ)
    (unit : ∀ q, ∑ i, ∑ j, (D.d i j q)^2 ≤ 1) (q : SectorConfig n) :
    (∑ i, ∑ j, ((normingColumnExponentialDerivatives D α).d i j q)^2) ≤
      α^2*(normingColumnExponential φ α q)^2 := by
  let g := normingColumnExponential φ α q
  change (∑ i, ∑ j, (g*(α*D.d i j q))^2) ≤ α^2*g^2
  simp only [mul_pow,← Finset.mul_sum]
  calc _ = (α^2*g^2)*(∑ i, ∑ j, (D.d i j q)^2) := by
             simp only [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro i _
             apply Finset.sum_congr rfl
             intro j _
             ring
       _ ≤ _ := mul_le_of_le_one_right (by positivity) (unit q)

/-- Actual source and receiver vectors in the physical column Hilbert space. The inverse
exponential on the receiver is a bounded multiplier because the configuration is compact. -/
theorem normingColumnExponential_separates (φ : Rep n) {α d : ℝ} (positive : 0 ≤ α)
    (u v : ColumnSpace' S n)
    (source : ∀ᵐ p ∂columnMeasure' S n, v p ≠ 0 → φ p.2.2.2 = 0)
    (receiver : ∀ᵐ p ∂columnMeasure' S n, u p ≠ 0 → d ≤ φ p.2.2.2) :
    let W := twoHoleColumnMult S (normingColumnExponential φ α)
    W v = v ∧ ∃ u' : ColumnSpace' S n, W u' = u ∧ ‖u'‖ ≤ Real.exp (-(α*d))*‖u‖ := by
  let g := normingColumnExponential φ α
  let h := normingColumnExponential φ (-α)
  let u' := twoHoleColumnMult S h u
  refine ⟨?_,u',?_,?_⟩
  · apply Lp.ext
    filter_upwards [twoHoleColumnMult_ae g v,source] with p hp hs
    change (twoHoleColumnMult S g v) p = v p
    rw [hp]
    by_cases hv : v p = 0
    · simp [hv]
    · simp [g,normingColumnExponential,hs hv]
  · apply Lp.ext
    filter_upwards [twoHoleColumnMult_ae g u',twoHoleColumnMult_ae h u] with p hp hq
    change u' p = _ at hq
    change (twoHoleColumnMult S g u') p = u p
    rw [hp,hq,← mul_assoc,← Complex.ofReal_mul]
    simp [g,h,normingColumnExponential,← Real.exp_add,neg_mul]
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [twoHoleColumnMult_ae h u,receiver] with p hp hr
    change ‖twoHoleColumnMult S h u p‖ ≤ _
    rw [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hu : u p = 0
    · simp [hu]
    · change |Real.exp (-α*φ p.2.2.2)| * ‖u p‖ ≤ _
      rw [abs_of_pos (Real.exp_pos _),neg_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (hr hu) positive))) (norm_nonneg _)

end ThermalCrystals.Ground
