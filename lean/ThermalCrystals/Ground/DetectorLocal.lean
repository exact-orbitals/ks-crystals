import ThermalCrystals.Ground.NormingExteriorForm
import ThermalCrystals.Ground.NormingFieldGate
import ThermalCrystals.Ground.NormingWaveOperator
import ThermalCrystals.Ground.TwoHoleColumnIMS
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TheoremJNormingLate

/-! Testing an approximant at fixed contrast and recovering detection on the actual vector. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic

private theorem detector_loss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) (ha' : a ≤ 1)
    (ξ v w e : H) (hξ : ‖ξ‖ ≤ 3*ε/4) (he : ‖e‖ ≤ ε/8)
    (pair : inner ℂ ξ e = inner ℂ ξ (v-w))
    (detect : (3*ε/2)^2/8 ≤ (inner ℂ ξ ((a:ℂ) • v)).re) :
    ε^2/8 ≤ (inner ℂ ξ w).re := by
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at detect
  have nonneg : 0 ≤ (inner ℂ ξ v).re := by
    by_contra! h
    exact (not_lt_of_ge ((by positivity : (0:ℝ) ≤ (3*ε/2)^2/8).trans detect))
      (mul_neg_of_pos_of_neg ha h)
  have lower := detect.trans (mul_le_of_le_one_left nonneg ha')
  have loss := (Complex.re_le_norm (inner ℂ ξ e)).trans ((norm_inner_le_norm ξ e).trans
    (mul_le_mul hξ he (norm_nonneg _) (by positivity)))
  rw [pair, inner_sub_right, Complex.sub_re] at loss
  linarith only [loss,lower,sq_nonneg ε]

namespace PhysicalNormingTest
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
  {Γ : GroundCell M l hl} {hN : M.q*l^3=n+2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {X Y : Cell} {δ C b K τ ε U H : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
  {f : Fin 2 → GateKinetic.Rep n}
local notation "S" => Λ.supercell l hl
local notation "V" => ColumnSpace' S n
local notation "P" => twoHoleSmoothMask S n X Y (b/2)
local notation "A" => twoHoleSmoothMask S n X Y (2*b)

/-- The test ignores the complement of the padded physical mask. -/
private theorem inner_pad {v w : V} (t : PhysicalNormingTest Q b K τ ε U f v w)
    (hb : 0 < b) (x : V) :
    inner ℂ (Q.evaluation t.test) (P x) = inner ℂ (Q.evaluation t.test) x := by
  have fixes : P (Q.evaluation t.test) = Q.evaluation t.test := by
    apply Lp.ext
    filter_upwards [twoHoleSmoothMask_coe S n X Y (b/2) (Q.evaluation t.test), t.support]
      with p hp ht
    rw [hp]
    by_cases hz : Q.evaluation t.test p = 0
    · rw [hz,mul_zero]
    · have one : twoHoleSymbol X Y (2*(b/2)) n p = 1 := by
        rw [show 2*(b/2) = b by ring]
        exact (ht (.inl hz)).1
      rw [twoHoleSmooth_eq_one (half_pos hb) one, Complex.ofReal_one, one_mul]
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_twoHoleSmoothMask S n X Y (b/2))
  have h := sym (Q.evaluation t.test) x
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [← h,fixes]

/-- In the physical package b is 16s/l. Only the error behind the 8s
mask enters. The caller supplies the late test at contrast 3ε/2, with
its actual form bound H. Rescaling decreases every bound. -/
theorem transferDetection (hb : 0 < b) (hε : 0 < ε)
    (W : V →L[ℂ] V) (w v : V) (z : Q.Carrier) (hz : Q.evaluation z = A v)
    (contrast : ε ≤ ‖A w‖) (close : ‖P (v-w)‖ ≤ ε/8)
    (form : ‖z‖ ≤ H) (pad : ‖P v‖ ≤ H) (moment : ‖W (A v)‖ ≤ H)
    (late : ∀ (x : V) (y : Q.Carrier), Q.evaluation y = A x →
      (3*ε/2)/2 ≤ ‖A x‖ → ‖y‖ ≤ H → ‖P x‖ ≤ H → ‖W (A x)‖ ≤ H →
      Nonempty (PhysicalNormingTest Q b K τ (3*ε/2) U f
        (twoHoleColumnMult S (normingFieldGate f K) (A x)) x)) :
    ∃ u : V, ‖u‖ ≤ 3*ε/4 ∧ Nonempty (PhysicalNormingTest Q b K τ ε U f u w) := by
  have diff : ‖A v - A w‖ ≤ ε/8 := by
    rw [← map_sub, ← twoHoleSmoothMask_comp_of_two_le S n X Y (half_pos hb)
      (by linarith : 2*(b/2) ≤ 2*b)]
    exact (((A).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_twoHoleSmoothMask_le S n X Y _))).trans close
  have lower : 3*ε/4 ≤ ‖A v‖ := by
    have bound := abs_norm_sub_norm_le (A v) (A w)
    linarith only [neg_le_abs (‖A v‖ - ‖A w‖), bound, diff, contrast, hε]
  have hv : 0 < ‖A v‖ := lt_of_lt_of_le (by positivity) lower
  let a := (3*ε/4)/‖A v‖
  have ha : 0 < a := div_pos (by positivity) hv
  have ha' : a ≤ 1 := (div_le_one hv).mpr lower
  have hac : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have fixed : ‖A ((a : ℂ) • v)‖ = 3*ε/4 := by
    rw [map_smul,norm_smul,hac]
    exact div_mul_cancel₀ _ hv.ne'
  obtain ⟨t⟩ := late ((a : ℂ) • v) ((a : ℂ) • z)
    (by rw [map_smul,hz,map_smul]) (by rw [fixed]; linarith)
    (by rw [norm_smul,hac]; exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans form)
    (by rw [map_smul,norm_smul,hac]; exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans pad)
    (by rw [map_smul,map_smul,norm_smul,hac]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans moment)
  have input_bound :
      ‖twoHoleColumnMult S (normingFieldGate f K) (A ((a : ℂ) • v))‖ ≤ 3*ε/4 := by
    refine le_trans ?_ fixed.le
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [twoHoleColumnMult_ae (normingFieldGate f K) (A ((a : ℂ) • v))]
      with p hp
    rw [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (normingFieldGate_range f K _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (normingFieldGate_range f K _).2
  have hξ : ‖Q.evaluation t.test‖ ≤ 3*ε/4 := by
    rw [t.eval_test]
    refine ((normingWavePower Q.evaluation τ 0).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_normingWavePower_zero _ _)).trans input_bound)
  have detection := detector_loss hε ha ha' (Q.evaluation t.test) v w (P (v-w))
    hξ close (inner_pad t hb (v-w)) t.detection
  exact ⟨_,input_bound,⟨⟨t.test,t.image,t.eval_test,t.eval_image,t.graph,t.norm_bound,detection,t.support⟩⟩⟩

end PhysicalNormingTest
end ThermalCrystals.Ground
