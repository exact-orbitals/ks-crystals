import ThermalCrystals.GroundMomentAux
import ThermalCrystals.GroundMoserEndpoint
import ThermalCrystals.GroundSmallPowerBridge
import ThermalCrystals.GroundPowerEnergy
import ThermalCrystals.GroundPowerForm
import ThermalCrystals.GroundMajorant

/-! A positive uniform floor for the true Γ ground on a closed torus, proved
through positive and inverse powers without a Euclidean Harnack theorem. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ThermalCrystals.GridMinimizer
open Moser BottomLower

/-- A true normalized Γ ground with a uniformly Lᵖ positive majorant has
a common positive essential lower bound. Its individual L∞ norm can depend
on the potential and grid. -/
theorem uniform_torus_ground_floor (L : Lattice) {p W : ℝ} (hp : 3/2 < p) (hW : 0 ≤ W) :
    ∃ d > (0 : ℝ), ∀ (v g : Cell → ℝ) (ε : ℝ), Integrable v μcell →
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε → (∀ x, 0 ≤ g x) →
      (∫ x, g x ^ 2 ∂μcell) = 1 → MemLp g ∞ μcell →
      eLpNorm (groundMajorant v ε) (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      ∀ᵐ x ∂μcell, d ≤ g x := by
  obtain ⟨C,hC,H⟩ := closed_torus_power_step L hp hW
  obtain ⟨K,hK,Hsmall⟩ := closed_torus_small_power_energy L hp hW
  let T := 2*(formPower p+1)
  have hT : 0 ≤ T := by
    have hp' : 0 < 2*p/3-1 := by linarith
    dsimp [T,formPower]; positivity
  let A := groundPoincareConst L*K
  have hlim : Tendsto (fun k => A*(smallPower k)^2) atTop (𝓝 0) := by
    simpa using (smallPower_tendsto_zero.pow 2).const_mul A
  obtain ⟨k,hbk,hAk⟩ := ((smallPower_tendsto_zero.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).and
    (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/2))).exists
  let b := smallPower k
  have hb : 0 < b := smallPower_pos k
  let F := ∏ j ∈ Finset.range (k+1), (C*(1+|smallPower j|)^T)^(1/smallPower j)
  have hF : 0 < F := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos
    (mul_pos hC (Real.rpow_pos_of_pos (by linarith [abs_nonneg (smallPower j)]) _)) _
  let J := Real.exp (8*A*b^2)
  let D := inverseConstant C T b * (F*J^(1/b))
  have hD : 0 < D := mul_pos (Real.exp_pos _)
    (mul_pos hF (Real.rpow_pos_of_pos (Real.exp_pos _) _))
  let δ := D⁻¹/2
  have hδ : 0 < δ := half_pos (inv_pos.mpr hD)
  refine ⟨δ,hδ,?_⟩
  intro v g ε hv he hg hmass ht hc
  let z := fun x => g x+δ
  let c := groundMajorant v ε
  have hc₀ : ∀ᵐ x ∂μcell, 0 ≤ c x := Eventually.of_forall fun x => by
    exact mul_nonneg (by norm_num) (add_nonneg (le_max_right _ _) (abs_nonneg _))
  have hz : ∀ᵐ x ∂μcell, 0 < z x := Eventually.of_forall fun x => add_pos_of_nonneg_of_pos (hg x) hδ
  have hz₀ := hz.mono fun x hx => hx.le
  let M := lpNorm g ∞ μcell
  have hM : 0 ≤ M := lpNorm_nonneg
  have hr : ∀ᵐ x ∂μcell, g x ∈ Icc 0 M := (ae_le_lpNorm_exponent_top ht).mono fun x hx =>
    ⟨hg x,by simpa only [Real.norm_eq_abs,abs_of_nonneg (hg x),M] using hx⟩
  have hzM : MemLp z ∞ μcell := ht.add (memLp_const δ)
  have hinv : MemLp (fun x => (z x)⁻¹) ∞ μcell := by
    apply memLp_top_of_bound hzM.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable δ⁻¹
    exact Eventually.of_forall fun x => by
      change ‖(g x + δ)⁻¹‖ ≤ δ⁻¹
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (add_nonneg (hg x) hδ.le))]
      exact inv_anti₀ hδ (le_add_of_nonneg_left (hg x))
  have hreg (s : ℝ) (hs : s < 1) := ground_inverse_power_kinetic L hv he hM hδ hr hs
  have hstep (s : ℝ) (hs : s ≤ 2/3) := H hs hc hc₀ hz (hreg s (by linarith)).1 (hreg s (by linarith)).2
  have hsmall := ground_small_power_product_of_kinetic L z hzM.aestronglyMeasurable (u := M+δ) hδ
    (hr.mono fun x hx => ⟨le_add_of_nonneg_left hx.1,add_le_add_left hx.2 δ⟩)
    hK.le hb hAk.le (fun s _hs hsb => by
      have hhalf : |s| ≤ 1/2 := hsb.trans hbk.le
      have hs : s < 1 := by linarith [le_abs_self s]
      exact ⟨(hreg s hs).1,Hsmall hhalf hc hc₀ hz (hreg s hs).1 (hreg s hs).2⟩)
  have hz₂ : 1 ≤ momentRoot z 2 := by
    have hmass' : 1 ≤ ∫ x, z x^(2:ℝ) ∂μcell := by
      simp only [Real.rpow_ofNat]
      apply hmass.ge.trans
      exact integral_mono (ht.mono_exponent (by norm_num : 2 ≤ (∞:ℝ≥0∞))).integrable_sq
        (hzM.mono_exponent (by norm_num : 2 ≤ (∞:ℝ≥0∞))).integrable_sq
        (fun x => pow_le_pow_left₀ (hg x) (le_add_of_nonneg_right hδ.le) 2)
    simpa only [momentRoot,Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) hmass' (by norm_num : (0:ℝ)≤1/2)
  have hseed : 1 ≤ F*momentRoot z b :=
    hz₂.trans (positive_of_raw hC hz₀ k (fun j _ => (hstep _ (smallPower_le_two_thirds j)).2))
  have hinit := inverse_momentRoot_of_product hz hb hF.le hsmall hseed
  have hbound := ground_inverse_of_raw hC hT hb hz₀ hinv (fun n => by
    apply (hstep _ _).2
    have : 0 < b*3^n := by positivity
    linarith)
  have hi : momentRoot (fun x => (z x)⁻¹) b = (∫ x, z x^(-b) ∂μcell)^(1/b) := by
    unfold momentRoot; rw [inverse_power_integral z hz]
  rw [hi] at hinit
  filter_upwards [hbound,hz] with x hx hzx
  have hdx : (z x)⁻¹ ≤ D := hx.trans (mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le)
  have hfinal : D⁻¹ ≤ z x := (inv_le_comm₀ hD hzx).mpr hdx
  dsimp only [z,δ] at hfinal ⊢
  linarith

end ThermalCrystals.GridMinimizer
