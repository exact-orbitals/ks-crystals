import ThermalCrystals.Ground.MixedSobolevExtraction
import ThermalCrystals.Ground.ShortAxisMass
import ThermalCrystals.Ground.TheoremJRow6

/-! Scalar compactness for the frozen form pairing in the image equation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Asymptotics
open scoped Topology ENNReal
namespace ThermalCrystals.Ground.ShortForm
open AxisBootstrap

/-- The weighted scalar row is bounded after pairing in the frozen form.
The axis vanishes only in the volume limit. Evenness survives on that same
subsequence, so the critical remainder applies to the limiting row. -/
theorem extract {d : ℕ} {L B : ℝ} (hL : 0 < L) (F : ℕ → Chart d → ℂ)
    (G : Chart d → ℂ) (hG : Continuous G)
    (hGy : (fun z : Chart d => G z - G (z.1,0)) =O[𝓝 0] fun z => ‖z.2‖ ^ (1/2:ℝ))
    (hne : ∀ y : Phys, G (0,y) ≠ 0)
    (w : ℕ → MixedSobolev.Row d) (bound : ∀ n, ‖w n‖ ≤ B)
    (even : ∀ n, Function.Even (MixedSobolev.tagProfile (w n)))
    (read : ∀ n (z : Chart d), z ∈ ball 0 L →
      F n z = G z * MixedSobolev.representative (w n) z)
    (axis : Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L,
      ‖MixedSobolev.representative (w n) (0,y)‖ₑ ^ 2) atTop (𝓝 0)) :
    (∃ C ≥ (0:ℝ), ∀ n (z : Chart d), z ∈ ball 0 L → ‖F n z‖ ≤ C) ∧
    (∀ n, ContinuousOn (F n) (ball 0 L)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : Chart d → ℂ, ContinuousOn a (ball 0 L) ∧
      (∀ z ∈ ball (0 : Chart d) L, Tendsto (fun n => F (φ n) z) atTop (𝓝 (a z))) ∧
      CentredGain a := by
  refine ⟨?_,?_,?_⟩
  · have hc : Continuous (fun z : Chart d => ‖G z‖ * (‖MixedSobolev.kernel z‖ * B)) :=
      hG.norm.mul ((MixedSobolev.kernel_continuous d).norm.mul continuous_const)
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Chart d) L).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨C,(norm_nonneg _).trans (hC 0 (mem_closedBall_self hL.le)),?_⟩
    intro n z hz
    rw [read n z hz,norm_mul,MixedSobolev.representative]
    have h := hC z (ball_subset_closedBall hz)
    rw [Real.norm_eq_abs] at h
    refine le_trans ?_ ((le_abs_self _).trans h)
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (bound n) (norm_nonneg _))) (norm_nonneg _)
  · intro n
    exact (hG.mul (MixedSobolev.representative_continuous (w n))).continuousOn.congr
      (fun z hz => read n z hz)
  obtain ⟨φ,hφ,v,hv⟩ := MixedSobolev.common_subsequence (fun _ : Unit => d)
    (fun _ => w) (fun _ => B) (fun _ => bound)
  let u := v ()
  have point (z : MixedSobolev.Chart d) :
      Tendsto (fun n => MixedSobolev.representative (w (φ n)) z) atTop
        (𝓝 (MixedSobolev.representative u z)) :=
    (hv ()).2.1 (MixedSobolev.kernel z)
  have ev : Function.Even (MixedSobolev.tagProfile u) := by
    apply MixedSobolev.tagProfile_even
    intro X y
    have eq (n : ℕ) : MixedSobolev.representative (w n) (-X,y) =
        MixedSobolev.representative (w n) (X,y) := by
      rw [MixedSobolev.representative_eq_receiverValue,
        MixedSobolev.representative_eq_receiverValue,even n X]
    exact tendsto_nhds_unique ((point (-X,y)).congr fun n => eq (φ n)) (point (X,y))
  let a := fun z : Chart d => G z * MixedSobolev.representative u z
  have cont : ContinuousOn a (ball 0 L) :=
    (hG.mul (MixedSobolev.representative_continuous u)).continuousOn
  have lim (z : Chart d) (hz : z ∈ ball 0 L) :
      Tendsto (fun n => F (φ n) z) atTop (𝓝 (a z)) :=
    ((point z).const_mul (G z)).congr fun n => (read (φ n) z hz).symm
  have trace (v : MixedSobolev.Row d) :
      Continuous (fun y : Phys => MixedSobolev.representative v (0,y)) :=
    (MixedSobolev.representative_continuous v).comp (continuous_const.prodMk continuous_id)
  have vanish := JOrigin.zero_of_axis_mass_on
    (f := fun n y => MixedSobolev.representative (w (φ n)) (0,y))
    (trace u).continuousOn (fun y _ => point (0,y)) (axis.comp hφ.tendsto_atTop)
    (fun n => (trace (w (φ n))).continuousOn)
  have zero (y : Phys) (hy : ‖y‖ < L) : a (0,y) = 0 := by
    simp only [a,vanish y (mem_ball_zero_iff.mpr hy),mul_zero]
  exact ⟨φ,hφ,a,cont,lim,centredGain_of_row hL hG hGy hne u ev (fun _ _ => rfl) zero⟩

end ThermalCrystals.Ground.ShortForm
