import ThermalCrystals.Ground.ShortParts
import ThermalCrystals.Ground.OriginCenteredLocal
import ThermalCrystals.Ground.TestedLowerAxis

/-! Extract a scalar row on the original ball from the tested mixed estimate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- The same evaluation estimate applies with and without the scalar gauge. -/
private theorem kernel_control {d : ℕ} {B : ℝ} (L : ℝ)
    (K : Chart d → MixedSobolev.Row d) (hK : Continuous K)
    (v : ℕ → MixedSobolev.Row d) (hv : ∀ n, ‖v n‖ ≤ B) :
    EquicontinuousOn (fun n z => inner ℂ (K z) (v n)) (closedBall 0 L) ∧
    ∃ C : ℝ, ∀ n, ∀ z ∈ closedBall (0 : Chart d) L, ‖inner ℂ (K z) (v n)‖ ≤ C := by
  constructor
  · intro z _
    rw [uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro ε hε
    have hc : ContinuousWithinAt (fun w => ‖K z - K w‖ * B) (closedBall 0 L) z :=
      ((continuous_const.sub hK).norm.mul continuous_const).continuousWithinAt
    have small : ‖K z - K z‖ * B < ε := by simpa using hε
    filter_upwards [hc.tendsto.eventually (gt_mem_nhds small)] with w hw n
    rw [dist_eq_norm, ← inner_sub_left]
    exact lt_of_le_of_lt ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))) hw
  · obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Chart d) L).exists_bound_of_continuousOn
      hK.continuousOn
    exact ⟨M * B,fun n z hz => (norm_inner_le_norm _ _).trans
      (mul_le_mul (hM z hz) (hv n) (norm_nonneg _) ((norm_nonneg _).trans (hM z hz)))⟩

/-- A continuous reading of an a.e. radial scalar is radial throughout the open ball. -/
private theorem radial_reading {d : ℕ} {L : ℝ} {f u : Chart d → ℂ}
    (rad : TagRadialOn f (ball 0 L)) (cont : ContinuousOn u (ball 0 L))
    (rep : f =ᵐ[volume.restrict (ball 0 L)] u) : TagRadialOn u (ball 0 L) := by
  intro x x' y hz hn
  let A := (ℝ ∙ (x - x'))ᗮ.reflection
  let Φ : Chart d → Chart d := fun z => (A z.1,z.2)
  have mp : MeasurePreserving Φ (volume : Measure (Chart d)) volume :=
    A.measurePreserving.prod (MeasurePreserving.id (volume : Measure (Dim 1)))
  have inside : MapsTo Φ (ball 0 L) (ball 0 L) := by
    intro z h
    simpa only [Φ,mem_ball_zero_iff,Prod.norm_def,LinearIsometryEquiv.norm_map] using h
  have same : u =ᵐ[volume.restrict (ball 0 L)] u ∘ Φ := by
    rw [EventuallyEq,ae_restrict_iff' measurableSet_ball]
    have eq := (ae_restrict_iff' measurableSet_ball).mp rep.symm
    filter_upwards [eq,mp.quasiMeasurePreserving.ae eq] with z h₁ h₂ h
    rw [Function.comp_apply,h₁ h,h₂ (inside h)]
    exact rad z.1 (A z.1) z.2 h (A.norm_map z.1).symm
  have hc : Continuous Φ := (A.continuous.comp continuous_fst).prodMk continuous_snd
  have eq := Measure.eqOn_open_of_ae_eq same isOpen_ball cont (cont.comp hc.continuousOn inside)
  have hA : A x = x' := Submodule.reflection_sub hn
  simpa only [Function.comp_apply,Φ,hA] using eq hz

/-- One extraction supplies the centred gain. Axis decay and the exact radial
identities hold for the same representatives and survive this extraction. -/
theorem TestedForm.row {d : ℕ} {L : ℝ} {f : ℕ → Chart d → ℂ} (h : TestedForm L f)
    (hL : 0 < L) (rad : ∀ n, TagRadialOn (f n) (ball 0 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Row d L, ∀ n,
      v.u n =ᵐ[volume.restrict (ball 0 L)] f (φ n) := by
  obtain ⟨κ,τ,B,u,hu,raw,low⟩ := h
  choose v hnorm even read fixed using fun n => even_representative (rad n) (raw n)
  have hv (n) := (hnorm n).trans (hu n)
  have axis : Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L,
      ‖MixedSobolev.representative (v n) (0,y)‖ₑ ^ 2) atTop (𝓝 0) := by
    simp only [fixed]
    exact low
  let G := fun z : Chart d => formGauge κ τ z
  have hG : Continuous G := by unfold G formGauge; fun_prop
  let F := fun n z => G z * MixedSobolev.representative (v n) z
  obtain ⟨_,ct,φ,hφ,a,_,point,gain⟩ :=
    ShortForm.extract hL F G hG (formGauge_modulus κ τ) (fun y => by simp [G,formGauge])
      v hv even (fun _ _ _ => rfl) axis
  have zero : ∀ y : Phys, ‖y‖ < L →
      Tendsto (fun n => MixedSobolev.representative (v n) (0,y)) atTop (𝓝 0) := by
    refine SelectionGate.tested_axis (u := fun n => MixedSobolev.representative (v n))
      (kernel_control L _ (MixedSobolev.kernel_continuous d) v hv).1 ?_
    simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using axis
  let K := fun z : Chart d => G z • MixedSobolev.kernel (d := d) z
  have hK : Continuous K := hG.smul (MixedSobolev.kernel_continuous d)
  have desc : (fun n => F (φ n)) = fun n z => inner ℂ (K z) (v (φ n)) := by
    funext n z
    simp only [F,K,G,formGauge,MixedSobolev.representative,inner_smul_left,Complex.conj_ofReal]
  obtain ⟨he,C,bd⟩ := kernel_control L K hK (fun n => v (φ n)) (fun n => hv (φ n))
  have ga : GainOn L (fun n => F (φ n)) := ⟨a,gain,point⟩
  obtain ⟨w,hw⟩ := ga.row (B := C) hL (by rw [desc]; exact he)
    (by
      intro n z hz
      have eq : F (φ n) z = inner ℂ (K z) (v (φ n)) := congrFun (congrFun desc n) z
      change ‖F (φ n) z‖ ≤ C
      rw [eq]
      exact bd n z hz)
    (fun n => radial_reading (rad (φ n)) (ct (φ n)) (read (φ n))) (by
      intro y hy
      simpa only [F,mul_zero,Function.comp_def] using
        ((zero y hy).comp hφ.tendsto_atTop).const_mul (G (0,y)))
  refine ⟨φ,hφ,w,?_⟩
  rw [hw]
  exact fun n => (read (φ n)).symm

end ThermalCrystals.Ground.JOrigin
