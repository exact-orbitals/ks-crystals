import ThermalCrystals.Ground.TheoremJStatements
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A tail estimate determines a pointwise representative of the L² limit
of convex combinations. The null set is independent of the tolerances. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

private theorem hull_representative {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℂ) (hf : ∀ n, MemLp (f n) 2 μ)
    {n : ℕ} {u : Lp ℂ 2 μ}
    (h : u ∈ convexHull ℝ ((fun j => (hf j).toLp (f j)) '' Set.Ici n)) :
    ∃ w ∈ convexHull ℝ (f '' Set.Ici n), u =ᵐ[μ] w := by
  let S := {v : Lp ℂ 2 μ | ∃ w ∈ convexHull ℝ (f '' Set.Ici n), v =ᵐ[μ] w}
  refine (mem_convexHull_iff.mp h) S ?_ ?_
  · rintro _ ⟨j,hj,rfl⟩
    exact ⟨f j,subset_convexHull ℝ _ ⟨j,hj,rfl⟩,(hf j).coeFn_toLp⟩
  · rintro v ⟨p,hp,ep⟩ w ⟨q,hq,eq⟩ a b ha hb hab
    refine ⟨a • p + b • q,convex_convexHull ℝ _ hp hq ha hb hab,?_⟩
    filter_upwards [Lp.coeFn_add (a • v) (b • w),Lp.coeFn_smul a v,
      Lp.coeFn_smul b w,ep,eq] with z hadd hv hw hpz hqz
    simp only [hadd,Pi.add_apply,hv,hw,Pi.smul_apply,hpz,hqz]

private theorem hull_point_bound {α : Type*} {f : ℕ → α → ℂ} {n : ℕ}
    {w : α → ℂ} (hw : w ∈ convexHull ℝ (f '' Set.Ici n)) {z : α} {B : ℝ}
    (bound : ∀ j ≥ n, ‖f j z‖ ≤ B) : ‖w z‖ ≤ B := by
  refine (mem_convexHull_iff.mp hw) {u : α → ℂ | ‖u z‖ ≤ B} ?_ ?_
  · rintro _ ⟨j,hj,rfl⟩
    exact bound j hj
  · intro u hu v hv a b ha hb hab
    change ‖a • u z + b • v z‖ ≤ B
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem cap_limit {d : ℕ} {L : ℝ} (f : ℕ → Chart d → ℂ)
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 L)))
    {y : ℕ → Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    {v : Lp ℂ 2 (volume.restrict (ball (0 : Chart d) L))}
    (tail : ∀ n, y n ∈ convexHull ℝ ((fun j => (hf j).toLp (f j)) '' Set.Ici n))
    (lim : Tendsto y atTop (𝓝 v))
    (cap : ∃ ok : Chart d → Prop, (∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ok z) ∧
      ∀ ε > (0:ℝ), ∀ᶠ z : Chart d in 𝓝 0, ok z → ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
      ‖f n z‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ + δ) :
    ∃ g : Chart d → ℂ, g =ᵐ[volume.restrict (ball 0 L)] v ∧
      (g =o[𝓝 0] fun z => radius z ^ (2:ℝ)) := by
  classical
  choose w hw eq using fun n => hull_representative f hf (tail n)
  obtain ⟨φ,hφ,pt⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  obtain ⟨ok,hok,cap⟩ := cap
  let good := fun z : Chart d => ok z ∧ Tendsto (fun i => w (φ i) z) atTop (𝓝 (v z))
  have full : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), good z := by
    filter_upwards [hok,pt,ae_all_iff.mpr eq] with z ho hz he
    exact ⟨ho,hz.congr fun i => he (φ i)⟩
  refine ⟨fun z => if good z then v z else 0,full.mono fun z hz => ite_eq_left hz,?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [cap ε hε] with z hz
  by_cases h : good z
  · rw [ite_eq_left h]
    obtain ⟨ho,h⟩ := h
    refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto h.norm ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hz ho δ hδ)
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop N] with i hi
    exact hull_point_bound (z := z) (hw (φ i)) (fun j hj => hN j (hi.trans hj))
  · rw [ite_eq_right h,norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)

end ThermalCrystals.Ground.JOrigin
