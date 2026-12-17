import ThermalCrystals.Ground.AuxGain
import ThermalCrystals.Ground.DefectBound

/-! Combine the frozen form and the displacement on the same tail.
For the odd estimate the representatives must agree at both reflected points. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap
open private flipY flipY_preserves from ThermalCrystals.Ground.AuxGain
open private two_norm_bound from ThermalCrystals.Ground.ShortMass

variable {d : ℕ} {L : ℝ} {f u v : ℕ → Chart d → ℂ}

theorem AuxGain.subseq (h : AuxGain L f) {θ : ℕ → ℕ} (mono : StrictMono θ) :
    AuxGain L (f ∘ θ) := by
  obtain ⟨C,hC,ok,full,cap⟩ := h
  refine ⟨C,hC,ok,full,?_⟩
  intro ε hε
  filter_upwards [cap ε hε] with z hz
  exact fun ho δ hd => mono.tendsto_atTop.eventually (hz ho δ hd)

theorem AuxGain.add (hu : AuxGain L u) (hv : AuxGain L v) :
    AuxGain L (fun n z => u n z + v n z) := by
  obtain ⟨C,hC,p,hp,a⟩ := hu
  obtain ⟨D,hD,q,hq,b⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,fun z => p z ∧ q z,hp.and hq,?_⟩
  intro ε hε
  filter_upwards [a _ (half_pos hε),b _ (half_pos hε)] with z ha hb h δ hd
  filter_upwards [ha h.1 _ (half_pos hd),hb h.2 _ (half_pos hd)] with n hn hm
  constructor
  · exact (norm_add_le _ _).trans ((add_le_add hn.1 hm.1).trans_eq (by ring))
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add hn.2 hm.2).trans_eq (by ring))

theorem AuxGain.neg (hu : AuxGain L u) : AuxGain L (fun n z => -u n z) := by
  obtain ⟨C,hC,p,hp,a⟩ := hu
  refine ⟨C,hC,p,hp,?_⟩
  intro ε hε
  filter_upwards [a ε hε] with z hz h δ hd
  filter_upwards [hz h δ hd] with n hn
  rw [show -u n z - -u n (z.1,-z.2) = -(u n z - u n (z.1,-z.2)) by ring,
    norm_neg,norm_neg]
  exact hn

theorem AuxGain.sub (hu : AuxGain L u) (hv : AuxGain L v) :
    AuxGain L (fun n z => u n z - v n z) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem AuxGain.congr_ae (hu : AuxGain L u)
    (eq : ∀ᶠ n in atTop, f n =ᵐ[volume.restrict (ball 0 L)] u n) : AuxGain L f := by
  obtain ⟨C,hC,p,hp,cap⟩ := hu
  obtain ⟨N,hN⟩ := eventually_atTop.mp eq
  let agree := fun z : Chart d => ∀ n ≥ N, f n z = u n z
  have full : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), agree z := by
    filter_upwards [ae_all_iff.mpr fun n : {m : ℕ // N ≤ m} => hN n.val n.property] with z hz
    exact fun n hn => hz ⟨n,hn⟩
  have reflected : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), agree (flipY z) := by
    have ho := (ae_restrict_iff' measurableSet_ball).mp full
    refine (ae_restrict_iff' measurableSet_ball).mpr ?_
    filter_upwards [(flipY_preserves (d := d)).quasiMeasurePreserving.ae ho] with z hr h
    exact hr (by simpa only [flipY,mem_ball_zero_iff,Prod.norm_def,norm_neg] using h)
  refine ⟨C,hC,fun z => p z ∧ agree z ∧ agree (flipY z),hp.and (full.and reflected),?_⟩
  intro ε hε
  filter_upwards [cap ε hε] with z hz h δ hd
  filter_upwards [hz h.1 δ hd,eventually_ge_atTop N] with n hn le
  have hr : f n (z.1,-z.2) = u n (z.1,-z.2) := h.2.2 n le
  rw [h.2.1 n le,hr]
  exact hn

theorem combine_raw {B : ℝ≥0∞}
    (eq : ∀ᶠ n in atTop, f n =ᵐ[volume.restrict (ball 0 L)] fun z => u n z - v n z)
    (hu : RawBounds L u) (hv : AuxGain L v) (hB : B ≠ ⊤)
    (mass : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball 0 L, ‖v n z‖ₑ ^ 2) ≤ B) : RawBounds L f := by
  obtain ⟨⟨K,hK⟩,gain⟩ := hu
  let μ := volume.restrict (ball (0 : Chart d) L)
  let A := B ^ (1/2 : ℝ)
  have hA : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB
  refine ⟨⟨K + A.toReal,?_⟩,(gain.sub hv).congr_ae eq⟩
  filter_upwards [eq,hK,mass] with n he hk hm
  obtain ⟨mem,bound⟩ := hk
  have fin := ENNReal.add_ne_top.mpr (And.intro mem.eLpNorm_ne_top hA)
  have est : eLpNorm (f n) 2 μ ≤ eLpNorm (u n) 2 μ + A := by
    have same : f n =ᵐ[μ] u n - v n := he
    rw [eLpNorm_congr_ae same]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl (two_norm_bound hm.1 hm.2))
  have mf : MemLp (f n) 2 μ := est.trans_lt fin.lt_top
  refine ⟨mf,?_⟩
  rw [Lp.norm_toLp] at bound ⊢
  refine (ENNReal.toReal_mono fin est).trans ?_
  rw [ENNReal.toReal_add mem.eLpNorm_ne_top hA]
  exact add_le_add bound le_rfl

end ThermalCrystals.Ground.JOrigin
