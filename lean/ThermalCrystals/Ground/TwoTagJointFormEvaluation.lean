module

public import ThermalCrystals.Ground.AngularSupportedColumn
public import ThermalCrystals.Ground.LiftJointRepresentative

/-! The spectator form coordinate of a supported second-tag energy graph embeds into the joint
column. -/

@[expose] public noncomputable section

open MeasureTheory Set
namespace ThermalCrystals.Ground.LiftRegularity

open ColumnRegularity TransverseDomain

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

set_option maxHeartbeats 2000000 in
/-- A square-integrable joint form-space representative evaluates almost
everywhere to the given two-tag column. -/
theorem jointForm_of_supported_yGraph (A : Q →L[ℂ] K)
    {Y : Set Phys} (hY : MeasurableSet Y) (v : GraphColumn A hY)
    {f : Phys × Phys → K} (mf : MemLp f 2 (volume : Measure (Phys × Phys)))
    (read : ∀ᵐ x ∂(volume : Measure Phys), ⇑(graphColumnValue A hY v x) =ᵐ[volume]
      fun y => f (x, y)) :
    ∃ q : Phys × Phys → Q, MemLp q 2 (volume : Measure (Phys × Phys)) ∧
      (fun z => A (q z)) =ᵐ[volume] f := by
  let P (w : ↥(graph (embed A hY))) : Lp Q 2 (volume : Measure Phys) := w.val.fst.val
  have P0 : P 0 = 0 := rfl
  have PLip : LipschitzWith 1 P := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro w u
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    change ‖(w - u).val.fst‖ ≤ ‖(w - u).val‖
    exact WithLp.norm_fst_le _ (w - u).val
  let vLp : Lp ↥(graph (embed A hY)) 2 (volume : Measure Phys) := v
  let t : Lp (Lp Q 2 (volume : Measure Phys)) 2 (volume : Measure Phys) := PLip.compLp P0 vLp
  obtain ⟨q, sq, mq, qr⟩ := JointRepresentative.uncurry_exists t
  have tr : ∀ᵐ x ∂(volume : Measure Phys),
      t x = P (lpValue (B := ↥(graph (embed A hY))) vLp x) :=
    LipschitzWith.coeFn_compLp PLip P0 vLp
  have nested : ∀ᵐ x ∂(volume : Measure Phys), ∀ᵐ y ∂(volume : Measure Phys),
      A (q (x, y)) = f (x, y) := by
    filter_upwards [read, qr, tr] with x hv hq ht
    let vx : ↥(graph (embed A hY)) := lpValue (B := ↥(graph (embed A hY))) vLp x
    let r : ↥(supported Q hY) := vx.val.fst
    have ht' : t x = r.val := ht.trans (show P vx = r.val from rfl)
    have hv' : ⇑(embed A hY r) =ᵐ[(volume : Measure Phys)] (fun y => f (x, y)) :=
      (show graphColumnValue A hY v x = embed A hY r from rfl) ▸ hv
    rw [ht'] at hq
    filter_upwards [hv', hq, embed_ae A hY r] with y ha hb hc
    exact ((congrArg A hb).symm.trans hc.symm).trans ha
  let f' : Phys × Phys → K := mf.aestronglyMeasurable.mk f
  have hff' : f =ᵐ[(volume : Measure (Phys × Phys))] f' := mf.aestronglyMeasurable.ae_eq_mk
  have hffProd : f =ᵐ[(volume : Measure Phys).prod (volume : Measure Phys)] f' := by
    rw [← Measure.volume_eq_prod Phys Phys]
    exact hff'
  have eq : (fun z => A (q z)) =ᵐ[(volume : Measure Phys).prod (volume : Measure Phys)] f' := by
    have hm : MeasurableSet {z : Phys × Phys | A (q z) = f' z} :=
      (A.continuous.comp_stronglyMeasurable sq).measurableSet_eq_fun
        mf.aestronglyMeasurable.stronglyMeasurable_mk
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [nested, Measure.ae_ae_eq_curry_of_prod hffProd] with x h₁ h₂
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    exact Eq.trans hy₁ hy₂
  rw [← Measure.volume_eq_prod Phys Phys] at mq eq
  exact ⟨q, mq, eq.trans hff'.symm⟩

end ThermalCrystals.Ground.LiftRegularity
