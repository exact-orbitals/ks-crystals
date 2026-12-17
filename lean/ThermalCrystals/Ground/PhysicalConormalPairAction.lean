import ThermalCrystals.Ground.PhysicalConormalIntegratedForm
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-! # The separate selected-pair form on the transverse complex space -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private measurable_jet_components from ThermalCrystals.Ground.PhysicalConormalJointJets
variable {B H : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)

omit [CompleteSpace B] [CompleteSpace H] in
/-- The actual scalar tag-pair multiplier inherits its own order-dependent bounds
when integrated against the two evaluated columns. -/
theorem integrated_scalar_pair_jets (E : B →L[ℂ] H) (hc : ‖E‖≤1) (P₀ : P → ℝ)
    {b : ℝ} {K : ℕ → ℝ} (nn : ∀ i, 0≤K i) (reg : ContDiffOn ℝ ∞ P₀ (ball 0 b))
    (size : ∀ i z, z∈ball 0 b → ‖iteratedFDeriv ℝ i P₀ z‖≤K i)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀⊆ball 0 b)
    (u v : Lp B 2 volY) :
    let h := fun x : Phys => ∫ y in Y₀, P₀ (x,y) • inner ℂ (E (u y)) (E (v y))
    ContDiffOn ℝ ∞ h (ball 0 b) ∧ ∀ i x, ‖x‖<b →
      ‖iteratedFDeriv ℝ i h x‖≤K i*(‖u‖*‖v‖) := by
  let q (y : Phys) := inner ℂ (E (u y)) (E (v y))
  let op (y : Phys) := ContinuousLinearMap.toSpanSingleton ℝ (q y)
  let f (y : Phys) := op y ∘ P₀
  have oq (y : Phys) : ‖op y‖≤‖u y‖*‖v y‖ := by
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      ((E.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg (u y))))
      ((E.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg (v y))))
      (norm_nonneg _) (norm_nonneg _))
  have smooth (z : P) (hz : z∈ball 0 b) := reg.contDiffAt (isOpen_ball.mem_nhds hz)
  have jets (y : Phys) (i : ℕ) (z : P) (hz : z∈ball 0 b) :
      iteratedFDeriv ℝ i (f y) z=(op y).compContinuousMultilinearMap (iteratedFDeriv ℝ i P₀ z) :=
    (op y).iteratedFDeriv_comp_left (smooth z hz) (by simp)
  apply integrate_transverse_jets nn mY cap u v f
  · exact fun y _ => (op y).contDiff.comp_contDiffOn reg
  · intro y _ i z hz
    rw [jets y i z hz]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_mul (oq y) (size i z hz) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm ..))
  · intro i x hx
    let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    apply measurable_jet_components (e.prod e)
    intro t
    have inside {y : Phys} (hy : y∈Y₀) : (x,y)∈ball 0 b := by
      exact mem_ball_zero_iff.mpr (by simpa only [Prod.norm_def,max_lt_iff] using And.intro hx (mem_ball_zero_iff.mp (cap hy)))
    have sm : ContinuousOn (iteratedFDeriv ℝ i P₀) (ball 0 b) :=
      (reg.continuousOn_iteratedFDerivWithin (by simp) isOpen_ball.uniqueDiffOn).congr
        (fun z hz => (iteratedFDerivWithin_of_isOpen i isOpen_ball hz).symm)
    have left : AEStronglyMeasurable (fun y => iteratedFDeriv ℝ i P₀ (x,y) t) ((volY).restrict Y₀) :=
      ((ContinuousMultilinearMap.apply ℝ _ ℝ t).continuous.comp_continuousOn
        (sm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => inside h))).aestronglyMeasurable mY
    have right : AEStronglyMeasurable q ((volY).restrict Y₀) :=
      (E.continuous.comp_aestronglyMeasurable (Lp.stronglyMeasurable u).aestronglyMeasurable).inner
        (E.continuous.comp_aestronglyMeasurable (Lp.stronglyMeasurable v).aestronglyMeasurable)
    apply (left.smul right).congr
    filter_upwards [ae_restrict_mem mY] with y hy
    rw [jets y i _ (inside hy)]
    rfl

omit [CompleteSpace B] [CompleteSpace H] in
/-- On the common supported transverse Hilbert space the selected-pair contribution is
itself a bounded complex sesquilinear form, with its own matrix sizes at every order. -/
theorem exists_supported_scalar_pair_action (E : B →L[ℂ] H) (hc : ‖E‖≤1) (P₀ : P → ℝ)
    {b : ℝ} {K : ℕ → ℝ} (nn : ∀ i, 0≤K i) (reg : ContDiffOn ℝ ∞ P₀ (ball 0 b))
    (size : ∀ i z, z∈ball 0 b → ‖iteratedFDeriv ℝ i P₀ z‖≤K i)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (cap : Y₀⊆ball 0 b) :
    let S := TransverseDomain.supported B mY
    ∃ A : Phys → S →L⋆[ℂ] S →L[ℂ] ℂ,
      (∀ x, ‖x‖<b → ∀ u v, A x u v=∫ y in Y₀, P₀ (x,y) • inner ℂ (E (u.val y)) (E (v.val y))) ∧
      (∀ u v, ContDiffOn ℝ ∞ (fun x => A x u v) (ball 0 b)) ∧
      ∀ i x, ‖x‖<b → ∀ u v, ‖iteratedFDeriv ℝ i (fun y => A y u v) x‖≤K i*(‖u‖*‖v‖) := by
  classical
  intro S
  let I := TransverseDomain.embed E mY
  let χ (x : Phys) := Y₀.indicator (fun y => P₀ (x,y))
  have hm (x : Phys) (hx : ‖x‖<b) : MemLp (χ x) ⊤ volY := by
    have ins (y : Phys) (hy : y∈Y₀) : (x,y)∈ball 0 b := mem_ball_zero_iff.mpr
      (by simpa only [Prod.norm_def,max_lt_iff] using And.intro hx (mem_ball_zero_iff.mp (cap hy)))
    apply memLp_top_of_bound ((aestronglyMeasurable_indicator_iff mY).mpr
      ((reg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn ins).aestronglyMeasurable mY)) (K 0)
    apply ae_of_all
    intro y
    by_cases hy : y∈Y₀
    · simpa only [χ,indicator_of_mem hy,norm_iteratedFDeriv_zero,Function.comp_apply,id_eq] using size 0 (x,y) (ins y hy)
    · simpa [χ,hy] using nn 0
  let op x := if hx : ‖x‖<b then TransverseDomain.observe (ContinuousLinearMap.id ℂ H) (χ x) (hm x hx) else 0
  let A x := (innerSL ℂ).bilinearComp I ((op x).comp I)
  have eq (x : Phys) (hx : ‖x‖<b) (u v : S) :
      A x u v=∫ y in Y₀, P₀ (x,y) • inner ℂ (E (u.val y)) (E (v.val y)) := by
    change inner ℂ (I u) (op x (I v))=_
    rw [L2.inner_def,←integral_indicator mY]
    have expr := TransverseDomain.observe_ae (ContinuousLinearMap.id ℂ H) (χ x) (hm x hx) (I v)
    rw [show op x=TransverseDomain.observe (ContinuousLinearMap.id ℂ H) (χ x) (hm x hx) from dite_eq_left hx]
    apply integral_congr_ae
    filter_upwards [TransverseDomain.embed_ae E mY u,TransverseDomain.embed_ae E mY v,expr] with y eu ev e
    change (I u) y=E (u.val y) at eu
    change (I v) y=E (v.val y) at ev
    rw [e,eu,ev,ContinuousLinearMap.id_apply]
    by_cases hy : y∈Y₀
    · simp only [χ,indicator_of_mem hy,←Complex.coe_smul,inner_smul_right,smul_eq_mul]
    · simp [χ,hy]
  refine ⟨A,eq,?_,?_⟩
  · intro u v
    exact (integrated_scalar_pair_jets E hc P₀ nn reg size mY cap u.val v.val).1.congr (fun x hx => eq x (mem_ball_zero_iff.mp hx) u v)
  · intro i x hx u v
    have near : (fun x => A x u v) =ᶠ[𝓝 x] (fun z => ∫ y in Y₀, P₀ (z,y) • inner ℂ (E (u.val y)) (E (v.val y))) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with w hw
      exact eq w (mem_ball_zero_iff.mp hw) u v
    rw [(near.iteratedFDeriv ℝ i).eq_of_nhds]
    exact (integrated_scalar_pair_jets E hc P₀ nn reg size mY cap u.val v.val).2 i x hx

end ThermalCrystals.Ground.ColumnEngine
