import ThermalCrystals.Ground.LiftSecondTagForm
import Mathlib.MeasureTheory.Function.Holder

/-! # The varying second-tag form on the full mixed graph -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {m : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise application of a bounded measurable family of form operators on the
second-tag variable. The spectator Hilbert space is the form domain. -/
def secondTagFormAction (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m))) :
    Column m F →L[ℝ] Column m F :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).holderL volume ∞ 2 2 B

omit [CompleteSpace F] in
theorem secondTagFormAction_ae (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m))) (v : Column m F) :
    ⇑(secondTagFormAction B v) =ᵐ[volume] fun y => B y (v y) :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).coeFn_holder (r := 2) B v

private theorem secondTagFormAction_diagonal (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    {a b : ℝ} (bounds : ∀ᵐ y ∂volume, ∀ z : F,
      a*‖z‖^2 ≤ inner ℝ (B y z) z ∧ inner ℝ (B y z) z ≤ b*‖z‖^2) (v : Column m F) :
    a*‖v‖^2 ≤ inner ℝ (secondTagFormAction B v) v ∧
      inner ℝ (secondTagFormAction B v) v ≤ b*‖v‖^2 := by
  let w := secondTagFormAction B v
  have h := L2.integrable_inner (𝕜 := ℝ) v v
  have k := L2.integrable_inner (𝕜 := ℝ) w v
  rw [← real_inner_self_eq_norm_sq (x := v)]
  simp only [L2.inner_def,←integral_const_mul]
  constructor
  · apply integral_mono_ae (h.const_mul a) k
    filter_upwards [bounds,secondTagFormAction_ae B v] with y hb hw
    simpa only [w,hw,real_inner_self_eq_norm_sq] using (hb (v y)).1
  · apply integral_mono_ae k (h.const_mul b)
    filter_upwards [bounds,secondTagFormAction_ae B v] with y hb hw
    simpa only [w,hw,real_inner_self_eq_norm_sq] using (hb (v y)).2

/-- The form at X=0 retains the full dependence on y. Its kinetic part is the
actual y-gradient of the physical value of the section. -/
def secondTagVaryingPair (I : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (u θ : energyGraph m I) : ℝ :=
  inner ℝ (secondTagFormAction B (energyTransverse I u)) (energyTransverse I θ) +
    (1/2:ℝ)*∑ j, inner ℝ (energyGradient I j u) (energyGradient I j θ)

theorem secondTagVaryingPair_symm (I : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (sym : ∀ᵐ y ∂volume, (B y).toLinearMap.IsSymmetric) (u θ : energyGraph m I) :
    secondTagVaryingPair I B u θ = secondTagVaryingPair I B θ u := by
  unfold secondTagVaryingPair
  congr 1
  · simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sym,secondTagFormAction_ae B (energyTransverse I u),secondTagFormAction_ae B (energyTransverse I θ)] with y h hu hθ
    rw [hu,hθ,h.apply_clm,real_inner_comm]
  · congr 1
    exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _

/-- The variable second-tag energy is equivalent to the complete reference graph
with the same constants at every point of the chart. -/
theorem secondTagVaryingPair_compare (I : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    {a b : ℝ} (ha : a≤1) (hb : 1≤b) (bounds : ∀ᵐ y ∂volume, ∀ z : F,
      a*‖z‖^2 ≤ inner ℝ (B y z) z ∧ inner ℝ (B y z) z ≤ b*‖z‖^2) (v : energyGraph m I) :
    a*‖v‖^2 ≤ secondTagVaryingPair I B v v ∧ secondTagVaryingPair I B v v ≤ b*‖v‖^2 := by
  have e := energy_inner I v v
  simp only [real_inner_self_eq_norm_sq] at e
  unfold secondTagVaryingPair
  simp only [real_inner_self_eq_norm_sq]
  rw [e]
  have h := secondTagFormAction_diagonal B bounds (energyTransverse I v)
  have p : 0≤(1/2:ℝ)*∑ j, ‖energyGradient I j v‖^2 := by positivity
  constructor
  · nlinarith only [h.1,mul_nonneg (sub_nonneg.mpr ha) p]
  · nlinarith only [h.2,mul_nonneg (sub_nonneg.mpr hb) p]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [CompleteSpace H] in
private theorem secondTagFormAction_ims (I : F →L[ℝ] H) (A : F →L[ℝ] F) (E : H →L[ℝ] V)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (ims : ∀ᵐ y ∂volume, ∀ z : F,
      inner ℝ (B y (A z)) (A z) ≤ inner ℝ (B y z) (A (A z)) + ‖E (I z)‖^2) (u : Column m F) :
    let v := A.compLpL 2 volume u
    inner ℝ (secondTagFormAction B v) v ≤ inner ℝ (secondTagFormAction B u) (A.compLpL 2 volume v) +
      ‖E.compLpL 2 volume (I.compLpL 2 volume u)‖^2 := by
  intro v
  let w := A.compLpL 2 volume v
  let e := E.compLpL 2 volume (I.compLpL 2 volume u)
  change _ ≤ inner ℝ (secondTagFormAction B u) w + ‖e‖^2
  rw [← real_inner_self_eq_norm_sq (x := e)]
  simp only [L2.inner_def]
  have h := L2.integrable_inner (𝕜 := ℝ) (secondTagFormAction B u) w
  have he := L2.integrable_inner (𝕜 := ℝ) e e
  rw [←integral_add h he]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (secondTagFormAction B v) v) (h.add he)
  filter_upwards [ims,secondTagFormAction_ae B v,secondTagFormAction_ae B u,A.coeFn_compLpL u,
    A.coeFn_compLpL v,E.coeFn_compLpL (I.compLpL 2 volume u),I.coeFn_compLpL u] with y hy h1 h2 h3 h4 h5 h6
  change v y=A (u y) at h3
  change w y=A (v y) at h4
  change e y=E ((I.compLpL 2 volume u) y) at h5
  simp only [Pi.add_apply,h1,h2,h4,h3,h5,h6,real_inner_self_eq_norm_sq]
  exact hy (u y)

/-- The actual fibrewise IMS cost controls the comparison with the squared mask
in the varying energy. The orthogonal y-gradients have exact equality. -/
theorem secondTagVaryingPair_mask (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] V)
    (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (ims : ∀ᵐ y ∂volume, ∀ z : F,
      inner ℝ (B y (A z)) (A z) ≤ inner ℝ (B y z) (A (A z)) + ‖E (I z)‖^2) (w : energyGraph m I) :
    let T := transverseMask I A K compat
    secondTagVaryingPair I B (T w) (T w) ≤ secondTagVaryingPair I B w (T (T w)) +
      ‖E.compLpL 2 volume (energyValue I w)‖^2 := by
  intro T
  simp only [T,secondTagVaryingPair,transverseMask_transverse,transverseMask_gradient]
  have kin j := symmetric_column_pair K sym (energyGradient I j w) (K.compLpL 2 volume (energyGradient I j w))
  simp only [kin]
  have h := secondTagFormAction_ims I A E B ims (energyTransverse I w)
  change _ ≤ _ + ‖E.compLpL 2 volume (energyValue I w)‖^2 at h
  linarith only [h]

end ThermalCrystals.Ground.LiftRegularity
