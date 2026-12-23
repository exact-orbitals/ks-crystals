module

public import ThermalCrystals.Ground.TwoHoleExteriorMultiplier

/-! # Differentiation of compact-exterior multipliers in matrix elements -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ComplexConjugate Topology ContDiff
namespace ThermalCrystals.Ground
open Interacting

/-- The exterior symbol extended by zero to the full spectator index space. -/
private noncomputable def exteriorEval {n : ℕ} {X Y : Cell} {δ : ℝ}
    (f : C(twoHoleExteriorSet n X Y δ,ℝ)) (p : TwoColumnIndex n) : ℝ := by
  classical
  exact if h : p.2.2.2 ∈ twoHoleExteriorSet n X Y δ then f ⟨p.2.2.2,h⟩ else 0

private theorem exteriorEval_measurable {n : ℕ} {X Y : Cell} {δ : ℝ} (f : C(twoHoleExteriorSet n X Y δ,ℝ)) :
    Measurable (exteriorEval f) := by
  classical
  exact (f.continuous.measurable.dite (g := fun _ => 0) measurable_const
    (isClosed_twoHoleExteriorSet n X Y δ).measurableSet).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

private theorem exteriorEval_bound {n : ℕ} {X Y : Cell} {δ : ℝ} (f : C(twoHoleExteriorSet n X Y δ,ℝ)) (p : TwoColumnIndex n) :
    ‖exteriorEval f p‖ ≤ ‖f‖ := by
  unfold exteriorEval
  split
  · exact f.norm_coe_le_norm _
  · simp

private theorem exists_exteriorPairing {S : Lattice} {n : ℕ} (X Y : Cell) (δ : ℝ) (u v : ColumnSpace' S n) :
    ∃ L : C(twoHoleExteriorSet n X Y δ,ℝ) →L[ℝ] ℂ, ∀ f,
      Integrable (fun p : TwoColumnIndex n => (exteriorEval f p:ℂ)*(conj (u p)*v p)) (twoTagColumnMeasure S n) ∧ L f =
      ∫ p : TwoColumnIndex n, (exteriorEval f p:ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n := by
  classical
  let K := twoHoleExteriorSet n X Y δ
  let μ := twoTagColumnMeasure S n
  let w (p : TwoColumnIndex n) := conj (u p)*v p
  have sq (h : ColumnSpace' S n) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).mp (Lp.memLp h)
  have iw : Integrable w μ := by
    simpa only [Complex.ofReal_one,one_mul] using columnPair_integrable (fun _ => 1) measurable_const u v
      (by simpa only [one_mul] using sq u) (by simpa only [one_mul] using sq v)
  let P (f : C(K,ℝ)) (p : TwoColumnIndex n) := (exteriorEval f p:ℂ)*w p
  have major (f : C(K,ℝ)) (p : TwoColumnIndex n) : ‖P f p‖ ≤ ‖w p‖*‖f‖ := by
    change ‖(_ : ℂ)*_‖ ≤ _
    rw [norm_mul,Complex.norm_real,mul_comm]
    exact mul_le_mul_of_nonneg_left (exteriorEval_bound f p) (norm_nonneg _)
  have iP (f : C(K,ℝ)) : Integrable (P f) μ :=
    (iw.norm.mul_const ‖f‖).mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable (exteriorEval_measurable f).aestronglyMeasurable).mul iw.aestronglyMeasurable) (ae_of_all _ (major f))
  let A : C(K,ℝ) →ₗ[ℝ] ℂ := {
    toFun := fun f => ∫ p, P f p ∂μ
    map_add' := fun f g => by
      rw [←integral_add (iP f) (iP g)]
      apply integral_congr_ae
      filter_upwards with p
      by_cases h : p.2.2.2 ∈ K <;> simp [P,exteriorEval,show K = twoHoleExteriorSet n X Y δ from rfl] at h ⊢ <;> simp [h,add_mul]
    map_smul' := fun r f => by
      change (∫ p, P (r • f) p ∂μ) = r • ∫ p, P f p ∂μ
      rw [←integral_smul]
      apply integral_congr_ae
      filter_upwards with p
      by_cases h : p.2.2.2 ∈ K
      · change p.2.2.2 ∈ twoHoleExteriorSet n X Y δ at h
        simp [P,exteriorEval,h, Complex.real_smul,mul_assoc]
      · change p.2.2.2 ∉ twoHoleExteriorSet n X Y δ at h
        simp [P,exteriorEval,h] }
  refine ⟨A.mkContinuous (∫ p, ‖w p‖ ∂μ) (fun f => ?_),fun f => ⟨iP f,rfl⟩⟩
  change ‖∫ p, P f p ∂μ‖ ≤ _
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (iw.norm.mul_const _) (ae_of_all _ (major f))

/-- Differentiation through the exterior multiplier pairing. All derivative directions are
arbitrary joint chart directions, with the pointwise multiplier evaluated before the
column integral. -/
theorem twoHole_integral_multiplier_derivative {S : Lattice} {n : ℕ} {X Y : Cell} {δ : ℝ}
    {u v : ColumnSpace' S n} (hv : TwoHoleFormDomain X Y δ v)
    {F : Phys × Phys → C(twoHoleExteriorSet n X Y δ,ℝ)} {U : Set (Phys × Phys)}
    (ho : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (V : Phys × Phys → SectorConfig n → ℝ)
    (eq : ∀ z ∈ U, ∀ q : twoHoleExteriorSet n X Y δ, F z q=V z q.val)
    {z : Phys × Phys} (hz : z ∈ U) (d : ℕ) (t : Fin d → Phys × Phys) :
    Integrable (fun p : TwoColumnIndex n => ((iteratedFDeriv ℝ d (fun a => V a p.2.2.2) z t:ℝ):ℂ)*(conj (u p)*v p)) (twoTagColumnMeasure S n) ∧
    iteratedFDeriv ℝ d (fun a => ∫ p : TwoColumnIndex n, ((V a p.2.2.2:ℝ):ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n) z t =
      ∫ p : TwoColumnIndex n, ((iteratedFDeriv ℝ d (fun a => V a p.2.2.2) z t:ℝ):ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n := by
  classical
  let K := twoHoleExteriorSet n X Y δ
  obtain ⟨L,hL⟩ := exists_exteriorPairing X Y δ u v
  have localEq : (fun a => ∫ p : TwoColumnIndex n, ((V a p.2.2.2:ℝ):ℂ)*(conj (u p)*v p) ∂twoTagColumnMeasure S n) =ᶠ[𝓝 z] L ∘ F := by
    filter_upwards [ho.mem_nhds hz] with a ha
    rw [Function.comp_apply,(hL _).2]
    apply integral_congr_ae
    filter_upwards [hv.exterior] with p he
    by_cases h : p.2.2.2 ∈ K
    · change p.2.2.2 ∈ twoHoleExteriorSet n X Y δ at h
      simp only [exteriorEval,h,↓reduceDIte,eq a ha]
    · have zero := he h
      simp [zero]
  have smooth := hF.contDiffAt (ho.mem_nhds hz)
  have ae : (fun p : TwoColumnIndex n => (exteriorEval (iteratedFDeriv ℝ d F z t) p:ℂ)*(conj (u p)*v p)) =ᵐ[twoTagColumnMeasure S n]
      fun p => ((iteratedFDeriv ℝ d (fun a => V a p.2.2.2) z t:ℝ):ℂ)*(conj (u p)*v p) := by
    filter_upwards [hv.exterior] with p he
    by_cases h : p.2.2.2 ∈ K
    · let q : K := ⟨p.2.2.2,h⟩
      let ev : C(K,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
      have e : ev ∘ F =ᶠ[𝓝 z] fun a => V a p.2.2.2 := by
        filter_upwards [ho.mem_nhds hz] with a ha using eq a ha q
      have derivative := (e.iteratedFDeriv ℝ d).eq_of_nhds
      rw [ev.iteratedFDeriv_comp_left smooth (by simp)] at derivative
      have val := congrArg (fun A : (Phys × Phys) [×d]→L[ℝ] ℝ => A t) derivative
      change (iteratedFDeriv ℝ d F z t) q = _ at val
      change p.2.2.2 ∈ twoHoleExteriorSet n X Y δ at h
      simp only [exteriorEval,h,↓reduceDIte]
      rw [show (iteratedFDeriv ℝ d F z t) ⟨p.2.2.2,h⟩ = _ from val]
    · simp [he h]
  refine ⟨(hL _).1.congr ae,?_⟩
  rw [(localEq.iteratedFDeriv ℝ d).eq_of_nhds, L.iteratedFDeriv_comp_left smooth (by simp)]
  change L (iteratedFDeriv ℝ d F z t) = _
  rw [(hL _).2]
  exact integral_congr_ae ae

end ThermalCrystals.Ground
