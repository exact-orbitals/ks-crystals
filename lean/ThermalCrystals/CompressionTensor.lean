import ThermalCrystals.ProductHilbertBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Compression
open ProductHilbertBasis

variable {X X' Y : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
variable {μ : Measure X} {μ' : Measure X'} (ν : Measure Y)
  [SigmaFinite μ] [SigmaFinite μ'] [SigmaFinite ν]

/-- Data of an almost-everywhere embedding of `(X, μ)` onto the region `U` of `(X', μ')`. -/
structure AeEmbedding (μ : Measure X) (μ' : Measure X') where
  τ : X → X'
  σ : X' → X
  measurable_τ : Measurable τ
  measurable_σ : Measurable σ
  U : Set X'
  measurableSet_U : MeasurableSet U
  map_eq : Measure.map τ μ = μ'.restrict U
  left_inv : ∀ᵐ x ∂μ, σ (τ x) = x

private lemma AeEmbedding.measurePreserving_σ (e : AeEmbedding μ μ') :
    MeasurePreserving e.σ (μ'.restrict e.U) μ where
  measurable := e.measurable_σ
  map_eq := by
    calc
      Measure.map e.σ (μ'.restrict e.U) = Measure.map e.σ (Measure.map e.τ μ) := by rw [e.map_eq]
      _ = Measure.map (e.σ ∘ e.τ) μ := Measure.map_map e.measurable_σ e.measurable_τ
      _ = Measure.map id μ := Measure.map_congr e.left_inv
      _ = μ := Measure.map_id

private lemma AeEmbedding.indicator_comp_ae_eq (e : AeEmbedding μ μ')
    {f g : X → ℂ} (h : f =ᵐ[μ] g) :
    e.U.indicator (fun x' => f (e.σ x')) =ᵐ[μ']
      e.U.indicator (fun x' => g (e.σ x')) :=
  (ae_eq_restrict_iff_indicator_ae_eq e.measurableSet_U).mp
    (e.measurePreserving_σ.quasiMeasurePreserving.ae_eq_comp h)

private lemma AeEmbedding.extendMemLp (e : AeEmbedding μ μ') (f : Lp ℂ 2 μ) :
    MemLp (e.U.indicator (fun x' => f (e.σ x'))) 2 μ' := by
  apply (memLp_indicator_iff_restrict e.measurableSet_U.nullMeasurableSet).mpr
  simpa only [Function.comp_def] using
    (Lp.memLp f).comp_measurePreserving e.measurePreserving_σ

/-- Transport along the embedding, extended by zero off `U`. -/
def AeEmbedding.extend (e : AeEmbedding μ μ') : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ' where
  toLinearMap :=
    { toFun := fun f => (e.extendMemLp f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(e.extendMemLp (f + g)).coeFn_toLp,
          Lp.coeFn_add ((e.extendMemLp f).toLp _) ((e.extendMemLp g).toLp _),
          (e.extendMemLp f).coeFn_toLp, (e.extendMemLp g).coeFn_toLp,
          e.indicator_comp_ae_eq (Lp.coeFn_add f g)] with x hsum hadd hf hg hcomp
        rw [hsum, hadd]
        change _ = (e.extendMemLp f).toLp _ x + (e.extendMemLp g).toLp _ x
        rw [hf, hg]
        simpa only [Function.comp_def, Pi.add_apply, Set.indicator_add] using hcomp
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(e.extendMemLp (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((e.extendMemLp f).toLp _), (e.extendMemLp f).coeFn_toLp,
          e.indicator_comp_ae_eq (Lp.coeFn_smul c f)] with x hsmul hcf hf hcomp
        rw [hsmul]
        change _ = (c • (e.extendMemLp f).toLp _) x
        rw [hcf]
        change _ = c • (e.extendMemLp f).toLp _ x
        rw [hf]
        simpa only [Function.comp_def, Pi.smul_apply, Set.indicator_const_smul] using hcomp }
  norm_map' f := by
    change ‖(e.extendMemLp f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict e.measurableSet_U.nullMeasurableSet]
    simpa only [Function.comp_def, Lp.norm_def] using
      congrArg ENNReal.toReal
        (eLpNorm_comp_measurePreserving (Lp.memLp f).aestronglyMeasurable e.measurePreserving_σ)

theorem AeEmbedding.extend_ae (e : AeEmbedding μ μ') (f : Lp ℂ 2 μ) :
    ⇑(e.extend f) =ᵐ[μ'] e.U.indicator (fun x' => f (e.σ x')) :=
  (e.extendMemLp f).coeFn_toLp

theorem inner_prodLp (f f' : Lp ℂ 2 μ) (g g' : Lp ℂ 2 ν) :
    inner ℂ (prodLp f g) (prodLp f' g') = inner ℂ f f' * inner ℂ g g' := by
  rw [L2.inner_def]
  calc
    (∫ z, inner ℂ (prodLp f g z) (prodLp f' g' z) ∂μ.prod ν) =
        ∫ z, (inner ℂ (f z.1) (f' z.1)) * (inner ℂ (g z.2) (g' z.2)) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [prodLp_ae f g, prodLp_ae f' g'] with z h₁ h₂
      rw [h₁, h₂]
      simp only [RCLike.inner_apply, map_mul]
      ring
    _ = (∫ x, inner ℂ (f x) (f' x) ∂μ) * ∫ y, inner ℂ (g y) (g' y) ∂ν :=
      integral_prod_mul (μ := μ) (ν := ν)
        (fun x => inner ℂ (f x) (f' x)) (fun y => inner ℂ (g y) (g' y))
    _ = inner ℂ f f' * inner ℂ g g' := by rw [← L2.inner_def, ← L2.inner_def]

end ThermalCrystals.Compression
