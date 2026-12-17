import ThermalCrystals.QuotientHarmonicDecayUnit
import ThermalCrystals.QuotientHarmonicDecayTransport

/-! Scale-uniform oscillation decay for the gradient of a weak harmonic potential on
concentric physical balls. All norms below use ordinary three-dimensional volume. -/
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.HarmonicDecay
open CoulombSystems

theorem harmonic_component_decay : ∃ C > (0:ℝ), ∀ {f : Phys → ℝ} {c : Phys} {R θ : ℝ},
    0 < R → 0 < θ → θ ≤ 1/4 →
    MemLp f 2 (volume.restrict (ball c R)) → harmonicOnBall f c R → ∀ m : ℝ,
    lpNorm (fun x => f x - ⨍ y in ball c (R*θ), f y) 2 (volume.restrict (ball c (R*θ))) ≤
    C*θ^2*lpNorm (fun x => f x-m) 2 (volume.restrict (ball c R)) := by
  obtain ⟨C,hC,h⟩ := unit_harmonic_decay
  exact ⟨C,hC,fun hR hθ ht hf hh m => scale_component_decay h hR hθ ht hf hh m⟩

private theorem vector_mem {μ : Measure Phys} {H : Phys → Phys} (h : ∀ i, MemLp (fun x => H x i) 2 μ) :
    MemLp H 2 μ := by
  have he : H = Interior.derivativeField (fun i x => H x i) := by
    funext x; ext i; exact (Interior.field_coord (fun i y => H y i) x i).symm
  rw [he]
  apply memLp_finsetSum Finset.univ
  intro i _
  exact (h i).continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1:ℝ) : Phys))

private theorem proj_average {H : Phys → Phys} {c : Phys} {s : ℝ} (h : IntegrableOn H (ball c s) volume) (i : Fin 3) :
    (⨍ x in ball c s, H x) i = ⨍ x in ball c s, H x i := by
  let P := (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)
  rw [setAverage_eq,setAverage_eq]
  change P ((volume.real (ball c s))⁻¹ • ∫ x in ball c s, H x) = (volume.real (ball c s))⁻¹ • ∫ x in ball c s, P (H x)
  rw [map_smul,P.integral_comp_comm h]

/-- For arbitrary parent-ball reference vector, the unnormalized L² gradient
oscillation decays by θ². The constant is independent of the center, both radii,
and the weak harmonic potential. -/
theorem harmonic_gradient_decay : ∃ C > (0:ℝ), ∀ {c : Phys} {R θ : ℝ},
    0 < R → 0 < θ → θ ≤ 1/4 → ∀ {u : Phys → ℝ} {H : Phys → Phys},
    (∀ i, HasWeakPartialOn u (fun x => H x i) (ball c R) i) →
    (∀ φ ∈ testFns (ball c R), (∫ x, ⟪gradient φ x,H x⟫_ℝ) = 0) → ∀ m : Phys,
    lpNorm (fun x => H x - ⨍ y in ball c (R*θ), H y) 2 (volume.restrict (ball c (R*θ))) ≤
    C*θ^2*lpNorm (fun x => H x-m) 2 (volume.restrict (ball c R)) := by
  obtain ⟨C,hC,hc⟩ := harmonic_component_decay
  refine ⟨3*C,by positivity,?_⟩
  intro c R θ hR hθ ht u H h hh m
  let B := ball c (R*θ)
  let μ := (volume : Measure Phys).restrict B
  let ν := (volume : Measure Phys).restrict (ball c R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : μ ≤ ν := Measure.restrict_mono (ball_subset_ball (by nlinarith [mul_le_mul_of_nonneg_left ht hR.le])) le_rfl
  have hH : MemLp H 2 ν := vector_mem fun i => (h i).2.1
  have hb := (hH.mono_measure hi).integrable (by norm_num)
  let M := ⨍ x in B, H x
  let D (i : Fin 3) (x : Phys) := H x i - M i
  have hD i : MemLp (D i) 2 μ := ((h i).2.1.mono_measure hi).sub (memLp_const _)
  have he : (fun x => H x - M) = Interior.derivativeField D := by
    funext x; ext i; exact (Interior.field_coord D x i).symm
  have hcenter := hH.sub (memLp_const (μ := ν) m)
  have hharm (i : Fin 3) : harmonicOnBall (fun x => H x i) c R :=
    fun _ hφ => InteriorOscillation.comparison_derivative_harmonic isOpen_ball h hh i hφ
  have hcoord i : lpNorm (fun x => H x i - m i) 2 ν ≤ lpNorm (fun x => H x-m) 2 ν := by
    have hp : MemLp (fun x => H x i - m i) 2 ν := (h i).2.1.sub (memLp_const _)
    rw [←toReal_eLpNorm,←toReal_eLpNorm]
    exact ENNReal.toReal_mono hcenter.eLpNorm_ne_top (eLpNorm_mono_ae hp.aestronglyMeasurable
      (ae_of_all _ fun x => PiLp.norm_apply_le (H x-m) i))
  have hbound (i : Fin 3) : lpNorm (D i) 2 μ ≤ C*θ^2*lpNorm (fun x => H x-m) 2 ν := by
    have hav : M i = ⨍ x in B, H x i := proj_average hb i
    dsimp only [D]; rw [hav]
    exact (hc hR hθ ht (h i).2.1 (hharm i) (m i)).trans (mul_le_mul_of_nonneg_left (hcoord i) (by positivity))
  change lpNorm (fun x => H x-M) 2 μ ≤ _
  rw [he]
  refine (field_norm_le hD).trans ((Finset.sum_le_sum (s := Finset.univ) fun i _ => hbound i).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end ThermalCrystals.HarmonicDecay
