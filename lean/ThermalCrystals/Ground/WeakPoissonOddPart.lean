module

public import ThermalCrystals.Ground.WeakPoissonProducts
public import ThermalCrystals.Ground.CornerWeakPoisson
public import ThermalCrystals.Ground.AxisBootstrapNeighborhood

/-! # The odd part in the second variable

The odd part `f⁻(X, y) = (f(X, y) - f(X, -y)) / 2` of a function on the chart. Taking odd parts
commutes with the weak Poisson equation, and the odd part of a product with a differentiable
function of `y` gains one order in the radius.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Asymptotics
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open AxisBootstrap Interacting Transport

variable {d : ℕ}

/-- The odd part in the second variable. -/
def oddPart (f : Chart d → ℂ) (z : Chart d) : ℂ := (f z - f (z.1, -z.2)) / 2

theorem oddPart_add (f g : Chart d → ℂ) :
    oddPart (fun z => f z + g z) = fun z => oddPart f z + oddPart g z := by
  funext z
  simp only [oddPart]
  ring

theorem oddPart_sum {I : Type*} [Fintype I] (f : I → Chart d → ℂ) :
    oddPart (fun z => ∑ i, f i z) = fun z => ∑ i, oddPart (f i) z := by
  funext z
  simp only [oddPart, ← Finset.sum_sub_distrib, Finset.sum_div]

/-- The reflection `(X, y) ↦ (X, -y)`. -/
private def reflection (d : ℕ) : Chart d ≃ₜ Chart d :=
  (Homeomorph.refl _).prodCongr (Homeomorph.neg _)

private theorem reflection_preserving : MeasurePreserving (reflection d) volume volume :=
  (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

private theorem reflection_ball (T : ℝ) : reflection d ⁻¹' ball 0 T = ball 0 T := by
  ext z
  simp [reflection, Prod.norm_def]

private theorem integral_reflection (T : ℝ) (f : Chart d → ℂ) :
    ∫ z in ball (0 : Chart d) T, f (z.1, -z.2) = ∫ z in ball (0 : Chart d) T, f z := by
  have e := reflection_preserving.setIntegral_preimage_emb
    (reflection d).measurableEmbedding f (ball 0 T)
  rwa [reflection_ball] at e

theorem integrableOn_reflection {T : ℝ} {f : Chart d → ℂ} (h : IntegrableOn f (ball 0 T)) :
    IntegrableOn (fun z : Chart d => f (z.1, -z.2)) (ball 0 T) := by
  have e := (reflection_preserving.integrableOn_comp_preimage
    (reflection d).measurableEmbedding).mpr h
  rwa [reflection_ball] at e

theorem ae_reflection {T : ℝ} {p : Chart d → Prop}
    (h : ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), p z) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) T), p (z.1, -z.2) := by
  have e := (reflection_preserving.restrict_preimage_emb
    (reflection d).measurableEmbedding (ball 0 T)).quasiMeasurePreserving.ae h
  rwa [reflection_ball] at e

private theorem laplacian_reflection {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Chart d) :
    laplacian (fun z => φ (z.1, -z.2)) z = laplacian φ (z.1, -z.2) := by
  have h : ContDiff ℝ ∞ fun z : Chart d => φ (z.1, -z.2) :=
    hφ.comp (contDiff_fst.prodMk contDiff_snd.neg)
  rw [laplacian_eq_slices h, laplacian_eq_slices hφ]
  exact congrArg _ (coordinateLaplacian_comp_neg
    (hφ.comp (contDiff_const.prodMk contDiff_id)) z.2)

private theorem weakPoisson_reflection {T : ℝ} {u f : Chart d → ℂ}
    (h : WeakPoissonOn (ball 0 T) u f) :
    WeakPoissonOn (ball 0 T) (fun z => u (z.1, -z.2)) (fun z => f (z.1, -z.2)) := by
  intro φ hφ hc hs
  have e := h (fun z => φ (z.1, -z.2)) (hφ.comp (contDiff_fst.prodMk contDiff_snd.neg))
    (hc.comp_homeomorph (reflection d)) (by
      rw [show (fun z : Chart d => φ (z.1, -z.2)) = φ ∘ reflection d from rfl,
        tsupport_comp_eq_preimage, ← reflection_ball T]
      exact preimage_mono hs)
  simp only [laplacian_reflection hφ] at e
  rw [← integral_reflection, ← integral_reflection T fun z => φ z • f (z.1, -z.2)]
  simpa only [neg_neg] using e

theorem integrableOn_oddPart {T : ℝ} {f : Chart d → ℂ} (h : IntegrableOn f (ball 0 T)) :
    IntegrableOn (oddPart f) (ball 0 T) :=
  (h.sub (integrableOn_reflection h)).div_const 2

/-- The odd part of a solution solves the equation with the odd part of the source. -/
theorem weakPoisson_oddPart {T : ℝ} {u f : Chart d → ℂ} (cu : Continuous u)
    (hf : IntegrableOn f (ball 0 T)) (h : WeakPoissonOn (ball 0 T) u f) :
    WeakPoissonOn (ball 0 T) (oddPart u) (oddPart f) := by
  have cr : Continuous fun z : Chart d => u (z.1, -z.2) :=
    cu.comp (continuous_fst.prodMk continuous_snd.neg)
  have e := corner_weakPoisson_sub isOpen_ball h (weakPoisson_reflection h)
    (cu.locallyIntegrable.locallyIntegrableOn _) (cr.locallyIntegrable.locallyIntegrableOn _)
    hf.locallyIntegrableOn (integrableOn_reflection hf).locallyIntegrableOn
  intro φ hφ hc hs
  have half (a : ℝ) (w : ℂ) : a • (w / 2) = (1 / 2 : ℝ) • a • w := by
    simp only [Complex.real_smul]
    push_cast
    ring
  simp only [oddPart, half, integral_smul]
  rw [e φ hφ hc hs, smul_comm]

section Orders

theorem radius_reflection (z : Chart d) : radius (z.1, -z.2) = radius z := by
  simp only [radius, norm_neg]

theorem radius_continuous : Continuous (radius : Chart d → ℝ) := by
  unfold radius
  fun_prop

theorem radius_zero : radius (0 : Chart d) = 0 := by simp [radius]

private theorem reflection_tendsto :
    Tendsto (fun z : Chart d => (z.1, -z.2)) (𝓝 0) (𝓝 0) :=
  (continuous_fst.prodMk continuous_snd.neg).tendsto' _ _ (by simp)

private theorem snd_isBigO : (fun z : Chart d => ‖z.2‖) =O[𝓝 0] fun z => radius z :=
  IsBigO.of_bound 1 (Eventually.of_forall fun z => by
    rw [norm_norm, one_mul, Real.norm_of_nonneg (radius_nonneg z)]
    exact (norm_snd_le z).trans (norm_le_radius z))

private theorem radius_mul_rpow {p : ℝ} (hp : 0 ≤ p) (z : Chart d) :
    radius z * radius z ^ p = radius z ^ (p + 1) := by
  rw [Real.rpow_add_one' (radius_nonneg z) (by linarith), mul_comm]

/-- The odd part of a product of a differentiable function of `y` and a function `w` with
`w = o(T^p)` and `w⁻ = o(T^(p+1))`. -/
theorem oddPart_mul_isLittleO {C : Phys → ℂ} (hC : DifferentiableAt ℝ C 0) {w : Chart d → ℂ}
    {p : ℝ} (hp : 0 ≤ p) (hw : w =o[𝓝 0] fun z => radius z ^ p)
    (hw' : oddPart w =o[𝓝 0] fun z => radius z ^ (p + 1)) :
    oddPart (fun z => C z.2 * w z) =o[𝓝 0] fun z => radius z ^ (p + 1) := by
  have t : Tendsto (fun z : Chart d => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  have t' : Tendsto (fun z : Chart d => -z.2) (𝓝 0) (𝓝 0) :=
    (continuous_snd.neg).tendsto' _ _ (by simp)
  have b : (fun z : Chart d => C z.2) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (hC.continuousAt.tendsto.comp t).isBigO_one ℝ
  have l : (fun z : Chart d => (C z.2 - C (-z.2)) / 2) =O[𝓝 0] fun z => radius z := by
    have h₁ : (fun z : Chart d => C z.2 - C 0) =O[𝓝 0] fun z => ‖z.2‖ := by
      simpa [Function.comp_def] using (hC.isBigO_sub.comp_tendsto t).norm_right
    have h₂ : (fun z : Chart d => C (-z.2) - C 0) =O[𝓝 0] fun z => ‖z.2‖ := by
      simpa [Function.comp_def] using (hC.isBigO_sub.comp_tendsto t').norm_right
    have h := ((h₁.sub h₂).const_mul_left (2⁻¹ : ℂ)).trans snd_isBigO
    refine h.congr_left fun z => ?_
    ring
  have r : (fun z : Chart d => w (z.1, -z.2)) =o[𝓝 0] fun z => radius z ^ p := by
    simpa only [Function.comp_def, radius_reflection] using hw.comp_tendsto reflection_tendsto
  have s := ((b.mul_isLittleO hw').congr_right fun z => one_mul _).add
    ((l.mul_isLittleO r).congr_right (radius_mul_rpow hp))
  refine s.congr_left fun z => ?_
  simp only [oddPart]
  ring

end Orders

end ThermalCrystals.Ground
