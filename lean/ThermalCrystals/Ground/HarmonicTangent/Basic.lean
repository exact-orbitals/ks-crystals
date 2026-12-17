import ThermalCrystals.Ground.HarmonicGrowthVector
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology
open scoped Laplacian ContDiff Convolution InnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsTest (φ : Space → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

structure Mollifier where
  profile : Space → ℝ
  smooth : ContDiff ℝ ∞ profile
  compact : HasCompactSupport profile
  nonneg : ∀ x, 0 ≤ profile x
  radial : ∀ x y, ‖x‖ = ‖y‖ → profile x = profile y
  mass : ∫ x, profile x = 1

def Mollifier.scaled (θ : Mollifier) (δ : ℝ) (x : Space) : ℝ :=
  (δ⁻¹) ^ 3 * θ.profile (δ⁻¹ • x)

def Mollifier.scale (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) : Mollifier where
  profile := θ.scaled δ
  smooth := by
    exact contDiff_const.mul (θ.smooth.comp (contDiff_const_smul δ⁻¹))
  compact := by
    have hc := θ.compact.comp_homeomorph (Homeomorph.smulOfNeZero δ⁻¹ (inv_ne_zero hδ.ne'))
    change HasCompactSupport ((fun _ : Space => (δ⁻¹) ^ 3) * fun x => θ.profile (δ⁻¹ • x))
    have hc' : HasCompactSupport ((fun _ : Space => (δ⁻¹) ^ 3) •
        fun x => θ.profile (δ⁻¹ • x)) := hc.smul_left
    simpa only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Function.comp_def] using hc'
  nonneg := by
    intro x
    exact mul_nonneg (by positivity) (θ.nonneg _)
  radial := by
    intro x y hxy
    apply congrArg (((δ⁻¹) ^ 3) * ·) 
    apply θ.radial
    rw [norm_smul, norm_smul, hxy]
  mass := by
    dsimp [Mollifier.scaled]
    rw [integral_const_mul, MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg volume θ.profile hδ.le]
    simp [θ.mass, Module.finrank_self, hδ.ne']

def pairForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Space → H) (φ h : Space → ℂ) : ℂ :=
  ⟪(∫ x, h x • F x), (∫ x, φ x • F x)⟫_ℂ

structure IsTangentForm (Λ : (Space → ℂ) → (Space → ℂ) → ℂ) : Prop where
  add_left : ∀ φ ψ h, IsTest φ → IsTest ψ → IsTest h → Λ (φ + ψ) h = Λ φ h + Λ ψ h
  smul_left : ∀ (c : ℂ) φ h, IsTest φ → IsTest h → Λ (c • φ) h = c * Λ φ h
  herm : ∀ φ h, IsTest φ → IsTest h → Λ h φ = starRingEnd ℂ (Λ φ h)
  pos : ∀ φ, IsTest φ → (Λ φ φ).im = 0 ∧ 0 ≤ (Λ φ φ).re
  bound : ∀ R : ℝ, ∃ C : ℝ, ∀ φ h, IsTest φ → IsTest h →
    tsupport φ ⊆ Metric.closedBall 0 R → tsupport h ⊆ Metric.closedBall 0 R →
    ‖Λ φ h‖ ≤ C * (eLpNorm φ 2 volume).toReal * (eLpNorm h 2 volume).toReal

structure TangentData {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : ℕ → Space → H) (ℓ : ℝ) : Prop where
  meas : ∀ i, AEStronglyMeasurable (F i) volume
  grow : ∃ C p : ℝ, ∀ i, ∀ R ≥ (1 : ℝ),
    ∫⁻ x in Metric.ball 0 R, ‖F i x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * R ^ p)
  moll : ∀ θ : Mollifier, ∀ R : ℝ, ∃ C : ℝ, ∀ i, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
    ∫⁻ x in Metric.ball 0 R, ‖F i x - (θ.scaled δ ⋆ F i) x‖ₑ ^ 2 ≤ ENNReal.ofReal (C * δ ^ 2)
  gauss : ∀ b > (0 : ℝ), Tendsto (fun i => ∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F i x‖ ^ 2)
    atTop (𝓝 (b ^ (3 + 2 * ℓ)))

def tangentKernel (θ : Mollifier) (Λ : (Space → ℂ) → (Space → ℂ) → ℂ) (ξ ζ : Space) : ℂ :=
  Λ (fun x => (θ.profile (x - ξ) : ℂ)) (fun x => (θ.profile (x - ζ) : ℂ))

lemma IsTest.add {φ ψ : Space → ℂ} (hφ : IsTest φ) (hψ : IsTest ψ) : IsTest (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

lemma IsTest.smul (c : ℂ) {φ : Space → ℂ} (hφ : IsTest φ) : IsTest (c • φ) :=
  ⟨contDiff_const.smul hφ.1, hφ.2.smul_left⟩

lemma IsTest.neg {φ : Space → ℂ} (hφ : IsTest φ) : IsTest (-φ) :=
  ⟨hφ.1.neg, hφ.2.neg⟩

lemma IsTest.sub {φ ψ : Space → ℂ} (hφ : IsTest φ) (hψ : IsTest ψ) : IsTest (φ - ψ) :=
  hφ.add hψ.neg

lemma IsTest.zero : IsTest (0 : Space → ℂ) := ⟨contDiff_const, HasCompactSupport.zero⟩

lemma IsTest.sum {ι : Type*} (s : Finset ι) {f : ι → Space → ℂ}
    (hf : ∀ i ∈ s, IsTest (f i)) : IsTest (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTest.zero
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma IsTest.memLp {φ : Space → ℂ} (hφ : IsTest φ) : MemLp φ 2 volume :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

lemma eLpNorm_two_toReal_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have he : (eLpNorm f 2 μ) = ENNReal.ofReal ((∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := by
    simpa using h
  have hi : Integrable (fun x => ‖f x‖ ^ (2 : ℝ)) μ := by
    simpa using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hn : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ := integral_nonneg (fun _ => by positivity)
  rw [he, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hn, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  norm_num

lemma pairForm_add_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Space → H) (φ ψ h : Space → ℂ)
    (hφ : Integrable (fun x => φ x • F x)) (hψ : Integrable (fun x => ψ x • F x)) :
    pairForm F (φ + ψ) h = pairForm F φ h + pairForm F ψ h := by
  simp only [pairForm, Pi.add_apply, add_smul]
  rw [integral_add hφ hψ, inner_add_right]

lemma pairForm_smul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Space → H) (c : ℂ) (φ h : Space → ℂ) :
    pairForm F (c • φ) h = c * pairForm F φ h := by
  simp only [pairForm, Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [integral_smul, inner_smul_right]

lemma pairForm_herm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Space → H) (φ h : Space → ℂ) :
    pairForm F h φ = starRingEnd ℂ (pairForm F φ h) := by
  exact (inner_conj_symm (𝕜 := ℂ) _ _).symm

lemma pairForm_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Space → H) (φ : Space → ℂ) :
    (pairForm F φ φ).im = 0 ∧ 0 ≤ (pairForm F φ φ).re := by
  constructor
  · exact inner_self_im (𝕜 := ℂ) _
  · exact inner_self_nonneg (𝕜 := ℂ)

end ThermalCrystals.Ground.HarmonicTangent
