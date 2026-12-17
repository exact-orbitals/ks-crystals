import ThermalCrystals.Ground.HarmonicTangent.Limit

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

lemma IsTangentForm.zero_left {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (h : Space → ℂ) (hh : IsTest h) : Λ 0 h = 0 := by
  have h := hΛ.add_left 0 0 h IsTest.zero IsTest.zero hh
  simp only [zero_add] at h
  linear_combination -h

lemma IsTangentForm.neg_left {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (φ h : Space → ℂ) (hφ : IsTest φ) (hh : IsTest h) : Λ (-φ) h = -Λ φ h := by
  have h := hΛ.smul_left (-1 : ℂ) φ h hφ hh
  simpa using h

lemma IsTangentForm.sub_left {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (φ ψ h : Space → ℂ) (hφ : IsTest φ) (hψ : IsTest ψ) (hh : IsTest h) :
    Λ (φ - ψ) h = Λ φ h - Λ ψ h := by
  rw [sub_eq_add_neg, hΛ.add_left φ (-ψ) h hφ hψ.neg hh, hΛ.neg_left ψ h hψ hh, ← sub_eq_add_neg]

lemma IsTangentForm.sub_right {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (φ h k : Space → ℂ) (hφ : IsTest φ) (hh : IsTest h) (hk : IsTest k) :
    Λ φ (h - k) = Λ φ h - Λ φ k := by
  rw [hΛ.herm (h - k) φ (hh.sub hk) hφ, hΛ.sub_left h k φ hh hk hφ, map_sub,
    ← hΛ.herm h φ hh hφ, ← hΛ.herm k φ hk hφ]

lemma IsTangentForm.smul_right {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (c : ℂ) (φ h : Space → ℂ) (hφ : IsTest φ) (hh : IsTest h) :
    Λ φ (c • h) = starRingEnd ℂ c * Λ φ h := by
  rw [hΛ.herm (c • h) φ (hh.smul c) hφ, hΛ.smul_left c h φ hh hφ, map_mul,
    ← hΛ.herm h φ hh hφ]

def testTranslate (φ : Space → ℂ) (a : Space) : Space → ℂ := fun x => φ (x - a)

lemma testTranslate_isTest {φ : Space → ℂ} (hφ : IsTest φ) (a : Space) :
    IsTest (testTranslate φ a) := by
  refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  have hc := hφ.2.comp_homeomorph (Homeomorph.addRight (-a))
  change HasCompactSupport (fun x => φ (x - a))
  convert hc using 1
  ext x
  simp [Function.comp_def, sub_eq_add_neg]

lemma testTranslate_zero (φ : Space → ℂ) : testTranslate φ 0 = φ := by
  funext x
  simp [testTranslate]

lemma testTranslate_add (φ : Space → ℂ) (a b : Space) :
    testTranslate φ (a + b) = testTranslate (testTranslate φ a) b := by
  funext x
  simp [testTranslate, sub_sub, add_comm]

lemma IsTangentForm.sum_left {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {ι : Type*} (s : Finset ι) (f : ι → Space → ℂ) (h : Space → ℂ)
    (hf : ∀ i ∈ s, IsTest (f i)) (hh : IsTest h) :
    Λ (∑ i ∈ s, f i) h = ∑ i ∈ s, Λ (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hΛ.zero_left h hh]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      rw [hΛ.add_left _ _ h (hf i (Finset.mem_insert_self _ _))
        (IsTest.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))) hh]
      rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma IsTangentForm.sum_right {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {ι : Type*} (s : Finset ι) (φ : Space → ℂ) (f : ι → Space → ℂ)
    (hφ : IsTest φ) (hf : ∀ i ∈ s, IsTest (f i)) :
    Λ φ (∑ i ∈ s, f i) = ∑ i ∈ s, Λ φ (f i) := by
  classical
  rw [hΛ.herm (∑ i ∈ s, f i) φ (IsTest.sum s hf) hφ, hΛ.sum_left s f φ hf hφ, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hΛ.herm (f i) φ (hf i hi) hφ).symm

end ThermalCrystals.Ground.HarmonicTangent
