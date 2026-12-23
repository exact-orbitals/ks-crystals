module

public import ThermalCrystals.Ground.GaussianHilbertFiniteAnnular
public import ThermalCrystals.Ground.GaussianAnnularDirection
public import ThermalCrystals.Ground.FiniteSphericalProjection
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# One annular harmonic test stays large

A finite list of annular tests with spherical harmonics
detects every field of mass at most one whose polynomial part is bounded below.
-/

@[expose] public noncomputable section
open MeasureTheory MvPolynomial
open scoped ContDiff ENNReal Topology

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure

/-- The homogeneous degree, the harmonic degree and the index of the harmonic. -/
abbrev GaussianAnnularHarmonicIndex := Σ _m : ℕ, Σ d : ℕ, Fin (2 * d + 1)

/-- The finite list of indices with homogeneous degree at most `p` and harmonic degree at most the
homogeneous degree. -/
def gaussianAnnularHarmonicList (p : ℕ) : Finset GaussianAnnularHarmonicIndex :=
  (Finset.range (p + 1)).sigma fun m =>
    (Finset.range (m + 1)).sigma fun d => (Finset.univ : Finset (Fin (2 * d + 1)))

/-- The annular test, with the Gaussian in its radial profile. -/
def gaussianAnnularHarmonicTest (ψ : ℝ → ℝ) (k : GaussianAnnularHarmonicIndex) (x : Phys) : ℝ :=
  finiteGaussianProfile k.1 ψ ‖x‖ * sphHarm k.2.1 k.2.2 (‖x‖⁻¹ • x)

theorem gaussianAnnularHarmonicTest_integrable {a b : ℝ} (hb : 0 ≤ b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hsupp : tsupport ψ ⊆ Set.Icc a b)
    (hbound : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) (k : GaussianAnnularHarmonicIndex)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {F : Phys → H} (hF : MemLp F 2 μ) :
    Integrable (fun x => gaussianAnnularHarmonicTest ψ k x • F x) (volume : Measure Phys) := by
  have hY : Continuous (sphHarm k.2.1 k.2.2) := by
    change Continuous (fun x : Phys => eval (fun j => x j) (sphHarmPoly k.2.1 k.2.2))
    exact (gaussianPolynomial_hasTemperateGrowth (sphHarmPoly k.2.1 k.2.2)).1.continuous
  have hL := gaussianAnnular_direction_memLp hb hψ hsupp hbound k.1 hY
  refine (gaussianHilbertPairing_integrable_to_volume hL hF).congr (ae_of_all _ fun x => ?_)
  change (_ : ℝ) • F x = gaussianAnnularHarmonicTest ψ k x • F x
  apply congrArg (fun t : ℝ => t • F x)
  unfold gaussianAnnularHarmonicTest finiteGaussianProfile
  ring

/-- If the coefficients of a field of mass at most one against the polynomials of degree at most `p`
have squared sum at least `c`, one annular harmonic test has pairing at least `δ`. The cutoff and
`δ` depend only on `p` and `c`. -/
theorem gaussianHilbertFiniteAnnular_harmonic (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ a b : ℝ, ∃ ψ : ℝ → ℝ, ∃ δ : ℝ,
      0 < a ∧ a < b ∧ 0 < δ ∧ ContDiff ℝ ∞ ψ ∧
      tsupport ψ ⊆ Set.Icc a b ∧ (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
        {F : Phys → H}, MemLp F 2 μ → (∫ x, ‖F x‖ ^ 2 ∂μ) ≤ 1 →
        c ≤ ∑ i, ‖gaussianHilbertCoefficient (gaussianOrthonormalPolynomials p i : GaussianL2) F‖ ^ 2 →
        ∃ k ∈ gaussianAnnularHarmonicList p, δ ≤ ‖∫ x, gaussianAnnularHarmonicTest ψ k x • F x‖ :=
            by
  classical
  obtain ⟨q, hq, _, a, b, ψ, ha, hab, hψ, hsupp, hbound, hlarge⟩ :=
    gaussianHilbertFiniteAnnular_coefficient p hc
  have hzero : ψ 0 = 0 := by
    by_contra h
    exact (not_le_of_gt ha) (hsupp (subset_tsupport ψ h)).1
  have hExpansion (i : Fin (Module.finrank ℝ (gaussianDegreeSpace p))) :=
    polynomial_annular_gaussian_expansion (q i) hzero
  choose W hW using hExpansion
  let I i := gaussianAnnularHarmonicList (q i).totalDegree
  let w i (k : GaussianAnnularHarmonicIndex) := W i k.1 k.2.1 k.2.2
  let B := (∑ i, ∑ k ∈ I i, |w i k|) + 1
  let β := Real.sqrt (c / Module.finrank ℝ (gaussianDegreeSpace p)) / 2
  have hD : 0 < (Module.finrank ℝ (gaussianDegreeSpace p) : ℝ) := by
    exact_mod_cast gaussianDegreeSpace_finrank_pos p
  have hβ : 0 < β := div_pos (Real.sqrt_pos.2 (div_pos hc hD)) (by norm_num)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨a,b,ψ,β / B,ha,hab,div_pos hβ hB,hψ,hsupp,hbound,?_⟩
  intro H _ _ _ F hF hmass hfloor
  obtain ⟨i, hi⟩ := hlarge hF hmass hfloor
  let v (k : GaussianAnnularHarmonicIndex) :=
    ∫ x : Phys, gaussianAnnularHarmonicTest ψ k x • F x
  have hb : 0 ≤ b := (ha.trans hab).le
  have hInt (k : GaussianAnnularHarmonicIndex) :
      Integrable (fun x : Phys => gaussianAnnularHarmonicTest ψ k x • F x) volume :=
    gaussianAnnularHarmonicTest_integrable hb hψ.continuous hsupp hbound k hF
  have hV : (∫ x : Phys, (ψ ‖x‖ * eval (fun j => x j) (q i)) • F x ∂μ) =
      ∑ k ∈ I i, w i k • v k := by
    rw [gaussianHilbertPairing_to_volume]
    calc
      _ = ∫ x : Phys, ∑ k ∈ I i, w i k • (gaussianAnnularHarmonicTest ψ k x • F x) := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        have hz : Real.exp (-‖x‖ ^ 2 / 2) * (ψ ‖x‖ * eval (fun j => x j) (q i)) =
            ∑ k ∈ I i, w i k * gaussianAnnularHarmonicTest ψ k x := by
          rw [show Real.exp (-‖x‖ ^ 2 / 2) * (ψ ‖x‖ * eval (fun j => x j) (q i)) =
            ψ ‖x‖ * Real.exp (-‖x‖ ^ 2 / 2) * peval (q i) x by unfold peval; ring]
          simpa only [I, gaussianAnnularHarmonicList, Finset.sum_sigma, w,
            gaussianAnnularHarmonicTest] using hW i x
        change (Real.exp (-‖x‖ ^ 2 / 2) * (ψ ‖x‖ * eval (fun j => x j) (q i))) • F x =
          ∑ k ∈ I i, w i k • (gaussianAnnularHarmonicTest ψ k x • F x)
        rw [hz, Finset.sum_smul]
        simp only [mul_smul]
      _ = ∑ k ∈ I i, ∫ x : Phys, w i k • (gaussianAnnularHarmonicTest ψ k x • F x) :=
        integral_finsetSum (I i)
          (f := fun k (x : Phys) => w i k • (gaussianAnnularHarmonicTest ψ k x • F x))
          (fun k _ => (hInt k).smul (w i k))
      _ = _ := by simp only [v, integral_smul]
  have hWb : (∑ k ∈ I i, |w i k|) < B := by
    have hle : (∑ k ∈ I i, |w i k|) ≤ ∑ j, ∑ k ∈ I j, |w j k| :=
      Finset.single_le_sum
        (f := fun j : Fin (Module.finrank ℝ (gaussianDegreeSpace p)) => ∑ k ∈ I j, |w j k|)
        (fun j _ => Finset.sum_nonneg (fun k _ => abs_nonneg (w j k))) (Finset.mem_univ i)
    dsimp [B]
    linarith
  rw [hV] at hi
  obtain ⟨k, hk, hkv⟩ := exists_annular_coefficient_large (I i) (w i) v hβ hWb hi.le
  have hd := (mem_restrictTotalDegree _ _ _).1 (hq i)
  have hm := (Finset.mem_sigma.1 hk).1
  have hkp : k ∈ gaussianAnnularHarmonicList p := by
    refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_, (Finset.mem_sigma.1 hk).2⟩
    exact (Finset.mem_range.1 hm).trans_le (Nat.succ_le_succ hd)
  exact ⟨k, hkp, hkv⟩

end ThermalCrystals.Ground
