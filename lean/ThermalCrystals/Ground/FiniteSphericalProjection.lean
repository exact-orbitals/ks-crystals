module

public import ThermalCrystals.Ground.SphericalHarmonicComplete
public import ThermalCrystals.Ground.AnnularGaussian

/-!
# Finite expansion in spherical harmonics

A real polynomial restricted to the sphere is a finite sum of real spherical harmonics of degree
at most its own. A cutoff Gaussian times a polynomial is therefore a finite sum of radial
functions times spherical harmonics.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric MvPolynomial
open scoped BigOperators

namespace ThermalCrystals.Ground

private theorem harmUpTo_expansion (m : ℕ) (f : Lp ℝ 2 sphMeasure)
    (hf : f ∈ harmUpTo m) :
    ∃ c : ∀ d : ℕ, Fin (2 * d + 1) → ℝ,
      f = ∑ d ∈ Finset.range (m + 1), ∑ a, c d a • sphHarmLp d a := by
  classical
  induction m generalizing f with
  | zero =>
    let v : harmL2 0 := ⟨f, hf⟩
    refine ⟨fun d a => if h : d = 0 then (harmBasis 0).repr v (h ▸ a) else 0, ?_⟩
    have hs := congrArg (fun g : harmL2 0 => (g : Lp ℝ 2 sphMeasure))
      ((harmBasis 0).sum_repr v)
    simpa [sphHarmLp, v] using hs.symm
  | succ m ih =>
    change f ∈ harmUpTo m ⊔ harmL2 (m + 1) at hf
    rcases Submodule.mem_sup.mp hf with ⟨g, hg, h, hh, rfl⟩
    obtain ⟨c, hc⟩ := ih g hg
    let v : harmL2 (m + 1) := ⟨h, hh⟩
    have hs : h = ∑ a, (harmBasis (m + 1)).repr v a • sphHarmLp (m + 1) a := by
      have h' := congrArg (fun k : harmL2 (m + 1) => (k : Lp ℝ 2 sphMeasure))
        ((harmBasis (m + 1)).sum_repr v)
      simpa [sphHarmLp, v] using h'.symm
    refine ⟨fun d a =>
      if e : d = m + 1 then (harmBasis (m + 1)).repr v (e ▸ a) else c d a, ?_⟩
    rw [Finset.sum_range_succ]
    congr 1
    · rw [hc]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun a _ => ?_
      have hd' : d ≠ m + 1 := fun e => (Finset.mem_range.mp hd).ne e
      simp [hd']
    · simpa using hs

private theorem sphL2_mem_harmUpTo_of_homogeneous {m : ℕ} {p : Poly3}
    (hp : p.IsHomogeneous m) : sphL2 p ∈ harmUpTo m := by
  cases m with
  | zero =>
    change sphL2 p ∈ harmL2 0
    exact Submodule.mem_map_of_mem
      (mem_harmSpace.mpr ⟨hp, polyLap_eq_zero_of_lt_two (by decide) hp⟩)
  | succ m =>
    rw [(harmUpTo_eq_polyL2 m).1]
    exact Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2 hp.totalDegree_le)

/-- A homogeneous polynomial of degree `m` restricted to the sphere is a finite sum of real
spherical harmonics of degree at most `m`. -/
theorem homogeneous_sphere_expansion {m : ℕ} {p : Poly3}
    (hp : p.IsHomogeneous m) :
    ∃ c : ∀ d : ℕ, Fin (2 * d + 1) → ℝ, ∀ ω : sphere (0 : Phys) 1,
      peval p ω = ∑ d ∈ Finset.range (m + 1), ∑ a, c d a * sphHarm d a ω := by
  obtain ⟨c, hc⟩ := harmUpTo_expansion m _ (sphL2_mem_harmUpTo_of_homogeneous hp)
  let q : Poly3 := ∑ d ∈ Finset.range (m + 1), ∑ a, c d a • sphHarmPoly d a
  have hLp : sphL2 p = sphL2 q := by
    rw [hc]
    simp only [q, map_sum, map_smul, sphL2_sphHarmPoly]
  have hC : sphRestrict p = sphRestrict q := by
    apply ContinuousMap.toLp_injective sphMeasure (p := 2) (𝕜 := ℝ)
    simpa only [sphL2_apply] using hLp
  refine ⟨c, fun ω => ?_⟩
  have hq : peval p ω = peval q ω := by
    simpa only [sphRestrict_apply] using congrArg (fun f : C(sphere (0 : Phys) 1, ℝ) => f ω) hC
  rw [hq]
  simp only [q, sphHarm, peval, eval_sum, smul_eval]

/-- A cutoff Gaussian times a homogeneous polynomial of degree `m` is a finite sum of radial
functions times spherical harmonics of the direction. -/
theorem homogeneous_annular_gaussian_expansion {m : ℕ} {p : Poly3}
    (hp : p.IsHomogeneous m) {ψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) :
    ∃ c : ∀ d : ℕ, Fin (2 * d + 1) → ℝ, ∀ x : Phys,
      ψ ‖x‖ * Real.exp (- ‖x‖ ^ 2 / 2) * peval p x =
        ∑ d ∈ Finset.range (m + 1), ∑ a,
          c d a * (finiteGaussianProfile m ψ ‖x‖ * sphHarm d a (‖x‖⁻¹ • x)) := by
  obtain ⟨c, hc⟩ := homogeneous_sphere_expansion hp
  refine ⟨c, fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    simp [finiteGaussianProfile, hψ0]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let ω : sphere (0 : Phys) 1 :=
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']⟩
  have hxrescale : ‖x‖ • (ω : Phys) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hpoly : peval p x = ‖x‖ ^ m * peval p ω :=
    (congrArg (peval p) hxrescale.symm).trans (peval_smul hp ‖x‖ ω)
  rw [hpoly, hc ω]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  dsimp [ω]
  unfold finiteGaussianProfile
  ring

/-- A cutoff Gaussian times a polynomial `p` is a finite sum of radial functions times spherical
harmonics of degree at most the total degree of `p`. -/
theorem polynomial_annular_gaussian_expansion (p : Poly3) {ψ : ℝ → ℝ}
    (hψ0 : ψ 0 = 0) :
    ∃ c : ℕ → ∀ d : ℕ, Fin (2 * d + 1) → ℝ, ∀ x : Phys,
      ψ ‖x‖ * Real.exp (-‖x‖ ^ 2 / 2) * peval p x =
        ∑ m ∈ Finset.range (p.totalDegree + 1),
          ∑ d ∈ Finset.range (m + 1), ∑ a,
            c m d a * (finiteGaussianProfile m ψ ‖x‖ * sphHarm d a (‖x‖⁻¹ • x)) := by
  have H (m : ℕ) := homogeneous_annular_gaussian_expansion
    (homogeneousComponent_isHomogeneous (n := m) (φ := p)) hψ0
  choose c hc using H
  refine ⟨c, fun x => ?_⟩
  have hpoly : (∑ m ∈ Finset.range (p.totalDegree + 1), peval (homogeneousComponent m p) x) =
      peval p x := by
    simpa only [peval, eval_sum] using
      congrArg (fun q : Poly3 => peval q x) (sum_homogeneousComponent (φ := p))
  rw [← hpoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => hc m x

end ThermalCrystals.Ground
