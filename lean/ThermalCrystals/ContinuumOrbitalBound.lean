import ThermalCrystals.GridCoefficientSeries
import ThermalCrystals.ResidualSummation

/-! Cubic estimates for the orbital product equation on the primitive torus. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.ContinuumOrbitals
open Hydrodynamic
local notation "X" => Lp ℝ 3 μcell

private theorem cubic_mass_product {v m : Cell → ℝ} (hv : MemLp v 3 μcell)
    (hm : AEStronglyMeasurable m μcell) {B : ℝ} (hB : 0 ≤ B)
    (cap : ∀ᵐ x ∂μcell, ‖m x‖ ≤ B) :
    ∃ y : X, (y : Cell → ℝ) =ᵐ[μcell] (fun x => v x*m x) ∧ ‖y‖ ≤ B*lpNorm v 3 μcell := by
  have hc : MemLp m ∞ μcell := MemLp.of_bound hm B cap
  have hp := hv.fun_mul (r:=3) hc
  refine ⟨hp.toLp _, hp.coeFn_toLp, ?_⟩
  have le := eLpNorm_mono_ae (p:=3) hp.aestronglyMeasurable
    (g:=B • v) (cap.mono fun x hx => by
      change ‖v x * m x‖ ≤ ‖B * v x‖
      rw [norm_mul,norm_mul,Real.norm_of_nonneg hB,mul_comm B]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hn := ENNReal.toReal_mono (hv.const_smul B).ne le
  change ‖hp.toLp _‖ ≤ _
  rw [Lp.norm_toLp,← toReal_eLpNorm]
  simpa only [toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hB] using hn

/-- Quantitative single-orbital cubic estimate from the distributional product
identity, the amplitude envelope, and the three physical gradient bounds. -/
theorem orbital_cubic_bound {L : Lattice} {v : Cell → ℝ}
    (hv : MemLp v 3 μcell) (φ : Cell → ℂ) (G : Fin 3 → Cell → ℂ) (ε : ℝ)
    (hφm : AEStronglyMeasurable φ μcell)
    {A D : ℝ} (hD : 0 ≤ D)
    (hφ : ∀ᵐ x ∂μcell, ‖φ x‖ ≤ A*(1+|ε|))
    (hG : ∀ j, MemLp (G j) 6 μcell ∧ lpNorm (G j) 6 μcell ^ 2 ≤ D*(1+|ε|)^2)
    (horb : IsLaplacian L (fun x => ‖φ x‖^2) (fun x =>
      4*(v x*‖φ x‖^2-ε*‖φ x‖^2) + 2*∑ j, ‖G j x‖^2)) :
    ∃ z : X, IsLaplacian L (fun x => ‖φ x‖^2) z ∧
      ‖z‖ ≤ (4*(lpNorm v 3 μcell+1)*A^2 + 6*D)*(1+|ε|)^3 := by
  let : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  let a := 1+|ε|
  have ha : 1 ≤ a := by dsimp [a]; linarith [abs_nonneg (ε)]
  let m (x : Cell) := ‖φ x‖^2
  have hm := hφm.norm.pow 2
  have cap : ∀ᵐ x ∂μcell, ‖m x‖ ≤ (A*a)^2 := hφ.mono fun x hx => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  obtain ⟨y,hy,hyn⟩ := cubic_mass_product hv hm (sq_nonneg _) cap
  have hM : MemLp m 3 μcell := MemLp.of_bound hm _ cap
  let M := hM.toLp m
  have hMn : ‖M‖ ≤ (A*a)^2 := by
    have hb := Lp.norm_le_of_ae_bound (f:=M) (sq_nonneg (A*a))
      ((hM.coeFn_toLp.and cap).mono fun x hx => hx.1 ▸ hx.2)
    simpa [measureUnivNNReal] using hb
  have hs (j : Fin 3) : MemLp (fun x => ‖G j x‖^2) 3 μcell :=
    memLp_norm_squared (by norm_num; exact (hG j).1)
  let t j := (hs j).toLp (fun x => ‖G j x‖^2)
  have ht (j : Fin 3) : ‖t j‖ ≤ D*a^2 := by
    change ‖(hs j).toLp _‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_norm_squared (hG j).1.aestronglyMeasurable, ENNReal.toReal_pow]
    rw [show 2*(3:ℝ≥0∞) = 6 by norm_num, toReal_eLpNorm]
    exact (hG j).2
  let z : X := (4:ℝ) • (y - ε • M) + (2:ℝ) • ∑ j, t j
  have zraw : (z : Cell → ℝ) =ᵐ[μcell] fun x =>
      4*(v x*m x - ε*m x)+2*∑ j, ‖G j x‖^2 := by
    filter_upwards [Lp.coeFn_add ((4:ℝ) • (y-ε • M)) ((2:ℝ) • ∑ j,t j),
      Lp.coeFn_smul (4:ℝ) (y-ε • M), Lp.coeFn_smul (2:ℝ) (∑ j,t j),
      Lp.coeFn_sub y (ε • M), Lp.coeFn_smul (ε) M, hy,hM.coeFn_toLp,
      Lp.coeFn_finsetSum Finset.univ t, ae_all_iff.mpr fun j => (hs j).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    change y x = v x * m x at h6
    change M x = m x at h7
    change ∀ j, t j x = ‖G j x‖^2 at h9
    simp only [z,h1,Pi.add_apply,h2,h3,Pi.smul_apply,smul_eq_mul,h4,Pi.sub_apply,
      h5,h6,h7,h8,Finset.sum_apply,h9]
  refine ⟨z, ⟨horb.1,(Lp.memLp z).integrable (by norm_num), fun n =>
    (mode_congr zraw n).trans (horb.2.2 n)⟩, ?_⟩
  have hsum : ‖∑ j, t j‖ ≤ 3*(D*a^2) := (norm_sum_le _ _).trans (by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ht j))
  calc
    ‖z‖ ≤ 4*(‖y‖ + |ε| * ‖M‖) + 2*‖∑ j,t j‖ := by
      have h := norm_add_le ((4:ℝ) • (y-ε • M)) ((2:ℝ) • ∑ j,t j)
      have h' := norm_sub_le y (ε • M)
      simp only [norm_smul,Real.norm_eq_abs] at h h'
      norm_num at h
      dsimp only [z]
      linarith
    _ ≤ 4*((A*a)^2 * lpNorm v 3 μcell + |ε| * (A*a)^2) + 2*(3*(D*a^2)) := by gcongr
    _ ≤ _ := by
      change _ ≤ (4*(lpNorm v 3 μcell+1)*A^2 + 6*D)*a^3
      have h2 : a^2 ≤ a^3 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha)]
      have hε : |ε| * a^2 ≤ a^3 := by dsimp [a]; nlinarith [sq_nonneg (1+|ε|)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (lpNorm_nonneg (f:=v) (p:=3) (μ:=μcell)) (sq_nonneg A)),
        mul_le_mul_of_nonneg_left hε (sq_nonneg A),mul_le_mul_of_nonneg_left h2 hD]

end ThermalCrystals.ContinuumOrbitals
