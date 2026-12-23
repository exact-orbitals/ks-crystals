module

public import ThermalCrystals.CutoffEstimates
public import ThermalCrystals.CoulombLocalEquation
public import ThermalCrystals.CutoffGeometry
public import ThermalCrystals.LocalSobolevOperations

/-! Interior `H²` regularity for the adjoint equation `(-Δ/2 + Σⱼ aⱼ/|x - Rⱼ|) u = G`, used for
the high-energy part of a move of one electron. -/

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian
@[expose] public noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.WeakGradient

/-- Let `u ∈ H¹` solve the Coulomb equation with right side `G ∈ L²` on `U`. By Hardy's inequality
the Coulomb term is in `L²`, so `ψu ∈ H²` for every test function `ψ` supported in `U`. -/
theorem coulomb_cutoff_h2 {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {U : Set Phys} {u G ψ : Phys → ℝ} {g : Phys → Phys}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (hw : HasWeakGradient u g)
    (hG : MemLp G 2 volume) (heq : HasHamiltonianOn (finiteCoulomb a R) u G U)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ x, |ψ x| ≤ D ∧ ‖gradient ψ x‖ ≤ D ∧ |Δ ψ x| ≤ D) :
    ∃ d : H2Data (ψ * u) Set.univ,
      d.norm ≤ 22 * D * ‖hu.toLp u‖ +
        (36 * (∑ j, |a j|) * D + 30 * D) * ‖hg.toLp g‖ + 18 * D * ‖hG.toLp G‖ := by
  have hH1 : RealAnalysis.H1.IsH1Gradient u g := ⟨hu, hg, hw⟩
  obtain ⟨hv, hvb⟩ := finiteCoulomb_h1_multiplier a R hH1
  obtain ⟨hu2, hu2b⟩ := l2_cutoff hu hψ.continuous hD (fun x => (hb x).1)
  obtain ⟨hA, hAb⟩ := l2_cutoff hv hψ.continuous hD (fun x => (hb x).1)
  obtain ⟨hB, hBb⟩ := l2_cutoff hG hψ.continuous hD (fun x => (hb x).1)
  obtain ⟨hI, hIb⟩ := l2_inner_bound hg
    (CoulombSystems.LocalH1.continuous_gradient hψ).aestronglyMeasurable hD (fun x => (hb x).2.1)
  obtain ⟨hE, hEb⟩ := l2_cutoff hu (laplacian_test hψ hc).1.continuous hD (fun x => (hb x).2.2)
  let A := ψ * (fun x => finiteCoulomb a R x * u x)
  let B := ψ * G
  let I := fun x => ⟪gradient ψ x, g x⟫_ℝ
  let E := Δ ψ * u
  let q := (2 : ℝ) • A + (-2 : ℝ) • B + (2 : ℝ) • I + E
  have hq : MemLp q 2 volume := ((hA.const_smul (2 : ℝ)).add (hB.const_smul (-2 : ℝ))).add
    (hI.const_smul (2 : ℝ)) |>.add hE
  have hqn : ‖hq.toLp q‖ ≤ 2 * D * (2 * (∑ j, |a j|) * ‖hg.toLp g‖) +
      2 * D * ‖hG.toLp G‖ + 2 * D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖ := by
    have h0 := l2Norm_add_le (((hA.const_smul (2 : ℝ)).add (hB.const_smul (-2 : ℝ))).add (hI.const_smul (2 : ℝ))) hE
    have h1 := l2Norm_add_le ((hA.const_smul (2 : ℝ)).add (hB.const_smul (-2 : ℝ))) (hI.const_smul (2 : ℝ))
    have h2 := l2Norm_add_le (hA.const_smul (2 : ℝ)) (hB.const_smul (-2 : ℝ))
    have eA : ‖(hA.const_smul (2 : ℝ)).toLp ((2 : ℝ) • A)‖ = 2 * ‖hA.toLp A‖ := by
      rw [MemLp.toLp_const_smul (2 : ℝ) hA, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    have eB : ‖(hB.const_smul (-2 : ℝ)).toLp ((-2 : ℝ) • B)‖ = 2 * ‖hB.toLp B‖ := by
      rw [MemLp.toLp_const_smul (-2 : ℝ) hB, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num]
    have eI : ‖(hI.const_smul (2 : ℝ)).toLp ((2 : ℝ) • I)‖ = 2 * ‖hI.toLp I‖ := by
      rw [MemLp.toLp_const_smul (2 : ℝ) hI, norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hAv : ‖hA.toLp A‖ ≤ D * (2 * (∑ j, |a j|) * ‖hg.toLp g‖) :=
      hAb.trans (mul_le_mul_of_nonneg_left hvb hD)
    change ‖hq.toLp q‖ ≤ _
    change ‖hq.toLp q‖ ≤ _ at h0
    rw [eA, eB] at h2
    rw [eI] at h1
    linarith only [h0, h1, h2, hAv, hBb, hIb, hEb]
  let k := fun x => ψ x • g x + u x • gradient ψ x
  have hprod := CoulombSystems.isH1Gradient_mul_smooth hH1 hψ
    (fun x => (hb x).1) (fun x => (hb x).2.1)
  have hk : MemLp k 2 volume := hprod.2.1
  have hkw : HasWeakGradient (ψ * u) k := hprod.2.2
  have hkc : HasCompactSupport k := by
    have h1 : HasCompactSupport (fun x => ψ x • g x) := hc.smul_right
    have h2 : HasCompactSupport (fun x => u x • gradient ψ x) :=
      HasCompactSupport.smul_left (f := u) (CoulombSystems.LocalH1.hasCompactSupport_gradient hc)
    exact h1.add h2
  obtain ⟨hkg, hkgb⟩ := l2_norm_bound hg
    (hψ.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable) hD
    (fun x => by change ‖ψ x • g x‖ ≤ _; rw [norm_smul, Real.norm_eq_abs]; exact
      mul_le_mul_of_nonneg_right (hb x).1 (norm_nonneg _))
  obtain ⟨hku, hkub⟩ := l2_norm_bound hu
    (hu.aestronglyMeasurable.smul (CoulombSystems.LocalH1.continuous_gradient hψ).aestronglyMeasurable) hD
    (fun x => by change ‖u x • gradient ψ x‖ ≤ _; rw [norm_smul]; exact (mul_le_mul_of_nonneg_left (hb x).2.1 (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hkn : ‖hk.toLp k‖ ≤ D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖ :=
    (l2Norm_add_le hkg hku).trans (add_le_add hkgb hkub)
  have hdist : CoulombSystems.IsDistLaplacian (ψ * u) q := by
    refine ⟨hu2.locallyIntegrable (by norm_num), hq.locallyIntegrable (by norm_num), ?_⟩
    intro φ hφ
    have hfL := hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hgL := hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hj := cutoff_laplacian_pair hu hψ hc hφ.1 hφ.2.1
    have hx := weak_cross_pair hfL hgL hw hψ hφ.1 hφ.2.1
    have he := (heq (ψ * φ) (hψ.mul hφ.1) hc.mul_right
      (tsupport_mul_subset_left.trans hs)).2.2.2
    have eD : (∫ x, Δ (ψ * φ) x • u x) = (∫ x, u x * Δ (ψ * φ) x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [smul_eq_mul]; ring)
    have eA : (∫ x, (finiteCoulomb a R x * (ψ * φ) x) • u x) = (∫ x, A x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [A]; ring)
    have eB : (∫ x, (ψ * φ) x • G x) = (∫ x, B x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [B]; ring)
    rw [eD, eA, eB] at he
    simp only [smul_eq_mul] at he
    have eI : (∫ x, ⟪g x, gradient ψ x⟫_ℝ * φ x) = (∫ x, I x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [I]; rw [real_inner_comm])
    have eE : (∫ x, u x * (Δ ψ x * φ x)) = (∫ x, E x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [E]; ring)
    rw [eI, eE] at hx
    rw [eE] at hj
    have hφm := CoulombSystems.ProbeFree.test_memLp hφ
    have iA₀ : Integrable (fun x => A x * φ x) volume := hA.integrable_mul hφm
    have iB₀ : Integrable (fun x => B x * φ x) volume := hB.integrable_mul hφm
    have iI₀ : Integrable (fun x => I x * φ x) volume := hI.integrable_mul hφm
    have iA := iA₀.const_mul (2 : ℝ)
    have iB := iB₀.const_mul (-2 : ℝ)
    have iI := iI₀.const_mul (2 : ℝ)
    have iE : Integrable (fun x => E x * φ x) volume := hE.integrable_mul hφm
    have eqpoint : (fun x => q x * φ x) =
        (fun x => (2 * (A x * φ x) + (-2) * (B x * φ x) + 2 * (I x * φ x)) + E x * φ x) := by
      funext x
      dsimp [q]
      ring
    have hs0 := integral_add ((iA.add iB).add iI) iE
    have hs1 := integral_add (iA.add iB) iI
    have hs2 := integral_add iA iB
    simp only [Pi.add_apply] at hs0 hs1 hs2
    rw [eqpoint, hs0, hs1, hs2, integral_const_mul, integral_const_mul, integral_const_mul]
    linarith only [he, hj, hx]
  obtain ⟨d, hd⟩ := compact_h2_of_laplacian hu2 hk hkw hkc hq hdist
  refine ⟨d, hd.trans ?_⟩
  calc
    _ ≤ D * ‖hu.toLp u‖ + 12 * (D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖) +
        9 * (2 * D * (2 * (∑ j, |a j|) * ‖hg.toLp g‖) + 2 * D * ‖hG.toLp G‖ +
          2 * D * ‖hg.toLp g‖ + D * ‖hu.toLp u‖) := by
      exact add_le_add (add_le_add hu2b (mul_le_mul_of_nonneg_left hkn (by norm_num)))
        (mul_le_mul_of_nonneg_left hqn (by norm_num))
    _ = _ := by ring

end ThermalCrystals.AdjointCoulomb
