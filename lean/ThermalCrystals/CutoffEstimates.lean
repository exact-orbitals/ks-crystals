import ThermalCrystals.CutoffCalculus
import ThermalCrystals.CoulombMultipliers

/-! # L² estimates for smooth cutoffs and their test pairings -/
open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian
noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.C2WeakGradient
set_option maxHeartbeats 1000000

/-- Local integrability suffices for pairing with any continuous compact scalar test. -/
theorem integrable_mul_test {f ψ : Phys → ℝ} (hf : LocallyIntegrable f volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => f x * ψ x) volume := by
  simpa only [smul_eq_mul, mul_comm] using
    hf.integrable_smul_left_of_hasCompactSupport hψ hc

/-- A bounded smooth scalar multiplier has its expected actual L² bound. -/
theorem l2_cutoff {χ f : Phys → ℝ} (hf : MemLp f 2 volume) (hχ : Continuous χ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |χ x| ≤ C) :
    ∃ hp : MemLp (χ * f) 2 volume, ‖hp.toLp (χ * f)‖ ≤ C * ‖hf.toLp f‖ := by
  apply l2_norm_bound hf (hχ.aestronglyMeasurable.mul hf.aestronglyMeasurable) hC
  intro x
  simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (f x))

/-- A fixed bounded vector field pairs with an L² field at the expected cost. -/
theorem l2_inner_bound {g b : Phys → Phys} (hg : MemLp g 2 volume)
    (hb : AEStronglyMeasurable b volume) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖b x‖ ≤ C) :
    ∃ hp : MemLp (fun x => ⟪b x, g x⟫_ℝ) 2 volume,
      ‖hp.toLp (fun x => ⟪b x, g x⟫_ℝ)‖ ≤ C * ‖hg.toLp g‖ := by
  apply l2_norm_bound hg (hb.inner hg.aestronglyMeasurable) hC
  intro x
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))

/-- Moving a smooth cutoff through a distributional Laplacian is an exact
identity with finite integrals, before any derivative of f is available. -/
theorem cutoff_laplacian_pair {f χ φ : Phys → ℝ} (hf : MemLp f 2 volume)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    (∫ x, (χ * f) x * Δ φ x) = (∫ x, f x * Δ (χ * φ) x) -
      (∫ x, f x * (Δ χ x * φ x)) - 2 * (∫ x, f x * ⟪gradient χ x, gradient φ x⟫_ℝ) := by
  have hfl := hf.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have iA := integrable_mul_test hfl (hχ.continuous.mul (laplacian_test hφ hcφ).1.continuous)
    hcχ.mul_right
  have iB := integrable_mul_test hfl ((laplacian_test hχ hcχ).1.continuous.mul hφ.continuous)
    hcφ.mul_left
  have iD := integrable_mul_test hfl
    ((CoulombSystems.LocalH1.continuous_gradient hχ).inner (CoulombSystems.LocalH1.continuous_gradient hφ))
    (by
      have hh := CoulombSystems.LocalH1.hasCompactSupport_gradient hcχ
      rw [hasCompactSupport_iff_eventuallyEq] at hh ⊢
      filter_upwards [hh] with x hx
      simp only [Pi.zero_apply] at hx
      simp [hx])
  have he : (fun x => f x * Δ (χ * φ) x) =
      (fun x => f x * (χ x * Δ φ x) + f x * (Δ χ x * φ x) +
        2 * (f x * ⟪gradient χ x, gradient φ x⟫_ℝ)) := by
    funext x
    rw [laplacian_mul hχ hφ]
    ring
  have hs1 := integral_add (iA.add iB) (iD.const_mul 2)
  have hs2 := integral_add iA iB
  simp only [Pi.add_apply, Pi.mul_apply] at hs1 hs2
  rw [he, hs1, hs2, integral_const_mul]
  have heA : (∫ x, (χ * f) x * Δ φ x) = (∫ x, f x * (χ x * Δ φ x)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp; ring)
  linarith

/-- The scalar Schrödinger operator on a smooth real test. Its action on a
rough scalar readout is defined by distributional duality below. -/
def hamiltonianTest (v φ : Phys → ℝ) (x : Phys) : ℝ :=
  (-(1 / 2 : ℝ) * Δ φ x) + (v x * φ x)

/-- The equation (−Δ/2+v)f=G on U, with all distributional pairings integrable.
No trace or boundary condition occurs. Real tests determine complex distributions too. -/
def HasHamiltonianOn {𝕜 : Type*} [RCLike 𝕜] (v : Phys → ℝ)
    (f G : Phys → 𝕜) (U : Set Phys) : Prop :=
  ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    Integrable (fun x => Δ φ x • f x) volume ∧
    Integrable (fun x => (v x * φ x) • f x) volume ∧
    Integrable (fun x => φ x • G x) volume ∧
      (-(1 / 2 : ℝ)) • (∫ x, Δ φ x • f x) + (∫ x, (v x * φ x) • f x) =
        (∫ x, φ x • G x)

/-- The ordinary Laplacian of a compact smooth test has integral zero. -/
theorem integral_laplacian_test_zero {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : (∫ x, Δ φ x) = 0 := by
  have hw : HasWeakGradient (fun _ : Phys => (1 : ℝ)) (fun _ => (0 : Phys)) := by
    intro ψ hψ hcψ v
    simpa using classical_hasWeakGradient (f := fun _ : Phys => (1 : ℝ)) contDiff_const ψ hψ hcψ v
  have hh := weak_green (f := fun _ : Phys => (1 : ℝ))
    (g := fun _ => (0 : Phys)) continuous_const.locallyIntegrable
    continuous_const.locallyIntegrable hw hφ hc
  simpa using hh

/-- The first cutoff gain for the actual Coulomb equation. The constant is
fixed by the cutoff and charges before either scalar function is chosen. -/
theorem coulomb_cutoff_h1 {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {U : Set Phys} {f G χ : Phys → ℝ} (hf : MemLp f 2 volume) (hG : MemLp G 2 volume)
    (heq : HasHamiltonianOn (finiteCoulomb a R) f G U)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |χ x| ≤ C ∧ ‖gradient χ x‖ ≤ C ∧ |Δ χ x| ≤ C) :
    ∃ g : Phys → Phys, ∃ hg : MemLp g 2 volume,
      HasWeakGradient (χ * f) g ∧
      ‖hg.toLp g‖ ≤ 2 * C * ‖hG.toLp G‖ +
        (4 * (∑ j, |a j|) * C + 4 * C) * ‖hf.toLp f‖ := by
  let S : ℝ := ∑ j, |a j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  obtain ⟨hcf, hcfb⟩ := l2_cutoff hf hχ.continuous hC (fun x => (hb x).1)
  obtain ⟨hcG, hcGb⟩ := l2_cutoff hG hχ.continuous hC (fun x => (hb x).1)
  let A := 2 * C * ‖hG.toLp G‖ + C * ‖hf.toLp f‖
  let B := (4 * S * C + 2 * C) * ‖hf.toLp f‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound : ∀ φ : Phys → ℝ, ∀ hφ : φ ∈ CoulombSystems.testFns Set.univ,
      |(∫ x, (χ * f) x * Δ φ x)| ≤ A * ‖(CoulombSystems.ProbeFree.test_memLp hφ).toLp φ‖ +
        B * ‖(gradient_test_memLp hφ.1 hφ.2.1).toLp (gradient φ)‖ := by
    intro φ hφ
    have hφm := CoulombSystems.ProbeFree.test_memLp hφ
    have hφg := gradient_test_memLp hφ.1 hφ.2.1
    obtain ⟨hDφ, hDφb⟩ := l2_cutoff hφm (laplacian_test hχ hc).1.continuous hC
      (fun x => (hb x).2.2)
    obtain ⟨hiφ, hiφb⟩ := l2_inner_bound hφg
      (CoulombSystems.LocalH1.continuous_gradient hχ).aestronglyMeasurable hC
      (fun x => (hb x).2.1)
    have hP := (finiteCoulomb_test_duality a R hcf hφ.1 hφ.2.1).2
    have hPb : |(∫ x, finiteCoulomb a R x * (χ * f) x * φ x)| ≤
        2 * S * (C * ‖hf.toLp f‖) * ‖hφg.toLp (gradient φ)‖ := by
      exact hP.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcfb (by positivity)) (norm_nonneg _))
    have hSb : |(∫ x, (χ * G) x * φ x)| ≤ C * ‖hG.toLp G‖ * ‖hφm.toLp φ‖ :=
      (abs_integral_mul_le_l2 hcG hφm).trans
        (mul_le_mul_of_nonneg_right hcGb (norm_nonneg _))
    have hDb : |(∫ x, f x * (Δ χ x * φ x))| ≤ ‖hf.toLp f‖ * (C * ‖hφm.toLp φ‖) :=
      (abs_integral_mul_le_l2 hf hDφ).trans
        (mul_le_mul_of_nonneg_left hDφb (norm_nonneg _))
    have hIb : |(∫ x, f x * ⟪gradient χ x, gradient φ x⟫_ℝ)| ≤
        ‖hf.toLp f‖ * (C * ‖hφg.toLp (gradient φ)‖) :=
      (abs_integral_mul_le_l2 hf hiφ).trans
        (mul_le_mul_of_nonneg_left hiφb (norm_nonneg _))
    have hψs : tsupport (χ * φ) ⊆ U := tsupport_mul_subset_left.trans hs
    have he := (heq (χ * φ) (hχ.mul hφ.1) hc.mul_right hψs).2.2.2
    have heD : (∫ x, Δ (χ * φ) x • f x) = (∫ x, f x * Δ (χ * φ) x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [smul_eq_mul]; ring)
    have heP : (∫ x, (finiteCoulomb a R x * (χ * φ) x) • f x) =
        (∫ x, finiteCoulomb a R x * (χ * f) x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [smul_eq_mul, Pi.mul_apply]; ring)
    have heS : (∫ x, (χ * φ) x • G x) = (∫ x, (χ * G) x * φ x) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by simp only [smul_eq_mul, Pi.mul_apply]; ring)
    rw [heD, heP, heS] at he
    simp only [smul_eq_mul] at he
    have hj := cutoff_laplacian_pair hf hχ hc hφ.1 hφ.2.1
    obtain ⟨hPl, hPu⟩ := abs_le.mp hPb
    obtain ⟨hSl, hSu⟩ := abs_le.mp hSb
    obtain ⟨hDl, hDu⟩ := abs_le.mp hDb
    obtain ⟨hIl, hIu⟩ := abs_le.mp hIb
    simp only [Pi.mul_apply] at he hj hPl hPu hSl hSu
    apply abs_le.mpr
    dsimp [A, B]
    constructor <;> linarith only [hj, he, hPl, hPu, hSl, hSu, hDl, hDu, hIl, hIu]
  obtain ⟨g, hg, hw, hgb⟩ := h1_of_distribution_bound hcf hc.mul_right hA hB hbound
  refine ⟨g, hg, hw, ?_⟩
  have hh := hgb.trans (add_le_add le_rfl hcfb)
  dsimp [A, B, S] at hh
  nlinarith

/-- Restricting the test domain restricts the distributional equation. -/
theorem HasHamiltonianOn.restrict {𝕜 : Type*} [RCLike 𝕜]
    {v : Phys → ℝ} {f G : Phys → 𝕜} {U V : Set Phys}
    (h : HasHamiltonianOn v f G U) (hVU : V ⊆ U) : HasHamiltonianOn v f G V := by
  intro φ hφ hc hs
  exact h φ hφ hc (hs.trans hVU)

/-- Distributional equations are local in the actual representatives. This
also justifies zero extension and replacement by a cutoff plateau. -/
theorem HasHamiltonianOn.congr {𝕜 : Type*} [RCLike 𝕜]
    {v : Phys → ℝ} {f f' G G' : Phys → 𝕜} {U : Set Phys}
    (h : HasHamiltonianOn v f G U)
    (hf : ∀ x ∈ U, f x = f' x) (hG : ∀ x ∈ U, G x = G' x) :
    HasHamiltonianOn v f' G' U := by
  intro φ hφ hc hs
  have eD : (fun x => Δ φ x • f x) = (fun x => Δ φ x • f' x) := by
    funext x
    by_cases hx : x ∈ U
    · rw [hf x hx]
    · rw [laplacian_eq_zero_off_support hφ (fun ht => hx (hs ht)), zero_smul, zero_smul]
  have eV : (fun x => (v x * φ x) • f x) = (fun x => (v x * φ x) • f' x) := by
    funext x
    by_cases hx : x ∈ U
    · rw [hf x hx]
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun ht => hx (hs ht))]
      simp
  have eG : (fun x => φ x • G x) = (fun x => φ x • G' x) := by
    funext x
    by_cases hx : x ∈ U
    · rw [hG x hx]
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun ht => hx (hs ht))]
      simp
  have hh := h φ hφ hc hs
  rwa [eD, eV, eG] at hh

/-- Continuous real-linear scalar components commute with the local equation. -/
theorem HasHamiltonianOn.map {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
    {v : Phys → ℝ} {f G : Phys → 𝕜} {U : Set Phys}
    (h : HasHamiltonianOn v f G U) (L : 𝕜 →L[ℝ] 𝕜') :
    HasHamiltonianOn v (fun x => L (f x)) (fun x => L (G x)) U := by
  intro φ hφ hc hs
  obtain ⟨iD, iV, iG, he⟩ := h φ hφ hc hs
  have mD := L.integrable_comp iD
  have mV := L.integrable_comp iV
  have mG := L.integrable_comp iG
  simp only [Function.comp_apply, map_smul] at mD mV mG
  refine ⟨mD, mV, mG, ?_⟩
  have eD := L.integral_comp_comm iD
  have eV := L.integral_comp_comm iV
  have eG := L.integral_comp_comm iG
  simp only [map_smul] at eD eV eG
  rw [eD, eV, eG, ← map_smul, ← map_add, he]

end ThermalCrystals.AdjointCoulomb
