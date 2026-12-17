import ThermalCrystals.Ground.HarmonicGrowthLiouville

/-! # Finite Taylor expansion of harmonic functions with Banach-valued outputs -/

noncomputable section
open MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology Laplacian Convolution
namespace ThermalCrystals.Ground.HarmonicGrowth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Global harmonicity of a Banach-valued function gives smoothness by compact convolution.
The scalar reproduction law determines the vector integral through the separating real dual. -/
theorem vector_smooth_of_harmonic {n : ℕ} {u : Space n → F} (harm : HarmonicOnNhd u univ) :
    ContDiff ℝ ∞ u := by
  let A := ContinuousLinearMap.lsmul ℝ ℝ (E := F)
  let M := ∫ z : Space n, weight z
  have hu : Continuous u := continuousOn_univ.mp harm.continuousOn
  have ident (x : Space n) : (weight ⋆[A,volume] u) x = M • u x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have h := harm.comp_CLM L
    have hc : ContDiff ℝ 2 (L ∘ u) := contDiffOn_univ.mp h.contDiffOn
    have lap (y : Space n) : Δ (L ∘ u) y = 0 := (h y (mem_univ y)).2.self_of_nhds
    have hi : Integrable (fun z : Space n => A (weight z) (u (x-z))) volume :=
      compact_weight.convolutionExists_left A smooth_weight.continuous hu.locallyIntegrable x
    rw [convolution_def,←L.integral_comp_comm hi,L.map_smul]
    change (∫ z, L (weight z • u (x-z))) = M*(L (u x))
    simpa only [map_smul,smul_eq_mul,Function.comp_apply,neg_smul,one_smul,←sub_eq_add_neg]
      using harmonic_reproduction hc lap x (-1)
  have eq : u = fun x => M⁻¹ • (weight ⋆[A,volume] u) x := by
    funext x
    simp only [ident,smul_smul,inv_mul_cancel₀ (weight_mass_pos n).ne',one_smul,M]
  rw [eq]
  exact contDiff_const.smul (compact_weight.contDiff_convolution_left A smooth_weight hu.locallyIntegrable)

/-- Polynomial growth kills the (d+1)st derivative on every ray for the original
vector-valued harmonic function. The polynomial-growth constant is uniform in the input. -/
theorem vector_harmonic_growth_ray_zero {n d : ℕ} {u : Space n → F} (harm : HarmonicOnNhd u univ)
    {C : ℝ} (grow : ∀ x, ‖u x‖ ≤ C*(1+‖x‖)^d) (v : Space n) (t : ℝ) :
    iteratedDeriv (d+1) (fun s : ℝ => u (s • v)) t = 0 := by
  apply (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).mpr
  intro L
  have bound (x : Space n) : |(L ∘ u) x| ≤ (‖L‖*C)*(1+‖x‖)^d := by
    change ‖L (u x)‖ ≤ _
    exact (L.le_opNorm (u x)).trans ((mul_le_mul_of_nonneg_left (grow x) (norm_nonneg _)).trans_eq
      (mul_assoc ..).symm)
  have scalar := harmonic_growth_ray_zero (harm.comp_CLM L) bound v t
  have smooth := vector_smooth_of_harmonic harm
  rw [iteratedDeriv_ray smooth]
  rw [iteratedDeriv_ray (L.contDiff.comp smooth),L.iteratedFDeriv_comp_left smooth.contDiffAt (by simp)] at scalar
  exact scalar

/-- The canonical finite Banach-valued Taylor expansion of the physical harmonic
function uses exactly its derivatives at the origin. -/
theorem harmonic_growth_vector_finiteTaylor {n d : ℕ} {u : Space n → F} (harm : HarmonicOnNhd u univ)
    {C : ℝ} (grow : ∀ x, ‖u x‖ ≤ C*(1+‖x‖)^d) (x : Space n) :
    u x = ∑ j ∈ Finset.range (d+1), ((j.factorial : ℝ)⁻¹) •
      iteratedFDeriv ℝ j u 0 (fun _ => x) :=
  finiteTaylor_of_ray_iteratedDeriv_zero (vector_smooth_of_harmonic harm)
    (vector_harmonic_growth_ray_zero harm grow) x

end ThermalCrystals.Ground.HarmonicGrowth
