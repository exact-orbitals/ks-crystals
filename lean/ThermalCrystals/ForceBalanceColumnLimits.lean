module

public import ThermalCrystals.ForceBalanceShortCutoffLimit
public import ThermalCrystals.ForceBalanceGibbsWeakForce

/-! # Removing the cutoff at coinciding electrons -/

@[expose] public noncomputable section
open MeasureTheory Set Complex Filter Topology
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.ForceBalance
variable {N : ℕ}

/-- As the cutoff radius goes to zero, the integrals with the cut-off short-range kernel and with
its derivative converge to the integrals with the kernel and its derivative. -/
theorem short_column_pairing_limit (S : Lattice) (μ : Measure (SectorConfig N))
    {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    {z : SectorConfig N → Phys} (mz : Measurable z) (hsep : ∀ᵐ q ∂μ, z q ≠ 0)
    (t : Fin N) (k : Fin 3 → ℤ) (e : Fin 3) (v : Phys) (u D : SpaceSpinL2 S N)
    (um : MemLp (fun q => u q) 2 μ) (dm : MemLp (fun q => D q) 2 μ)
    (vm : MemLp (fun q => ‖z q‖⁻¹ * ‖u q‖) 2 μ) :
    let A q := tagMode t k q * (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q) + conj (D q)*u q + conj (u q)*D q)
    let B q := tagMode t k q * (conj (u q)*u q)
    Tendsto (fun r : ℝ => ∫ q, (shortCutoff η r (z q):ℂ)*A q ∂μ) (𝓝[>] 0)
      (𝓝 (∫ q, (shortKernel η (z q):ℂ)*A q ∂μ)) ∧
    Tendsto (fun r : ℝ => ∫ q, (fderiv ℝ (shortCutoff η r) (z q) v:ℂ)*B q ∂μ) (𝓝[>] 0)
      (𝓝 (∫ q, (fderiv ℝ (shortKernel η) (z q) v:ℂ)*B q ∂μ)) := by
  intro A B
  let V q := ‖z q‖⁻¹ * ‖u q‖
  have tm : AEStronglyMeasurable (tagMode t k) μ := (tagMode_continuous _ _).aestronglyMeasurable
  have u0 := um.aestronglyMeasurable
  have d0 := dm.aestronglyMeasurable
  have mB : AEStronglyMeasurable B μ := tm.mul (u0.star.mul u0)
  have mA : AEStronglyMeasurable A μ := tm.mul (((aestronglyMeasurable_const.mul (u0.star.mul u0)).add (d0.star.mul u0)).add (u0.star.mul d0))
  apply shortCutoff_pairing_limit μ hη mz hsep v mA mB
  · let c := ‖I*(S.momentum 0 k e:ℂ)‖
    have int := ((vm.integrable_mul um.norm).const_mul c).add ((vm.integrable_mul dm.norm).const_mul 2)
    apply int.mono' (mz.norm.inv.aestronglyMeasurable.mul mA.norm)
    apply ae_of_all
    intro q
    change ‖‖z q‖⁻¹ * ‖A q‖‖ ≤ c*(V q*‖u q‖) + 2*(V q*‖D q‖)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    have b₁ := norm_add_le (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q)) (conj (D q)*u q)
    have b₂ := norm_add_le (I*(S.momentum 0 k e:ℂ)*(conj (u q)*u q) + conj (D q)*u q) (conj (u q)*D q)
    have hA : ‖A q‖ ≤ c*(‖u q‖*‖u q‖)+‖D q‖*‖u q‖+‖u q‖*‖D q‖ := by
      simpa only [A,tagMode,norm_mul,norm_mFourier_apply,one_mul,norm_conj,c] using b₂.trans (add_le_add b₁ le_rfl)
    apply (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr (norm_nonneg (z q)))).trans_eq
    dsimp only [V]
    ring
  · have h := vm.integrable_sq
    apply h.congr
    apply ae_of_all
    intro q
    change (‖z q‖⁻¹*‖u q‖)^2 = (‖z q‖^2)⁻¹ * ‖tagMode t k q*(conj (u q)*u q)‖
    simp only [tagMode,norm_mul,norm_mFourier_apply,one_mul,norm_conj]
    rw [mul_pow,inv_pow,pow_two ‖u q‖]

end ThermalCrystals.ForceBalance
