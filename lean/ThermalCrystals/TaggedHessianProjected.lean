module

public import ThermalCrystals.SpectatorLocalInsertion

/-! # Bessel's inequality for the antisymmetrized moves -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting
/-- Bessel's inequality in the old position of the moved electron, followed by the projection to
the antisymmetric functions. The projection gives the factor `electronCount U`, the number of
electrons in the support `U` of the new orbital. -/
theorem projected_replacement_bessel {ι : Type*} (S : Lattice) {n : ℕ} (e : ι → SpinOrbital S)
    (orth : Orthonormal ℂ e) (U : Set Cell) (meas : MeasurableSet U)
    (g : SectorConfig (n+1) → ℂ)
    (support : ∀ᵐ q ∂fermionConfigMeasure S (n+1), (q 0).1 ∉ U → g q = 0)
    (Y : SectorConfig (n+1) → SpinOrbital S) (F : ι → SpaceSpinL2 S (n+1))
    (cols : ∀ p, ∀ᵐ q ∂fermionConfigMeasure S (n+1), F p q = g q * inner ℂ (e p) (Y q))
    (hi : Integrable (fun q => electronCount U q * (‖g q‖^2*‖Y q‖^2)) (fermionConfigMeasure S (n+1))) :
    let d := (n+1:ℝ)
    let P := (FermionSpace S (n+1)).orthogonalProjectionOnto
    let R p := (d:ℂ) • P (F p)
    Summable (fun p => ‖R p‖^2) ∧ (∑' p, ‖R p‖^2) ≤
      d * ∫ q, electronCount U q * (‖g q‖^2 * ‖Y q‖^2) ∂fermionConfigMeasure S (n+1) := by
  classical
  intro d P R
  have dp : 0 ≤ d := by dsimp [d]; positivity
  let μ := fermionConfigMeasure S (n+1)
  let Q p (q : SectorConfig (n+1)) := electronCount U q * ‖F p q‖^2
  let C (q : SectorConfig (n+1)) := electronCount U q *(‖g q‖^2*‖Y q‖^2)
  have positive (p q) : 0 ≤ Q p q := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have dom (A : Finset ι) : ∀ᵐ q ∂μ, ∑ p ∈ A, Q p q ≤ C q := by
    have sim : ∀ᵐ q ∂μ, ∀ p ∈ A,F p q = g q * inner ℂ (e p) (Y q) :=
      (Filter.eventually_all_finset A).mpr (fun p _ => cols p)
    filter_upwards [sim] with q hq
    dsimp only [C,Q]
    rw [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ = ∑ p ∈ A,‖g q‖^2 * ‖inner ℂ (e p) (Y q)‖^2 :=
        Finset.sum_congr rfl (fun p hp => by rw [hq p hp,norm_mul,mul_pow])
      _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (orth.sum_inner_products_le _) (sq_nonneg _)
  have qi (p) : Integrable (Q p) μ := by
    apply hi.mono' ((measurable_electronCount meas).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (F p)).norm.pow _))
    filter_upwards [dom {p}] with q hq
    change ‖Q p q‖ ≤ C q
    rw [Real.norm_of_nonneg (positive p q)]
    simpa only [Finset.sum_singleton] using hq
  have mode (p) : ‖R p‖^2 ≤ d*(∫ q, Q p q ∂μ) := by
    have supp : ∀ᵐ q ∂μ, (q 0).1 ∉ U → F p q = 0 := by
      filter_upwards [support,cols p] with q hq hp h
      rw [hp,hq h,zero_mul]
    have price := local_insertion_norm_sq_le S meas (F p) supp
    change d*‖P (F p)‖^2 ≤ ∫ q,Q p q ∂μ at price
    dsimp only [R]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg dp,mul_pow]
    calc
      _ = d*(d*‖P (F p)‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left price dp
  have bounded (A : Finset ι) : ∑ p ∈ A, ‖R p‖^2 ≤ d*∫ q,C q ∂μ := by
    apply (Finset.sum_le_sum (fun p _ => mode p)).trans
    rw [←Finset.mul_sum,← integral_finsetSum _ (fun p _ => qi p)]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_finsetSum _ (fun p _ => qi p)) hi (dom A)) dp
  exact ⟨summable_of_sum_le (fun p => sq_nonneg _) bounded,Real.tsum_le_of_sum_le (fun p => sq_nonneg _) bounded⟩

end ThermalCrystals.Spectator
