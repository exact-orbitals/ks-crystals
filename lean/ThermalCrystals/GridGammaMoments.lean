import ThermalCrystals.GridGammaGround
import ThermalCrystals.QuotientThermal
import ThermalCrystals.BottomLower.Energy

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.GammaGround
open ThermalCrystals.QuotientThermal

/-- Uniform upper bound on the kinetic cost of the real Γ trial throughout the zone. -/
def zoneTrialCost (L : Lattice) : ℝ :=
  16 * Real.pi ^ 2 * (∑ j : Fin 3, ∑ i : Fin 3, |L.A⁻¹ i j|^2)

theorem kin_zero_le_zoneTrialCost (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    L.kin κ 0 ≤ zoneTrialCost L := by
  simpa [zoneTrialCost] using kin_le_weight_of_mem_BZ L hκ (0 : Fin 3 → ℤ)

/-- The chemical potential is fixed at zero. Every orbital in the same grid
inherits the Γ lower bound from the normalized positive and signed first moments. -/
theorem grid_ground_bounds_of_moments {L : Lattice} {β : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β 0 v ρ G) (hβ : 0 < β) (hG : 0 < G) (hρ : Integrable ρ μcell)
    (hv : Integrable v μcell) {C : ℝ}
    (hC : ∀ κ ∈ BZ, ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re)
    {P D U : ℝ}
    (hpos : moment R (fun j n => max (energy R j n) 0) ≤ P)
    (habs : ∀ j, Summable fun n => fd β 0 (energy R j n) * |energy R j n|)
    (hsigned : -D ≤ moment R (energy R)) (hmean : (∫ x, v x ∂μcell) ≤ U) :
    ∃ (i₀ : ℕ) (g : Cell → ℝ),
      (∀ x, g x = ‖(R.E 0).φ i₀ x‖) ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μcell) = 1 ∧
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((R.E 0).ε i₀) ∧
      (∀ n, (R.E 0).ε i₀ ≤ (R.E 0).ε n) ∧
      moment R (fun j n => max (-energy R j n) 0) ≤ P+D ∧
      -(P+D)-zoneTrialCost L ≤ (R.E 0).ε i₀ ∧ (R.E 0).ε i₀ ≤ U ∧
      ∀ j n, (R.E 0).ε i₀ ≤ energy R j n := by
  obtain ⟨i₀,ij,g,hg,hg0,hg1,heig,hmin,_hgrid,hfloor,htrial⟩ :=
    grid_ground_comparisons R hβ hG hρ hv.aestronglyMeasurable hC
  let pos := fun j n => fd β 0 (energy R j n) * max (energy R j n) 0
  let neg := fun j n => fd β 0 (energy R j n) * max (-energy R j n) 0
  have hns (j) : Summable (neg j) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (fd_pos _ _ _).le (le_max_right _ _))
    (fun n => mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (fd_pos _ _ _).le) (habs j)
  have hps (j) : Summable (pos j) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (fd_pos _ _ _).le (le_max_right _ _))
    (fun n => mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (fd_pos _ _ _).le) (habs j)
  have hsplit (j) : (∑' n, fd β 0 (energy R j n) * energy R j n) = (∑' n, pos j n) - ∑' n, neg j n := by
    rw [← (hps j).tsum_sub (hns j)]
    apply tsum_congr
    intro n
    dsimp only [pos,neg]
    rw [← mul_sub]
    congr 1
    by_cases h : 0 ≤ energy R j n
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),zero_sub,neg_neg]
  have hbalance : moment R (energy R) = moment R (fun j n => max (energy R j n) 0) -
      moment R (fun j n => max (-energy R j n) 0) := by
    unfold moment
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib,mul_sub]
  have hbound : moment R (fun j n => max (-energy R j n) 0) ≤ P+D := by linarith
  let w := fun _ : Fin 3 → Fin G => ((G:ℝ)^3)⁻¹
  have hw (j) : 0 ≤ w j := by dsimp [w]; positivity
  have hws : ∑ j, w j = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hG.ne'))
  have hnegle : (∑ j, w j * neg j (ij j)) ≤ moment R (fun j n => max (-energy R j n) 0) := by
    unfold moment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    refine mul_le_mul_of_nonneg_left ((hns j).le_tsum (ij j) (fun n _ => ?_)) (hw j)
    exact mul_nonneg (fd_pos _ _ _).le (le_max_right _ _)
  have hM : 0 ≤ P + D := le_trans (show 0 ≤ ∑ j, w j * neg j (ij j) from
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (mul_nonneg (fd_pos _ _ _).le (le_max_right _ _)))
    (hnegle.trans hbound)
  have hlow := BottomLower.reference_energy_lower hβ w (fun j => energy R j (ij j)) hw hws hM
    (fun j => (htrial j).trans (add_le_add_right (kin_zero_le_zoneTrialCost L (gridPoint_mem_BZ hG j)) _))
    (hnegle.trans hbound)
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by simp [BZ,Set.mem_pi]
  exact ⟨i₀,g,hg,hg0,hg1,heig,hmin,hbound,hlow,(gamma_bottom_le_average hv _ hmin (hC 0 h0)).trans hmean,hfloor⟩

end ThermalCrystals.GammaGround
