import ThermalCrystals.SharedTaggedHessianOccupation
import ThermalCrystals.PhysicalSpectatorCAR

/-! Vacancy for disjoint, spatially supported normalized anchors in a true
count-capped fermion ket, with the physical annihilator normalizations. -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

private theorem count_collar_sum {N J : ℕ} (U : Fin J → Set Cell) (W : Set Cell)
    (separate : Pairwise (fun j k => Disjoint (U j) (U k))) (inside : ∀ j, U j ⊆ W)
    (q : SectorConfig N) :
    ∑ j, taggedCount (U j) q ≤ taggedCount W q := by
  classical
  have repr (A : Set Cell) : taggedCount A q = ∑ i, if (q i).1 ∈ A then (1:ℝ) else 0 := by
    simp [taggedCount,regionTagCount]
  simp_rw [repr]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases mem : ∃ j, (q i).1 ∈ U j
  · obtain ⟨j,hj⟩ := mem
    rw [Finset.sum_eq_single j,ite_eq_left hj,ite_eq_left (inside j hj)]
    · intro k _ hk
      exact ite_eq_right (fun h => (Set.disjoint_left.mp (separate hk)) h hj)
    · simp
  · have none (j) : (q i).1 ∉ U j := fun hj => mem ⟨j,hj⟩
    simp only [ite_eq_right (none _),Finset.sum_const_zero]
    split <;> norm_num

set_option maxHeartbeats 1000000 in
/-- A true local number cap leaves half the source mass available in the
averaged creation test on J ≥ 2K disjoint anchor supports. -/
theorem capped_anchor_vacancy (S : Lattice) {n J : ℕ} (z : FermionSpace S (n+1))
    (g : Fin J → Mode S) (unit : ∀ j, ‖g j‖ = 1)
    (U : Fin J → Set Cell) (meas : ∀ j, MeasurableSet (U j))
    (support : ∀ j, ∀ᵐ y ∂spaceSpinMeasure S, y.1 ∉ U j → g j y = 0)
    (W : Set Cell) (inside : ∀ j, U j ⊆ W) (separate : Pairwise fun j k => Disjoint (U j) (U k))
    {K : ℝ} (enough : 2*K ≤ J) (hJ : 0 < J)
    (cap : ∀ᵐ q ∂fermionConfigMeasure S (n+1), z.val q ≠ 0 → taggedCount W q ≤ K) :
    ‖z‖^2 / 2 ≤ (J:ℝ)⁻¹ * ∑ j, ‖createMode (g j) z‖^2 := by
  classical
  let P := fermionConfigMeasure S (n+1)
  let C (j : Fin J) (q : SectorConfig (n+1)) := taggedCount (U j) q * ‖z.val q‖^2
  have mass : Integrable (fun q => ‖z.val q‖^2) P := (Lp.memLp z.val).norm.integrable_sq
  have ci (j) : Integrable (C j) P := by
    apply mass.bdd_mul (measurable_taggedCount (meas j)).aestronglyMeasurable (c:=(n+1:ℝ))
    exact .of_forall fun q => by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin (n+1))) (fun i => (q i).1 ∈ U j)
      simp only [Finset.card_univ,Fintype.card_fin] at h
      rw [Real.norm_of_nonneg (show 0 ≤ taggedCount (U j) q from Nat.cast_nonneg _)]
      unfold taggedCount regionTagCount
      exact_mod_cast h
  have bnd : ∑ j, ‖(createMode (g j)).adjoint z‖^2 ≤ K*‖z‖^2 := by
    calc
      _ ≤ ∑ j, ∫ q, C j q ∂P := Finset.sum_le_sum (fun j _ => (annihilatorSquare_eq S (g j) z) ▸ anchor_occupation_le_count S (g j) (unit j) (meas j) (support j) z)
      _ = ∫ q, ∑ j, C j q ∂P := (integral_finsetSum _ (fun j _ => ci j)).symm
      _ ≤ ∫ q, K*‖z.val q‖^2 ∂P := by
        apply integral_mono_ae (integrable_finsetSum _ (fun j _ => ci j)) (mass.const_mul _)
        filter_upwards [cap] with q hq
        dsimp only [C]
        rw [←Finset.sum_mul]
        by_cases zero : z.val q = 0
        · simp [zero]
        exact mul_le_mul_of_nonneg_right ((count_collar_sum U W separate inside q).trans (hq zero)) (sq_nonneg _)
      _ = K*‖z‖^2 := by
        rw [integral_const_mul]
        congr 1
        calc
          _ = ∫ q, (inner ℂ (z.val q) (z.val q)).re ∂P := integral_congr_ae (.of_forall (fun q => (inner_self_eq_norm_sq (𝕜:=ℂ) (z.val q)).symm))
          _ = (inner ℂ z.val z.val).re := integral_re (L2.integrable_inner (𝕜:=ℂ) z.val z.val)
          _ = ‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  have car (j) := one_mode_car_norm S (g j) z
  simp only [unit,one_pow,one_mul] at car
  have total := Finset.sum_congr (rfl : Finset.univ = (Finset.univ : Finset (Fin J))) (fun j _ => car j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [inv_mul_eq_div,le_div_iff₀ (Nat.cast_pos.mpr hJ)]
  nlinarith only [total,bnd,mul_le_mul_of_nonneg_right enough (sq_nonneg ‖z‖)]

end ThermalCrystals.PhysicalSpectator
