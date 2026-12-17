import ThermalCrystals.Ground.ShortLower
import ThermalCrystals.Ground.TheoremJBSourceCoeff

/-! Cancel the power-zero modes of the finite tested expansion against the signed source. -/
noncomputable section
set_option autoImplicit false
open scoped Nat
namespace ThermalCrystals.Ground.JOrigin

abbrev ModeValues := (j : ℕ) → (Fin j → Fin 3) → (e : ℕ) → Fin (2*e+1) → ℂ

/-- Only terms carrying at least two powers of the first radius. -/
def positiveModes (d : ℕ) (b : Fin (2*d+1)) (r : ℝ) (m : ℕ) (Φ : ModeValues) : ℂ :=
  ∑ j ∈ Finset.range (m+1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j+d+1),
    ∑ i : Fin (2*e+1), if d+2 ≤ j+e then
      (((j ! : ℝ)⁻¹ * theoremJ_coupling d b ι e i * r ^ (j+e-d) : ℝ) : ℂ) * Φ j ι e i
    else 0

/-- On the diagonal, the Taylor order runs from one to d and determines the degree. -/
private theorem diagonal_modes (d m : ℕ) (W : ModeValues) (hm : d ≤ m)
    (hz : ∀ ι e i, W 0 ι e i = 0) :
    (∑ j ∈ Finset.range (m+1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j+d+1),
      ∑ i : Fin (2*e+1), if j+e = d then W j ι e i else 0) =
    ∑ x : LowerModes d, W (x.1.val+1) x.2.1 (d-(x.1.val+1)) x.2.2 := by
  calc
    _ = ∑ j ∈ Finset.range (d+1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j+d+1),
          ∑ i : Fin (2*e+1), if j+e = d then W j ι e i else 0 := by
      symm
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) ?_
      intro j _ hj
      rw [Finset.mem_range] at hj
      refine Finset.sum_eq_zero fun ι _ => Finset.sum_eq_zero fun e _ =>
        Finset.sum_eq_zero fun i _ => if_neg (by omega)
    _ = _ := by
      rw [Finset.sum_range_succ', Finset.sum_range]
      simp only [hz,ite_self,Finset.sum_const_zero,add_zero,LowerModes,Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ => ?_
      rw [Finset.sum_eq_single (d-(j.val+1))]
      · refine Finset.sum_congr rfl fun i _ => if_pos (by omega)
      · intro e _ hne
        exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim

/-- The signed lower source removes the entire diagonal. The angular
selection rule kills both the subdiagonal terms and the first power. -/
theorem cancel_modes (d : ℕ) (b : Fin (2*d+1)) (r : ℝ) (m : ℕ) (Φ : ModeValues)
    (hm : d ≤ m) (hz : ∀ ι e i, Φ 0 ι e i = 0) :
    (∑ j ∈ Finset.range (m+1), ∑ ι : Fin j → Fin 3, ∑ e ∈ Finset.range (j+d+1),
      ∑ i : Fin (2*e+1),
        (((j ! : ℝ)⁻¹ * theoremJ_coupling d b ι e i * r ^ (j+e-d) : ℝ) : ℂ) * Φ j ι e i) +
    (∑ i : Slot d, signedWeight d b i * Φ _ (mode d i).2.1 (lowerDegree d i) (mode d i).2.2) =
      positiveModes d b r m Φ := by
  rw [tested_angCoeff_expand_split,add_right_comm]
  conv_rhs => rw [← zero_add (positiveModes d b r m Φ)]
  congr 1
  · rw [← eq_neg_iff_add_eq_zero,← Finset.sum_neg_distrib]
    let W : ModeValues := fun j ι e i =>
      (((j ! : ℝ)⁻¹ * theoremJ_coupling d b ι e i : ℝ) : ℂ) * Φ j ι e i
    refine (diagonal_modes d m W hm (fun ι e i => by simp [W,hz])).trans ?_
    rw [← Equiv.sum_comp (Fintype.equivFin (LowerModes d)).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [W,signedWeight,lowerDegree,mode,neg_mul,neg_neg]
  · unfold positiveModes
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : d+2 ≤ j+e
    · rw [if_pos h,if_neg (show j+e ≠ d by omega)]
    rw [if_neg h]
    by_cases hd : j+e = d
    · exact if_pos hd
    have zero : theoremJ_coupling d b ι e i = 0 := by
      apply theoremJ_coupling_eq_zero
      by_cases lt : j+e < d
      · exact Or.inl lt
      · exact Or.inr (Or.inr ⟨d,by omega⟩)
    simp [hd,zero]

end ThermalCrystals.Ground.JOrigin
