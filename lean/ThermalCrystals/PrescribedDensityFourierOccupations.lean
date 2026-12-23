module

public import ThermalCrystals.BottomLower.Occupation
public import ThermalCrystals.FDSpectralTail
public import ThermalCrystals.DensityMatrixNormality
public import ThermalCrystals.DensityMatrixMass
public import ThermalCrystals.SpectralLimitDensity

/-! A bound for `Σᵢ nᵢ^(3/4)` over the occupations of a density matrix by its trace and kinetic
energy. -/

open MeasureTheory Complex
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.BottomLower

local notation "Modes" => Fin 3 → ℤ

theorem joint_hasSum {A B : Type*} {x : A × B → ℝ} {y : A → ℝ} {t : ℝ}
    (h0 : ∀ p, 0 ≤ x p) (hr : ∀ a, HasSum (fun b => x (a,b)) (y a)) (ht : HasSum y t) :
    HasSum x t := by
  have hs : Summable x := (summable_prod_of_nonneg h0).2
    ⟨fun a => (hr a).summable, by simpa only [fun a => (hr a).tsum_eq] using ht.summable⟩
  exact ((hs.hasSum.prod_fiberwise hr).unique ht) ▸ hs.hasSum

private theorem spectral_holder {M I : Type*} (w : M × I → ℝ) (a : M → ℝ) (n : I → ℝ)
    (hw : ∀ p, 0 ≤ w p) (ha : ∀ m, 0 < a m) (hn : ∀ i, 0 ≤ n i)
    (hrow : ∀ i, HasSum (fun m => w (m,i)) 1)
    (hcol : ∀ m, Summable (fun i => w (m,i)) ∧ (∑' i, w (m,i)) ≤ 1)
    (hfree : Summable (fun m => a m ^ (-3 : ℝ)))
    {A : ℝ} (hA : 0 ≤ A) (hc : HasSum (fun p : M × I => w p * a p.1 * n p.2) A) :
    Summable (fun i => n i ^ (3/4 : ℝ)) ∧
    (∑' i, n i ^ (3/4 : ℝ)) ≤ A ^ (3/4 : ℝ) * (∑' m, a m ^ (-3 : ℝ)) ^ (1/4 : ℝ) := by
  let tail (m : M) := (∑' i, w (m,i)) * a m ^ (-3 : ℝ)
  have ht0 (m) : 0 ≤ tail m := mul_nonneg (tsum_nonneg fun i => hw _) (Real.rpow_nonneg (ha _).le _)
  have htle (m) : tail m ≤ a m ^ (-3 : ℝ) :=
    mul_le_of_le_one_left (Real.rpow_nonneg (ha _).le _) (hcol m).2
  have htail := Summable.of_nonneg_of_le ht0 htle hfree
  have ht : HasSum (fun p : M × I => w p * a p.1 ^ (-3 : ℝ)) (∑' m, tail m) :=
    joint_hasSum (x := fun p : M × I => w p * a p.1 ^ (-3 : ℝ)) (y := tail)
      (fun p => mul_nonneg (hw p) (Real.rpow_nonneg (ha p.1).le _))
      (fun m => (hcol m).1.hasSum.mul_right (a m ^ (-3 : ℝ))) htail.hasSum
  obtain ⟨hs,h⟩ := occupation_three_quarter_bound w (fun p => a p.1) (fun p => n p.2)
    hw (fun p => ha _) (fun p => hn _) hc.summable ht.summable
  have hsw := ((Equiv.prodComm I M).hasSum_iff.2 hs.hasSum).prod_fiberwise
    (g := fun i => n i ^ (3/4 : ℝ)) (fun i => by
      change HasSum (fun m => w (m,i) * n i ^ (3/4 : ℝ)) _
      simpa only [one_mul] using (hrow i).mul_right (n i ^ (3/4 : ℝ)))
  refine ⟨hsw.summable,?_⟩
  rw [hsw.tsum_eq]
  rw [hc.tsum_eq,ht.tsum_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (tsum_nonneg ht0) (htail.tsum_le_tsum htle hfree) (by norm_num))
    (Real.rpow_nonneg hA _))

/-- Hölder's inequality with the squared Fourier coefficients of the orbitals bounds `Σᵢ nᵢ^(3/4)`
by the trace, the kinetic energy and the sum of `(1 + kin)^(-3)` over the frequencies. -/
theorem fourier_occupation_three_quarters (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    (γ : DensityMatrix) (hT : γ.FiniteKinetic L κ) :
    Summable (fun i => γ.n i ^ (3/4 : ℝ)) ∧
    (∑' i, γ.n i ^ (3/4 : ℝ)) ≤
      (γ.trace + γ.kineticEnergy L κ hT) ^ (3/4 : ℝ) *
        (∑' m, (1 + L.kin κ m) ^ (-3 : ℝ)) ^ (1/4 : ℝ) := by
  let w (p : Modes × ℕ) := ‖coeff (γ.φ p.2) p.1‖^2
  let a (m : Modes) := 1 + L.kin κ m
  have hw (p) : 0 ≤ w p := sq_nonneg _
  have ha (m) : 0 < a m := by dsimp [a]; linarith [kin_nonneg L κ m]
  have hrow (i : ℕ) : HasSum (fun m => w (m,i)) 1 := by
    simpa only [γ.orbital_integral_norm_sq] using (parseval (γ.memL2 i))
  have hcol (m : Modes) : Summable (fun i => w (m,i)) ∧ (∑' i, w (m,i)) ≤ 1 := by
    let e : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)) m
    have he (i) : w (m,i) = ‖inner ℂ (γ.vector i) e‖^2 := by
      change ‖coeff (γ.φ i) m‖ ^ 2 = _
      rw [γ.coeff_eq_inner_vector, norm_inner_symm]; rfl
    have hn : ‖e‖ = 1 := (UnitAddTorus.mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one m
    exact ⟨by simpa only [he] using γ.orthonormal_vector.inner_products_summable e,
      by simpa only [he,hn,one_pow] using γ.orthonormal_vector.tsum_inner_products_le e⟩
  have hfree : Summable (fun m => a m ^ (-3 : ℝ)) := summable_rpow_kin L (s := 3) (by norm_num) hκ
  have hc : HasSum (fun p : Modes × ℕ => w p * a p.1 * γ.n p.2)
      (γ.trace + γ.kineticEnergy L κ hT) := by
    apply joint_hasSum (fun p => mul_nonneg (mul_nonneg (hw _) (ha _).le) (γ.occ_nonneg _))
      (y := fun m => a m * γ.modeOccupation m)
    · intro m
      rw [γ.modeOccupation_eq]
      apply ((γ.mode_summable m).hasSum.mul_left (a m)).congr_fun
      intro i
      dsimp only [w]; ring
    · rw [← OperatorLayerMajorization.mode_trace γ, OperatorLayerMajorization.kineticEnergy_eq_modes]
      apply ((OperatorLayerMajorization.mode_trace_summable γ).hasSum.add
        (OperatorLayerMajorization.kinetic_modes_summable γ L κ hT).hasSum).congr_fun
      intro m; dsimp only [a]; ring
  exact spectral_holder w a γ.n hw ha γ.occ_nonneg hrow hcol hfree
    (add_nonneg (tsum_nonneg γ.occ_nonneg) ENNReal.toReal_nonneg) hc

/-- A bound for the sum of `(1 + kin)^(-3)` over the frequencies that is uniform over the zone. -/
def occupationFreeTail (L : Lattice) : ℝ := ∑' m, powKinMajorant L 3 m

theorem freeTail_le (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) :
    (∑' m, (1 + L.kin κ m) ^ (-3 : ℝ)) ≤ occupationFreeTail L := by
  exact (summable_rpow_kin L (s := 3) (by norm_num) hκ).tsum_le_tsum
    (rpow_kin_le_powKinMajorant L (s := 3) (by norm_num) hκ)
    (powKinMajorant_summable L (s := 3) (by norm_num))

theorem occupationFreeTail_nonneg (L : Lattice) : 0 ≤ occupationFreeTail L :=
  (tsum_nonneg (fun m => Real.rpow_nonneg (add_nonneg zero_le_one (kin_nonneg L 0 m)) (-3))).trans
    (freeTail_le L (κ := 0) (by simp [BZ,Set.mem_pi]))

end ThermalCrystals.BottomLower
