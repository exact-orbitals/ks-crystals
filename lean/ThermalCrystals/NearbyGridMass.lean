import ThermalCrystals.GridEnergyBase

/-! Reciprocal grid mass near Γ.
The sampled reduced coordinates are in the positive unit cube. A smaller cube
in that corner maps into the physical momentum ball for the given lattice. -/

noncomputable section

namespace ThermalCrystals.NearbyGrid

open GridMinimizer

private def reciprocalMap (L : Lattice) : (Fin 3 → ℝ) →L[ℝ] Phys :=
  (((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap).comp
    ((2*Real.pi) • Matrix.toLin' (Matrix.transpose L.A⁻¹))).toContinuousLinearMap

private theorem reciprocalMap_apply (L : Lattice) (κ : Fin 3 → ℝ) :
    reciprocalMap L κ = WithLp.toLp 2 (L.momentum κ 0) := by
  simp [reciprocalMap,Lattice.momentum]

/-- Physical momentum length squared, in the kinetic-symbol convention of the project. -/
theorem momentum_norm_sq (L : Lattice) (κ : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (L.momentum κ 0)‖^2 = 2 * L.kin κ 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs,Lattice.kin]

/-- Fraction of the true mesh weight in a reduced open cube at Γ. The count uses
the ceiling, so even a sub-spacing cube carries the mass of the origin. -/
private theorem cube_count {G : ℕ} (hG : 0 < G) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (S : Finset (Fin 3 → Fin G))
    (hS : ∀ j, ‖gridPoint G j‖ < s → j ∈ S) :
    s^3 ≤ ∑ _j ∈ S, gridWeight G hG := by
  classical
  let N := ⌈(G:ℝ)*s⌉₊
  have hGr : (0:ℝ) < G := by exact_mod_cast hG
  have hN : N ≤ G := Nat.ceil_le.mpr (mul_le_of_le_one_right hGr.le hs1)
  let lift (j : Fin 3 → Fin N) : Fin 3 → Fin G := fun i => (j i).castLE hN
  have hmem j : lift j ∈ S := by
    apply hS
    apply (pi_norm_lt_iff hs).2
    intro i
    change ‖((j i).val:ℝ)/(G:ℝ)‖ < s
    rw [Real.norm_of_nonneg (by positivity)]
    apply (div_lt_iff₀ hGr).mpr
    simpa only [mul_comm] using Nat.lt_ceil.mp (j i).isLt
  let embed (j : Fin 3 → Fin N) : S := ⟨lift j, hmem j⟩
  have hinj : Function.Injective embed := by
    intro i j hij
    funext a
    apply Fin.ext
    exact congrArg (fun x : S => ((x.val a).val)) hij
  have hcard : N^3 ≤ S.card := by
    simpa using Fintype.card_le_of_injective embed hinj
  have hsN : (G:ℝ)*s ≤ N := Nat.le_ceil _
  have hpow := pow_le_pow_left₀ (mul_nonneg hGr.le hs.le) hsN 3
  have hC : (N:ℝ)^3 ≤ (S.card:ℝ) := by exact_mod_cast hcard
  simp only [Finset.sum_const,nsmul_eq_mul,gridWeight]
  calc
    s^3 ≤ (S.card:ℝ)/(G:ℝ)^3 := (le_div_iff₀ (pow_pos hGr 3)).mpr (by
      rw [mul_pow] at hpow; linarith only [hpow,hC])
    _ = _ := div_eq_mul_inv ..

/-- A fixed physical ball of any radius up to one has at least c r³ of the
normalized sampled mass, on every positive Γ-centred grid of the given lattice. -/
theorem nearby_grid_mass (L : Lattice) :
    ∃ c > (0:ℝ), ∀ {G : ℕ} (hG : 0 < G) {r : ℝ}, 0 < r → r ≤ 1 →
      c*r^3 ≤ ∑ _j ∈ Finset.univ.filter
        (fun j : Fin 3 → Fin G => ‖WithLp.toLp 2 (L.momentum (gridPoint G j) 0)‖ ≤ r),
        gridWeight G hG := by
  classical
  let D := max 1 ‖reciprocalMap L‖
  have h1 : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le h1
  refine ⟨D⁻¹^3,by positivity,?_⟩
  intro G hG r hr hr1
  have hs : 0 < r/D := div_pos hr hD
  have hs1 : r/D ≤ 1 := (div_le_one hD).mpr (hr1.trans h1)
  have hh := cube_count hG hs hs1 (Finset.univ.filter
    (fun j : Fin 3 → Fin G => ‖WithLp.toLp 2 (L.momentum (gridPoint G j) 0)‖ ≤ r)) (by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← reciprocalMap_apply]
    calc
      _ ≤ ‖reciprocalMap L‖ * ‖gridPoint G j‖ := (reciprocalMap L).le_opNorm _
      _ ≤ D * ‖gridPoint G j‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ r := by linarith only [(lt_div_iff₀ hD).mp hj])
  simpa only [div_eq_mul_inv,mul_pow,mul_comm] using hh

/-- Equivalent kinetic-energy cutoff, directly usable in a quadratic heat estimate. -/
theorem nearby_grid_mass_kin (L : Lattice) :
    ∃ c > (0:ℝ), ∀ {G : ℕ} (hG : 0 < G) {r : ℝ}, 0 < r → r ≤ 1 →
      c*r^3 ≤ ∑ _j ∈ Finset.univ.filter
        (fun j : Fin 3 → Fin G => 2*L.kin (gridPoint G j) 0 ≤ r^2), gridWeight G hG := by
  obtain ⟨c,hc,H⟩ := nearby_grid_mass L
  refine ⟨c,hc,?_⟩
  intro G hG r hr hr1
  have he j : 2*L.kin (gridPoint G j) 0 ≤ r^2 ↔
      ‖WithLp.toLp 2 (L.momentum (gridPoint G j) 0)‖ ≤ r := by
    rw [← momentum_norm_sq L]
    exact sq_le_sq₀ (norm_nonneg _) hr.le
  simpa only [he] using H hG hr hr1

/-- Counting form of the normalized mass bound for the actual kinetic cutoff. -/
theorem nearby_grid_mass_card (L : Lattice) :
    ∃ c > (0:ℝ), ∀ (G : ℕ), 0 < G → ∀ r : ℝ, 0 < r → r ≤ 1 →
      c*r^3 ≤ ((G:ℝ)^3)⁻¹ * ((Finset.univ.filter
        (fun j : Fin 3 → Fin G => 2*L.kin (gridPoint G j) 0 ≤ r^2)).card : ℝ) := by
  obtain ⟨c,hc,H⟩ := nearby_grid_mass_kin L
  refine ⟨c,hc,?_⟩
  intro G hG r hr hr1
  simpa only [Finset.sum_const,nsmul_eq_mul,gridWeight,mul_comm] using H hG hr hr1

end ThermalCrystals.NearbyGrid
