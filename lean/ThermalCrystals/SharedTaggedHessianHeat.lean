import ThermalCrystals.CanonicalHeatCount
import ThermalCrystals.GibbsKineticHeatTrace
import ThermalCrystals.SharedWardW3Base

/-! The physical-volume normalization of the supercell Fourier orbital
cancels the volume order of the canonical reverse heat sum. -/
noncomputable section
namespace ThermalCrystals.PhysicalBoundary

theorem tagged_reverse_heat_sum (Λ : Lattice) {β : ℝ} (hb : 0 < β) :
    ∃ C ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (mass : ℝ) (hm : 0 ≤ mass)
      (rev : (Fin 3 → ℤ) → ℝ) (nonneg : ∀ p, 0 ≤ rev p)
      (cap : ∀ p, rev p ≤ mass / (Λ.supercell l hl).vol),
      let e p := (Λ.supercell l hl).kin 0 p
      let h p := e p * Real.exp (-β*e p/4) * rev p
      Summable h ∧ ∑' p,h p ≤ C*mass := by
  obtain ⟨H,hH,heat⟩ := free_mode_heat_bound Λ (show 0 < β/2 by positivity)
  have hv := vol_pos Λ
  refine ⟨(4/β)*H/Λ.vol, by positivity, ?_⟩
  intro l hl mass hm rev nonneg cap e h
  obtain ⟨s,hs⟩ := heat l hl
  let a (p : Fin 3 → ℤ) := 2 * Real.exp (-((β/2) * Λ.kin 0 p) / (4*(l:ℝ)^2))
  let Q := (4/β) * (mass / (Λ.supercell l hl).vol)
  have hvS := vol_pos (Λ.supercell l hl)
  have zero : 0 ≤ Q := by dsimp [Q]; positivity
  have s' : Summable a := s
  have price (p : Fin 3 → ℤ) : h p ≤ Q*a p := by
    let x := β*e p/8
    have en : 0 ≤ e p := kin_nonneg _ _ _
    have xe : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    have er : Real.exp (-β*e p/4) = Real.exp (-x)*Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    have aux : e p * Real.exp (-x) ≤ 8 / β := by
      rw [Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      rw [div_mul_eq_mul_div,le_div_iff₀ hb]
      dsimp only [x] at xe
      linarith
    have expo : -((β/2)*Λ.kin 0 p)/(4*(l:ℝ)^2) = -x := by dsimp [x,e]; rw [kinetic_scale]; ring
    calc
      h p = (e p * Real.exp (-x))*Real.exp (-x)*rev p := by dsimp [h]; rw [er]; ring
      _ ≤ (8/β)*Real.exp (-x)*(mass / (Λ.supercell l hl).vol) :=
        mul_le_mul (mul_le_mul_of_nonneg_right aux (Real.exp_pos _).le) (cap p) (nonneg p) (by positivity)
      _ = Q * a p := by dsimp [Q,a]; rw [expo]; ring
  have sh : Summable h := Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (kin_nonneg _ _ _) (Real.exp_pos _).le) (nonneg p)) price (s'.mul_left Q)
  refine ⟨sh,(sh.tsum_le_tsum price (s'.mul_left Q)).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left hs zero).trans_eq
  dsimp only [Q]
  rw [supercell_volume]
  field_simp [ne_of_gt (vol_pos Λ),show (l:ℝ) ≠ 0 from by exact_mod_cast (show l≠0 by omega)]

end ThermalCrystals.PhysicalBoundary
