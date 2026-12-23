module

public import ThermalCrystals.Ground.TwoHolePositiveChart

/-! # Uniform equivalence of two-hole forms on the joint chart -/

@[expose] public noncomputable section
open Set Metric MeasureTheory
namespace ThermalCrystals.Ground
open Interacting
namespace GroundCell

/-- The exact positive forms at any two allowed tag positions are uniformly
equivalent on the same exterior domain. The constants precede the supercell, ensemble,
its spectral decomposition, and the exterior form vector. -/
theorem exists_twoHole_form_comparison {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c ≠ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ D ≥ (1:ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) {n : ℕ} (hN : M.q*l^3=n+2)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
    let L := Λ.supercell l hl
    let X := greenProjection L c
    let Y := greenProjection L R
    ∀ v : ColumnSpace' L n, TwoHoleFormDomain X Y (δ/(l:ℝ)) v →
    let Q (x y : Phys) := E.twoHoleRegularForm hN g X Y (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) x y v + C*‖v‖^2
    ∀ x y x' y' : Phys, ‖x‖≤a → ‖y‖≤a → ‖x'‖≤a → ‖y'‖≤a →
      ‖v‖^2 ≤ Q x y ∧ Q x y ≤ D * Q x' y' := by
  obtain ⟨d,hd,chart⟩ := exists_twoHole_positive_chart M hne
  refine ⟨d,hd,?_⟩
  intro δ hδ small
  obtain ⟨a,ha,C,hC,L₀,phys⟩ := chart δ hδ small
  obtain ⟨H,hH,comp⟩ := exists_radial_reproduction_harnack ha
  let b := 2*Real.pi/(3*Λ.vol)
  let a' := a/8
  have hp : 0 ≤ b := by dsimp [b]; positivity [vol_pos Λ]
  have hk : 0 ≤ b*(2*a'^2) := mul_nonneg hp (by positivity)
  have hH₂ : 1 ≤ H*H := by nlinarith [sq_nonneg (H-1)]
  have hmul := one_le_mul_of_one_le_of_one_le hH₂ (show 1 ≤ 1+b*(2*a'^2) by linarith)
  refine ⟨a',by dsimp [a'];positivity,C,hC,H*H*(1+b*(2*a'^2)),hmul,L₀,?_⟩
  intro l hl large E n hN g L X Y v hv Q x y x' y' hx hy hx' hy'
  let F (x y : Phys) := E.twoHoleHarmonicForm hN g X Y C x y v
  obtain ⟨lb,r₁,r₂⟩ := phys l hl large E hN g v hv
  have small' : a'<a := by dsimp [a'];linarith
  have h₁ := comp _ (r₁ y (hy.trans_lt small')) x x' hx hx'
  have h₂ := comp _ (r₂ x' (hx'.trans_lt small')) y y' hy hy'
  change F x y ≤ H*F x' y at h₁
  change F x' y ≤ H*F x' y' at h₂
  have he (s t : Phys) : F s t = Q s t + (2*Real.pi/(3*L.vol))*‖v‖^2*(‖s‖^2+‖t‖^2) := rfl
  have hz : 0 ≤ 2*Real.pi/(3*L.vol) := by positivity [vol_pos L]
  have hlt : 2*Real.pi/(3*L.vol) ≤ b := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity [vol_pos Λ])
    have hll : 1 ≤ (l:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hl)
    have vge := mul_le_mul_of_nonneg_right hll (vol_pos Λ).le
    change 3*Λ.vol ≤ 3*(Λ.supercell l hl).vol
    rw [supercell_volume]
    linarith
  have mass := lb x' y' (hx'.trans_lt small') (hy'.trans_lt small')
  change ‖v‖^2 ≤ Q x' y' at mass
  have term : (2*Real.pi/(3*L.vol))*‖v‖^2*(‖x'‖^2+‖y'‖^2) ≤ b*(2*a'^2)*Q x' y' := by
    calc _ ≤ (b*Q x' y')*(2*a'^2) := mul_le_mul
           (mul_le_mul hlt mass (sq_nonneg _) hp)
           (by nlinarith [sq_le_sq' (by linarith [norm_nonneg x'] : -a' ≤ ‖x'‖) hx',
             sq_le_sq' (by linarith [norm_nonneg y'] : -a' ≤ ‖y'‖) hy'])
           (by positivity) (mul_nonneg hp ((sq_nonneg _).trans mass))
         _ = _ := by ring
  refine ⟨lb x y (hx.trans_lt small') (hy.trans_lt small'),?_⟩
  calc Q x y ≤ F x y := by rw [he]; exact le_add_of_nonneg_right (by positivity)
       _ ≤ H*(H*F x' y') := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by linarith))
       _ ≤ H*H*((1+b*(2*a'^2))*Q x' y') := by
         rw [← mul_assoc]
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         rw [he]
         linarith
       _ = _ := by ring

end GroundCell
end ThermalCrystals.Ground
