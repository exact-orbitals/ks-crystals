module

public import ThermalCrystals.Ground.AngularWeight

/-! # Coercivity and the fixed outer-annulus mass in the angular estimate -/

@[expose] public noncomputable section
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Remaining coercivity after absorbing the radial weight derivative. Here `b=k+1/2`
is the sharp Hardy constant before squaring and `a<b` is the weight exponent. -/
def angularSurplus (a b : ℝ) := min ((b-a)/(4*b)) (min ((b-a)*b/4) (1/4))

theorem angularSurplus_pos {a b : ℝ} (hb : 0 < b) (hab : a < b) : 0 < angularSurplus a b := by
  unfold angularSurplus
  have h : 0 < b-a := sub_pos.mpr hab
  positivity

private theorem surplus_coercive {a b X P : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (hP : 0 ≤ P) (hH : b^2*P ≤ X) :
    angularSurplus a b*(X+P) ≤ X/2-a*b*P/2 := by
  let c := angularSurplus a b
  have hX : 0 ≤ X := (mul_nonneg (sq_nonneg _) hP).trans hH
  have hc₁ : c ≤ (b-a)/(4*b) := min_le_left _ _
  have hc₂ : c ≤ (b-a)*b/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hba : 0 ≤ b-a := (sub_pos.mpr hab).le
  have haux : (b-a)*b/4*P ≤ (b-a)/(4*b)*X := by
    have hin := mul_le_mul_of_nonneg_left hH (div_nonneg hba (by positivity : 0 ≤ 4*b))
    convert hin using 1
    field_simp
  have hmain := mul_nonneg (div_nonneg ha (by positivity : 0 ≤ 2*b)) (sub_nonneg.mpr hH)
  change c*(X+P) ≤ _
  calc c*(X+P) ≤ (b-a)/(4*b)*X + (b-a)/(4*b)*X := by
         rw [mul_add]
         exact add_le_add (mul_le_mul_of_nonneg_right hc₁ hX) ((mul_le_mul_of_nonneg_right hc₂ hP).trans haux)
       _ ≤ _ := by field_simp at hmain ⊢; nlinarith

private theorem young_root {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (L : ℝ) {c : ℝ} (hc : 0 < c) :
    L*Real.sqrt x*Real.sqrt y ≤ c*x + L^2/(4*c)*y := by
  have h := sq_nonneg (2*c*Real.sqrt x - L*Real.sqrt y)
  have hx' := Real.sq_sqrt hx
  have hy' := Real.sq_sqrt hy
  apply (mul_le_mul_iff_right₀ (show 0 < 4*c by positivity)).mp
  field_simp
  nlinarith only [h, congrArg ((4*c^2)*·) hx',congrArg (L^2*·) hy']

/-- Uniform real estimate for the tested equation. `X,P,Y,Q` are the x-gradient,
inverse-radius, y-gradient and form energies. `outer` is the unweighted local mass on
`r ≥ ρ`; `lower` is the sum over degrees strictly below the target. All constants and
`ρ` are chosen before the tested column or the regularization parameter. -/
theorem angularEnergy_coercive {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b)
    (Z ζ shift L : ℝ) (hshift : 0 ≤ shift) : ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ C ∧
      ∀ X P Y Q mass outer lower cost : ℝ,
      0 ≤ P → 0 ≤ Y → 0 ≤ Q → 0 ≤ mass → 0 ≤ outer → 0 ≤ lower → 0 ≤ cost →
      b^2*P ≤ X → mass ≤ ρ^2*P + ρ^(-2*a)*outer →
      X/2+Y/2+Q ≤ a*b*P/2 + cost + shift*mass + Z*Real.sqrt P*Real.sqrt mass +
        ζ*Real.sqrt Y*Real.sqrt mass + L*Real.sqrt Q*Real.sqrt lower →
      X+P+Y+Q ≤ C*(cost+outer+lower) := by
  let c := angularSurplus a b
  have hc : 0 < c := angularSurplus_pos hb hab
  have hc4 : c ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  let K := shift+Z^2/c+ζ^2
  have hK : 0 ≤ K := add_nonneg (add_nonneg hshift (div_nonneg (sq_nonneg _) hc.le)) (sq_nonneg _)
  let ρ := min 1 (c/(4*(1+K)))
  have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hsmall : K*ρ^2 ≤ c/4 := by
    have h' := (le_div_iff₀ (by positivity : 0 < 4*(1+K))).mp (min_le_right (1:ℝ) (c/(4*(1+K))))
    change ρ*(4*(1+K)) ≤ c at h'
    nlinarith [mul_nonneg (mul_nonneg hK hρ.le) (sub_nonneg.mpr hρ1)]
  let B := 1+K*ρ^(-2*a)+L^2/2
  have hO := Real.rpow_pos_of_pos hρ (-2*a)
  have hB : 1 ≤ B := by dsimp [B]; linarith [mul_nonneg hK hO.le,sq_nonneg L]
  refine ⟨ρ,2*B/c,hρ,hρ1,(div_nonneg (by linarith) hc.le),?_⟩
  intro X P Y Q M O D E hP hY hQ hM hO' hD hE hHardy hlocal hweak
  have hx := surplus_coercive ha hb hab hP hHardy
  change c*(X+P) ≤ _ at hx
  have hX : 0 ≤ X := (mul_nonneg (sq_nonneg _) hP).trans hHardy
  have hpole := young_root hP hM Z (show 0 < c/4 by positivity)
  have hdrift := young_root hY hM ζ (by norm_num : (0:ℝ) < 1/4)
  have hlow := young_root hQ hD L (by norm_num : (0:ℝ) < 1/2)
  norm_num at hdrift hlow
  rw [show 4*(c/4) = c by ring] at hpole
  have hmass : K*M ≤ c/4*P+K*ρ^(-2*a)*O := by
    calc K*M ≤ K*(ρ^2*P+ρ^(-2*a)*O) := mul_le_mul_of_nonneg_left hlocal hK
         _ ≤ _ := by rw [mul_add,←mul_assoc,←mul_assoc]; gcongr
  have hsum : c/2*(X+P+Y+Q) ≤ E + K*ρ^(-2*a)*O + L^2/2*D := by
    dsimp only [K] at hmass ⊢
    nlinarith [mul_nonneg hc.le hX, mul_nonneg (sub_nonneg.mpr hc4) hY,
      mul_nonneg (sub_nonneg.mpr hc4) hQ]
  have hDO : K*ρ^(-2*a) ≤ B := by dsimp [B]; linarith [sq_nonneg L]
  have hDD : L^2/2 ≤ B := by dsimp [B]; linarith [mul_nonneg hK hO.le]
  have hmaj : E + K*ρ^(-2*a)*O + L^2/2*D ≤ B*(E+O+D) := by
    have h1 := mul_le_mul_of_nonneg_right hB hE
    nlinarith [mul_le_mul_of_nonneg_right hDO hO',mul_le_mul_of_nonneg_right hDD hD]
  have hEnergyBound := hsum.trans hmaj
  rw [div_mul_eq_mul_div,(le_div_iff₀ hc)]
  linarith

end ThermalCrystals.Ground.ColumnRegularity
