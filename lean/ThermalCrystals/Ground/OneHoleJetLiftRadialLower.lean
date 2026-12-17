import ThermalCrystals.Ground.OneHoleJetLiftRadialCost
import ThermalCrystals.Ground.DyadicAssemblyRates

/-! # The lower terms in the radial forcing are paid by the chart law

On the half-width support the increment vanishes linearly with the tag
radius. Thus the normalization term d/r and the logarithmic derivative of
the gauge use just one additional field power, without any derivative of
the chart column.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private weight_source_sq weight_source_point from ThermalCrystals.Ground.OneHoleJetLiftForcing
attribute [local instance] InnerProductSpace.complexToReal

private theorem radial_scalar_sq {r R K κ : ℝ} (d : ℕ) (hr : 0 < r)
    (hrR : r ≤ R) (hK : 0 ≤ K) :
    |(d : ℝ)/r - κ|^2 * (K*r)^2 ≤ ((d + |κ| * R)*K)^2 := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (|(d : ℝ)/r| + |κ|) * (K*r) :=
      mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
    _ = (d + |κ| * r)*K := by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hr.le), mul_comm K r,
        ← mul_assoc, add_mul, div_mul_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrR (abs_nonneg _))) hK

-- Keep the negative sign inside the gate so the increment is exactly
-- the source with scalar shift zero.
private theorem radial_power_sq {S : Lattice} {n : ℕ} (z : Cell) (r : ℝ) (m : ℕ)
    (W T U : Rep n) (C : ℝ)
    (cost : ∀ t, oneHoleSmoothRep z r n t ≠ 0 → |W t * (0 - U t)| ≤ C * T t)
    (P : ColumnSpace S n) :
    ‖-oneHoleLiftGateMap S z r W m (columnMult S U P)‖^2 ≤
      C^2 * ‖columnMult S T (oneHoleSmoothMask S n z r P)‖^2 := by
  have paid := weight_source_sq W T (oneHoleSmoothRep z r n) U 0 C cost P
  simp only [Complex.ofReal_zero, zero_smul, zero_sub] at paid
  rw [← map_neg (oneHoleLiftGateMap S z r W m) (columnMult S U P)]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (oneHole_lift_power_contract z r W m (-(columnMult S U P))) 2).trans ?_
  rw [gateCLM_apply, oneHoleSmoothMask_eq_columnMult, oneHoleSmoothMask_eq_columnMult]
  exact paid

/-- The derivative-free part of the three-dimensional radial row. -/
theorem oneHole_lift_radial_lower {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hRo : R ≤ r_obs / 4) (d p q m : ℕ) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let W := E.oneHoleWeightRep η hη c r_obs p q
      let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+2)).restrictScalars ℝ
      let b₀ := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      let κ := oneHoleCuspRate Z d
      ∀ u : Column 3 (ColumnSpace S n),
        (∀ᵐ x ∂volume, x ∈ ball 0 R →
          u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b₀ (E.chartColumn c x)))) →
        (∫⁻ x in ball (0 : Phys) R, ‖((d : ℝ)/‖x‖ - κ) • u x‖ₑ ^ 2) ≤ ENNReal.ofReal B := by
  obtain ⟨J,L₁,hJ,inc⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  obtain ⟨C,L₂,hC,mass⟩ := oneHole_lift_half_moments M c hc hδ η hη hr hfit hclear
    (p+1) (p+1) q le_rfl R
  let D := (d + |oneHoleCuspRate Z d| * R)*J
  refine ⟨D^2 * C, max L₁ L₂, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro l hl hL E S n z W K b₀ κ u rep
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
  let r := δ / 2 / (l : ℝ)
  let b := oneHoleSmoothMask S n z r
  let T := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
  have mx : (∫⁻ x in ball (0 : Phys) R, ENNReal.ofReal
      (‖columnMult S T (b (E.chartColumn c x))‖ ^ 2)) ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) (mass l hl h₂ E)
    apply lintegral_congr
    intro x
    rw [ofReal_norm_columnMult_sq]
    apply lintegral_congr
    intro t
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    dsimp only [T]
    rw [E.oneHoleWeightRep_apply, Real.rpow_natCast, Real.rpow_natCast, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm (p+1) 2, mul_comm q 2]
  rw [ENNReal.ofReal_mul (sq_nonneg D)]
  refine le_trans ?_ (mul_le_mul' le_rfl mx)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae rep,
    ae_restrict_of_ae (volume.ae_ne (0 : Phys))] with x hx e ne
  let P := b₀ (E.chartColumn c x)
  let U := E.oneHoleIncrementRep η hη c x
  have hrx := mem_ball_zero_iff.mp hx
  have hwidth : 0 < δ / 4 / (l : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr (show 0 < l from hl))
  have erase : b P = b (E.chartColumn c x) := by
    dsimp only [b,P,b₀,r]
    rw [show δ / 2 / (l : ℝ) = 2 * (δ / 4 / (l : ℝ)) by ring]
    exact oneHoleSmoothMask_padded S n z hwidth _
  have scalar (t : SectorConfig n) (ht : oneHoleSmoothRep z r n t ≠ 0) :
      |W t * (0 - U t)| ≤ J * ‖x‖ * T t := by
    have point := weight_source_point E c η hη r_obs p q t
      (show |(0 : ℝ)| ≤ 0 by simp) hJ (le_refl ‖x‖)
      (inc l hl h₁ E t ht x (hrx.trans_le hRo))
    simpa only [zero_add] using point
  have paid : ‖u x‖^2 ≤ (J * ‖x‖)^2 * ‖columnMult S T (b (E.chartColumn c x))‖^2 := by
    rw [e hx, ← erase]
    exact radial_power_sq z r (m+2) W T U (J * ‖x‖) scalar P
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul,Real.norm_eq_abs,mul_pow]
  refine (mul_le_mul_of_nonneg_left paid (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (radial_scalar_sq (κ := κ) d (norm_pos_iff.mpr ne) hrx.le hJ) (sq_nonneg _)

open DyadicAssembly
open private DyadicAssembly.eNorm_sq_add_le from ThermalCrystals.Ground.DyadicAssemblyRates

private theorem radial_corrected_mass {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (d : ℕ) (κ : ℝ) (u : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i))
    {R A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (rad : (∫⁻ x in ball (0 : Phys) R, ‖radialGradientField (fun i => du i) x‖ₑ^2) ≤ ENNReal.ofReal A)
    (lower : (∫⁻ x in ball (0 : Phys) R, ‖((d : ℝ)/‖x‖ - κ) • u x‖ₑ^2) ≤ ENNReal.ofReal B) :
    (∫⁻ x in ball (0 : Phys) R, ‖oneHoleRadialRow d κ u du x‖ₑ^2) ≤
      ENNReal.ofReal (2*(A+B)) := by
  let v := radialGradientField (fun i => ⇑(du i))
  let t := parentPrimaryPole (d : ℝ) u - κ • u
  have hv : MemLp v 2 volume := radialGradientField_memLp fun i => Lp.memLp (du i)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),ENNReal.ofReal_add hA hB,
    ENNReal.ofReal_ofNat]
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add rad lower))
  rw [← lintegral_add_left' (hv.aestronglyMeasurable.restrict.eNorm.pow_const 2),
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (jetColumn v) t),
    ae_restrict_of_ae (jetColumn_ae hv),
    ae_restrict_of_ae (Lp.coeFn_sub (parentPrimaryPole (d : ℝ) u) (κ • u)),
    ae_restrict_of_ae (parentPrimaryPole_ae (d : ℝ) u du weak),
    ae_restrict_of_ae (Lp.coeFn_smul κ u)] with x h r s e k
  have sub : oneHoleRadialRow d κ u du x = v x + -(((d : ℝ)/‖x‖ - κ) • u x) := by
    change (jetColumn v - t : Column 3 H) x = _
    rw [h,Pi.sub_apply,r]
    dsimp only [t]
    rw [s,Pi.sub_apply,e,k,Pi.smul_apply,sub_smul,div_eq_mul_inv,mul_smul,sub_eq_add_neg]
  rw [sub]
  simpa only [eNorm_neg] using
    DyadicAssembly.eNorm_sq_add_le (v x) (-(((d : ℝ)/‖x‖ - κ) • u x))

/-- Exact remaining input for one derivative of the full force. Only the
radial part of the physical gradient is charged to the new budget A. -/
theorem oneHole_lift_higher_forcing_of_radial_gradient {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : 0 < R) (hRo : R ≤ r_obs / 4) (shift D : ℝ) (d p q m : ℕ)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+2)).restrictScalars ℝ
        ∀ a χ w F, OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F →
          ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R → (∀ X, |φ X| ≤ D) →
            (∀ i X, |cutDeriv i φ X| ≤ D) → (∀ i j X, |cutDeriv j (cutDeriv i φ) X| ≤ D) →
            let b := oneHoleSmoothMask S (spectators M l) z (δ / 4 / (l : ℝ))
            ∀ (u : Column 3 (ColumnSpace S (spectators M l)))
              (du : Fin 3 → Column 3 (ColumnSpace S (spectators M l))),
              HasHilbertWeakGradientN u (fun i => du i) →
              (∀ᵐ x ∂volume, x ∈ ball 0 R →
                u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x)))) →
              (∫⁻ x in ball (0 : Phys) R, ‖radialGradientField (fun i => du i) x‖ₑ ^ 2) ≤ ENNReal.ofReal A →
              ∃ dg : Fin (2*d+3) → Column (2*d+3) (ColumnSpace S (spectators M l)),
                HasHilbertWeakGradientN (tagMaskedColumn φ K
                  (originalDriftForcing I (oneHoleCuspRate Z d) (⇑F) w)) (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ B := by
  refine Exists.elim (oneHole_lift_radial_lower M c hc hδ η hη hr hfit hclear hRo d p q m)
    (fun C byLower => ?_)
  refine Exists.elim byLower (fun L₀ lower => ?_)
  have hAC : 0 ≤ 2*(A+C) := mul_nonneg (by norm_num) (add_nonneg hA lower.1)
  refine Exists.elim (oneHole_lift_higher_forcing_of_radial M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q m hAC) (fun B byForce => ?_)
  refine Exists.elim byForce (fun L₁ force => ?_)
  refine ⟨B,max L₀ L₁,force.1,?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode φ inside hφ hdφ hddφ b u du weak rep rad
  have limits := max_le_iff.mp hL
  have cost := lower.2 l hl limits.1 E u rep
  have total := radial_corrected_mass d (oneHoleCuspRate Z d) u du weak hA lower.1 rad cost
  exact force.2 l hl limits.2 E g Q a χ w F mode φ inside hφ hdφ hddφ u du weak rep total

end ThermalCrystals.Ground
