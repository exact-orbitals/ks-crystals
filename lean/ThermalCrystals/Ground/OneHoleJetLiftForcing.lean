import ThermalCrystals.Ground.OneHoleJetLiftIncrement
import ThermalCrystals.Ground.OneHoleJetLiftMoments
import ThermalCrystals.Ground.OneHoleJetLiftProjection

/-! # Weighted forcing on the physical quarter-width row

The displacement costs one field power. The estimate uses the same shift,
smear and centre as the physical row, and holds already on the half-width
mask. Any contraction of that weighted gate has the same bound.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

private theorem weight_source_sq {S : Lattice} {n : ℕ} (W T b U : Rep n)
    (κ C : ℝ) (cost : ∀ t, b t ≠ 0 → |W t * (κ - U t)| ≤ C * T t)
    (v : ColumnSpace S n) :
    ‖columnMult S W (columnMult S b ((κ : ℂ) • v - columnMult S U v))‖ ^ 2 ≤
      C ^ 2 * ‖columnMult S T (columnMult S b v)‖ ^ 2 := by
  let V : Rep n := ⟨fun t => κ - U t, continuous_const.sub U.continuous⟩
  have mult : (κ : ℂ) • v - columnMult S U v = columnMult S V v := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((κ : ℂ) • v) (columnMult S U v), Lp.coeFn_smul (κ : ℂ) v,
      columnMult_ae U v, columnMult_ae V v] with t e h a f
    rw [e, Pi.sub_apply, h, Pi.smul_apply, a, f, smul_eq_mul]
    change (κ : ℂ) * v t - _ = ((κ - U t.2.2 : ℝ) : ℂ) * v t
    rw [Complex.ofReal_sub, sub_mul]
  have pt (t : SectorConfig n) :
      ((W * (b * V)) t) ^ 2 ≤ C ^ 2 * ((T * b) t) ^ 2 := by
    change (W t * (b t * (κ - U t))) ^ 2 ≤ C ^ 2 * (T t * b t) ^ 2
    by_cases h : b t = 0
    · simp [h]
    have e := pow_le_pow_left₀ (abs_nonneg _) (cost t h) 2
    rw [sq_abs] at e
    calc
      _ = (W t * (κ - U t)) ^ 2 * b t ^ 2 := by ring
      _ ≤ (C * T t) ^ 2 * b t ^ 2 := mul_le_mul_of_nonneg_right e (sq_nonneg _)
      _ = _ := by ring
  have bound := columnMult_sum_sq_le_of_pointwise (S := S) (ι := Unit)
    (fun _ => W * (b * V)) (T * b) (C := C ^ 2)
    (fun t => by simpa only [Finset.univ_unique, Finset.sum_singleton] using pt t) v
  rw [mult]
  simpa only [Finset.univ_unique, Finset.sum_singleton, columnMult_gate_mul] using bound

private theorem weight_source_point {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs : ℝ) (p q : ℕ) (t : SectorConfig (spectators M l)) {κ B K R : ℝ}
    (hκ : |κ| ≤ B) (hK : 0 ≤ K) {x : Phys} (hx : ‖x‖ ≤ R)
    (inc : |E.oneHoleIncrementRep η hη c x t| ≤
      K * ‖x‖ * E.oneHoleFieldFn η c r_obs (fun i => (t i).1)) :
    |E.oneHoleWeightRep η hη c r_obs p q t * (κ - E.oneHoleIncrementRep η hη c x t)| ≤
      (B + K * R) * E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q t := by
  let F := E.oneHoleFieldFn η c r_obs (fun i => (t i).1)
  let W := E.oneHoleWeightRep η hη c r_obs p q t
  have hF : 1 ≤ F := E.one_le_oneHoleFieldFn η c r_obs _
  have hW : 0 ≤ W := (E.oneHoleWeightRep_le_half η hη c r_obs p q t).1
  have step : E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q t = W * F := by
    dsimp only [W,F]
    rw [E.oneHoleWeightRep_apply, E.oneHoleWeightRep_apply, Real.rpow_natCast,
      Real.rpow_natCast, Real.rpow_natCast, pow_succ]
    ring
  have e : |κ - E.oneHoleIncrementRep η hη c x t| ≤ (B + K * R) * F := by
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact hκ.trans (le_mul_of_one_le_right ((abs_nonneg _).trans hκ) hF)
    · exact inc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hK)
        (zero_le_one.trans hF))
  rw [step, abs_mul, abs_of_nonneg hW, mul_left_comm (B + K * R) W F]
  exact mul_le_mul_of_nonneg_left e hW

/-- Uniform squared mass of the unprojected regular forcing, with the
quarter-width representative and the half-width gate. The shift is chosen
before the cell, as in the exterior realization. -/
theorem oneHole_lift_regular_mass {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : R ≤ r_obs / 4) (shift : ℝ) (p q : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let κ := shift + oneHoleNuclearPart M l hl g z 0
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let b := oneHoleSmoothMask S n z (δ / 2 / (l : ℝ))
        ∀ P A : Column 3 (ColumnSpace S n),
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)) →
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            A x = (κ : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x)) →
          (∫⁻ x in ball (0 : Phys) R, ‖gateCLM S n W (b (A x))‖ₑ ^ 2) ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, L₀, nuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  obtain ⟨K, L₁, hK, inc⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  obtain ⟨C, L₂, hC, mass⟩ := oneHole_lift_half_moments M c hc hδ η hη hr hfit hclear
    (p+1) (p+1) q le_rfl R
  let D := |shift| + B + K * R
  refine ⟨D ^ 2 * C, max L₀ (max L₁ L₂), mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro l hl hL E g S n z κ W b P A read act
  obtain ⟨h₀,h₁,h₂⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l by simpa only [max_le_iff] using hL)
  have hκ : |κ| ≤ |shift| + B :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl h₀ E.cell.green_eq g))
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
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae read,
    ae_restrict_of_ae act] with x hx hrx hax
  have hwidth : 0 < δ / 4 / (l : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr (show 0 < l from hl))
  have erase : b (P x) = b (E.chartColumn c x) := by
    rw [hrx hx]
    dsimp only [b]
    rw [show δ / 2 / (l : ℝ) = 2 * (δ / 4 / (l : ℝ)) by ring]
    exact oneHoleSmoothMask_padded S n z hwidth _
  have paid := weight_source_sq W T (oneHoleSmoothRep z (δ / 2 / (l : ℝ)) n)
    (E.oneHoleIncrementRep η hη c x) κ D
    (fun t ht => weight_source_point E c η hη r_obs p q t hκ hK (mem_ball_zero_iff.mp hx).le
      (inc l hl h₁ E t ht x ((mem_ball_zero_iff.mp hx).trans_le hR))) (P x)
  rw [gateCLM_apply, hax hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← erase]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [b]
  rw [oneHoleSmoothMask_eq_columnMult, oneHoleSmoothMask_eq_columnMult]
  exact paid

/-- Volume-uniform regular input of the original drift forcing, before
the drift and mass terms are added. The same estimate covers both the
target gate and the half-width gate, with no derivative of the source. -/
theorem oneHole_lift_projected_forcing {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : R ≤ r_obs / 4) (shift : ℝ) (d p q : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let κ := shift + oneHoleNuclearPart M l hl g z 0
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let b := oneHoleSmoothMask S n z (δ / 2 / (l : ℝ))
        ∀ (P A : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN P (fun i => du i) →
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            P x = oneHoleSmoothMask S n z (δ / 4 / (l : ℝ)) (E.chartColumn c x)) →
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            A x = (κ : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x)) →
          ∀ T : ColumnSpace S n →L[ℂ] ColumnSpace S n,
            (∀ v, ‖T v‖ ≤ ‖gateCLM S n W (b v)‖) →
            ∀ (a : Fin (2*d+1)) (χ : Cutoff (2*d+3)),
              (∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1) →
              ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R → ∀ D : ℝ, (∀ X, |φ X| ≤ D) →
                let reg := jetColumn (fun X : PartialWaveSpace d =>
                  normalizedRealMode d a (parentPrimaryPole Z P + A) X -
                    (Z / ‖X‖) • (‖X‖⁻¹ ^ d • angCoeff ⟨d,a⟩ P ‖X‖))
                let F := cuspSourceColumn (oneHoleCuspRate Z d) χ reg
                ‖cutColumn φ ((T.restrictScalars ℝ).compLpL 2 volume F)‖ ^ 2 ≤ D ^ 2 * C := by
  obtain ⟨B,L,hB,mass⟩ := oneHole_lift_regular_mass M c hc hδ η hη hr hfit hclear hR shift p q
  refine ⟨(partialWaveArea d).toReal * Real.exp (oneHoleCuspRate Z d * R) ^ 2 * B,
    L, by positivity, ?_⟩
  intro l hl hL E g S n z κ W b P A du weak read act T dom a χ plateau φ inside D hφ
  have bnd : (∫⁻ x in ball (0 : Phys) R, ‖T (A x)‖ₑ ^ 2) ≤ ENNReal.ofReal B := by
    refine le_trans (lintegral_mono fun x => ?_) (mass l hl hL E g P A read act)
    rw [← ofReal_norm, ← ofReal_norm]
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (dom (A x))) 2
  intro reg F
  have pole : reg = jetColumn (normalizedRealMode d a A) :=
    oneHole_lift_remove_pole Z P A du weak d a
  let cost (r : Column (2*d+3) (ColumnSpace S n)) : ℝ :=
    ‖cutColumn φ ((T.restrictScalars ℝ).compLpL 2 volume
      (cuspSourceColumn (oneHoleCuspRate Z d) χ r))‖ ^ 2
  exact (congrArg cost pole).trans_le
    (oneHole_lift_projected_cut_le Z hc.charge_nonneg A T d a hB bnd χ plateau φ inside hφ)

end ThermalCrystals.Ground
