import ThermalCrystals.Ground.G1RungTwoPhysicalRowsStatements
import ThermalCrystals.Ground.G1PhysicalT2Band
import ThermalCrystals.Ground.G1RungTwoFactor

/-! # Pay for the receiver symbol before taking the weighted shell sum -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary ColumnEngine Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S ncol

/-- Use one more field power in the existing 2B (`twoHole_conormal_tail_2B_statement`) cell. This keeps the
same constant for each weight and depth, even on the unsubtracted tail. -/
theorem g1_rungTwo_weighted_rows :
  ∀ {hN : 2 ≤ M.q * l ^ 3} {c R : Phys} {Z ζ : ℝ} {m₀ j₀ : ℕ}
    {q_max ε δ r s r_obs : ℝ} {η : NeutralSmear} {ρ C_shift C : ℝ},
    TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C l hl E hN →
    0 ≤ C → 1 ≤ q_max → ∀ k ≤ m₀, ∀ i ≤ 3, ∀ w : TwoHoleWeightW1,
    let A (d : ℕ) (z : Phys × Phys) : K := if d < k then E.g1GaugedBand hN c R ζ d z
      else E.twoHoleGaugedAngularTail hN c R ζ k z
    let W := E.twoHoleWeightMul η c R Z ζ (r_obs + ρ) (1 + w.exponents.1) w.exponents.2
    let J := E.twoHoleDepthSmoothMask c R δ (i+1)
    Nonempty (∀ d : Fin (k+1), G1RungTwoRawRows (fun z => J (W (A d z))) j₀ d r s ε C) := by
  classical
  intro hN c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C h2B hC hqmax k hk i hi w A W J
  suffices hrows : ∀ d : Fin (k+1),
      Nonempty (G1RungTwoRawRows (fun z => J (W (A d z))) j₀ d r s ε C) from
    ⟨fun d => Classical.choice (hrows d)⟩
  intro d
  by_cases hd : d.val < k
  · have hband := @g1_physical_T2_band_holds Λ M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ
      C_shift C l hl E hN h2B hC hqmax d.val (hd.le.trans hk) i hi w
    rcases hband with ⟨u, hb, hy, hM, hD⟩
    refine ⟨{ row := u, base := ?_, receiver := hy, mass := hM, conormal := hD }⟩
    filter_upwards [hb] with z hz hx hyz
    simpa only [A, hd, if_true] using hz hx hyz
  · have hdk : d.val = k := by
      have hd' : d.val < k + 1 := d.isLt
      omega
    rcases h2B with ⟨g, Q, rows, hSphere⟩
    have hp0 : 0 ≤ 1 + w.exponents.1 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
    have hp2 : 1 + w.exponents.1 ≤ 2 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
    have hq0 : 0 ≤ w.exponents.2 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
    have hq : w.exponents.2 ≤ q_max := by
      have : w.exponents.2 ≤ 1 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
      exact this.trans hqmax
    have htail := rows k (hk.trans (Nat.le_succ m₀)) (i+1) (by omega)
      (1 + w.exponents.1) w.exponents.2 hp0 hp2 hq0 hq
    rcases htail with ⟨u, q, hb, hEval, hD, hy, hT1, hM⟩
    refine ⟨{ row := u, base := ?_, receiver := hy, mass := ?_, conormal := ?_ }⟩
    · filter_upwards [hb] with z hz hx hyz
      simpa only [A, hd, if_false] using hz hx hyz
    · intro σ w hσ hw t ht htr _ B
      obtain ⟨hu,hq,hbound⟩ := hM σ w hσ hw t ht htr
      refine ⟨hu, ?_⟩
      have hi := hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      have hiq := (hq.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul (t ^ 2)
      have hscale : 0 ≤ t ^ (-(3 : ℝ)) := Real.rpow_nonneg ht.le _
      have hle := mul_le_mul_of_nonneg_left
        (integral_mono hi (hi.add hiq) fun z =>
          le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hscale
      rw [hdk]
      refine (hle.trans hbound).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
    · intro σ w V hσ hw t ht htr
      have hsub : g1RungTwoAnnulus t ⊆ ball (0 : Phys) r \ {0} := by
        rintro x ⟨hlo,hhi⟩
        refine ⟨mem_ball_zero_iff.mpr (hhi.trans_le (by linarith)), ?_⟩
        intro hz
        have hx0 : x = 0 := hz
        rw [hx0, norm_zero] at hlo
        linarith
      filter_upwards [hD w hw σ V hσ] with y hyz
      intro φ hφ hφc hs
      exact hyz φ hφ hφc (hs.trans hsub)

/-- The extra payment factors through any normalized receiver symbol.
Only exact equalities use fixed-cell boundedness. No norm of the weight
enters the shell budget. -/
theorem g1_rungTwo_weight_transfer (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o u : ℝ) (w : TwoHoleWeightW1) (b : ColumnIndex' ncol → ℝ)
    (hb : BddSymbol b) (v : K) :
    let J := E.twoHolePhysicalSmoothMask c R u
    let W := E.twoHoleWeightW1Mul η c R Z ζ o w
    let F := E.twoHoleWeightMul η c R Z ζ o 1 0
    let Wp := E.twoHoleWeightMul η c R Z ζ o (1+w.exponents.1) w.exponents.2
    spectatorMul' S ncol b (J (Wp v)) = W (spectatorMul' S ncol b (J (F v))) ∧
      J (W v) = W (J v) := by
  intro J W F Wp
  let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) (u/(l:ℝ)) ncol
  have hj : BddSymbol j := ⟨measurable_twoHoleSmooth _ _ _ _, 1, abs_twoHoleSmooth_le _ _ _ _⟩
  let f := E.twoHoleFieldSymbol η c R Z ζ o
  let a := fun p => f p ^ w.exponents.1 * E.twoHoleCountSymbol c R p ^ w.exponents.2
  have bdd (e q : ℝ) : BddSymbol (fun p => f p ^ e * E.twoHoleCountSymbol c R p ^ q) := by
    let rep := E.twoHoleWeightRep η hη c R Z ζ o e q
    change BddSymbol (fun p : ColumnIndex' ncol => rep p.2.2.2)
    exact ⟨rep.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)),
      ‖rep‖, fun p => by simpa only [Real.norm_eq_abs] using rep.norm_coe_le_norm p.2.2.2⟩
  have ha : BddSymbol a := bdd _ _
  have hf : BddSymbol f := by simpa only [Real.rpow_one,Real.rpow_zero,mul_one] using bdd 1 0
  have eqF : F = spectatorMul' S ncol f := by
    simp only [F,twoHoleWeightMul,Real.rpow_one,Real.rpow_zero,mul_one,f]
  have eqp : Wp = W.comp F := by
    rw [eqF]
    change spectatorMul' S ncol (fun p => f p ^ (1+w.exponents.1) *
        E.twoHoleCountSymbol c R p ^ w.exponents.2) =
      (spectatorMul' S ncol a).comp (spectatorMul' S ncol f)
    rw [← spectatorMul'_mul ha hf]
    congr 1
    funext p
    have hfp : 0 < f p := zero_lt_one.trans_le (E.one_le_twoHoleFieldFn η c R Z ζ o _)
    rw [Real.rpow_add hfp,Real.rpow_one,Pi.mul_apply]
    unfold a
    ring
  have gate (z : K) : J (W z) = W (J z) := spectatorMul'_comm hj ha z
  refine ⟨?_,gate v⟩
  rw [eqp,ContinuousLinearMap.comp_apply,gate]
  exact spectatorMul'_comm hb ha _

end ThermalCrystals.Ground.GroundCell
