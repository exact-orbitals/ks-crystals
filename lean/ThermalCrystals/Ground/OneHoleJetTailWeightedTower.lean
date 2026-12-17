import ThermalCrystals.Ground.OneHoleJetTailWeightReps
import ThermalCrystals.Ground.OneHoleJetTailWeightedBase
import ThermalCrystals.Ground.OneHoleJetLiftStatements

/-! # The weighted one-tag tower

`oneHole_weighted_tower_of_data` gives the weighted one-tag tower for given observation data
with weighted chart moments. Pad `j` of the tower carries the gate `b_{w_j} · W_j`, the one-hole smooth mask at
width `w_j = 2^{N+2+(P-j)} δ / l` times the weight `W_j = 𝔐^a 𝔖^{b+j/2}`. The theorem gives
* the tower of `oneHole_conormal_tower_gates_holds` with these gates;
* on the first `P` pads, the value and IMS dominations of each pad by the next
  (`oneHole_weighted_tower_dominations` with the weight ladder `oneHoleWeight_ladder`);
* on every pad `j ≤ P`, the payment of the root word, from the weighted chart mass
  `oneHole_chart_weighted_mass_statement` at field power `a` and count power `b + P`.

The weighted chart mass is a hypothesis. Its observation radius, smear and the constants are
fixed before the cell size and the ground mixture.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

local notation "μ" => (volume : Measure Phys)

open ColumnEngine GateKinetic SpectatorSymbol

/-- The square of a ladder weight `F^a G^{b+j/2}` with `F, G ≥ 1` is at most
`F^{2a} G^{2(b+P)}` for `j ≤ P`. -/
theorem ladder_weight_sq_le {F G : ℝ} (hF : 1 ≤ F) (hG : 1 ≤ G) (a b P j : ℕ) (hj : j ≤ P) :
    (F ^ (a : ℝ) * G ^ ((b : ℝ) + (j : ℝ) / 2)) ^ 2 ≤ F ^ (2 * a) * G ^ (2 * (b + P)) := by
  have G0 : 0 ≤ G := zero_le_one.trans hG
  have e₁ : (F ^ (a : ℝ)) ^ 2 = F ^ (2 * a) := by
    rw [Real.rpow_natCast, ← pow_mul, mul_comm]
  have e₂ : (G ^ ((b : ℝ) + (j : ℝ) / 2)) ^ 2 = G ^ (((b : ℝ) + (j : ℝ) / 2) * 2) := by
    rw [Real.rpow_mul G0, Real.rpow_two]
  have le₂ : G ^ (((b : ℝ) + (j : ℝ) / 2) * 2) ≤ G ^ (2 * (b + P)) := by
    rw [← Real.rpow_natCast G (2 * (b + P))]
    apply Real.rpow_le_rpow_of_exponent_le hG
    have : (j : ℝ) ≤ P := by exact_mod_cast hj
    push_cast
    linarith
  rw [mul_pow, e₁, e₂]
  exact mul_le_mul_of_nonneg_left le₂ (pow_nonneg (zero_le_one.trans hF) _)

set_option maxHeartbeats 800000 in
open PhysicalBoundary Transport in
/-- The weighted tower for given observation data with weighted chart moments through `A`. -/
theorem oneHole_weighted_tower_of_data
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ) (hc : OneHoleCentre M c ρ_c Z)
    (hδ : 0 < δ) (A : ℕ) {r_obs ρ : ℝ} {η : NeutralSmear} (hη : GreenSmear ρ η.profile)
    (mom : oneHoleChartMoments M c δ r_obs η A) :
      ∀ (a b : ℕ), a ≤ A → ∀ (kTop N P : ℕ),
      ∃ (r_row shift κ₀ C₁ K Cm : ℝ) (L₀ : ℕ) (χ : ℝ → ℝ),
        0 < r_row ∧ r_row ≤ ρ_c ∧ 0 ≤ shift ∧ 0 ≤ κ₀ ∧ 0 ≤ C₁ ∧ 0 ≤ K ∧ 0 ≤ Cm ∧
        ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) ∧ HasCompactSupport (fun x : Phys => χ ‖x‖) ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r, r ≤ r_row → χ r = 1) ∧ (∀ r, 2 * r_row ≤ r → χ r = 0) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
          ∃ (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
            (Q : E.OneHoleShiftedExteriorForm g (Transport.cellPoint (Λ.supercell l hl) c)
              (δ / (l : ℝ)) shift)
            (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)),
          ∃ (κ : ℝ) (u : Lp Q.Carrier 2 μ)
            (du : Fin 3 → Lp (ColumnSpace (Λ.supercell l hl) (spectators M l)) 2 μ),
            0 ≤ κ ∧ κ ≤ shift + κ₀ ∧
            (∀ᵐ x ∂μ, Q.evaluation (u x) = (χ ‖x‖ : ℂ) • oneHoleSmoothMask (Λ.supercell l hl)
              (spectators M l) (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
              (E.chartColumn c x)) ∧
            HasHilbertWeakGradient
              ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp u)
              (fun j => du j) ∧
            ∃ (ρE : ℝ) (C : ConormalGraphFamily
                (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic N)
              (R : ℕ → OneTagPhysicalRow
                (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
                kTop (isOpen_ball (x := (0 : Phys)) (ε := r_row)) Z κ 0 C₁ 0 u),
              0 < ρE ∧ ρE ≤ r_row ∧ ρE * ((N : ℝ) + 1) = r_row ∧
              (∀ W : Rep (spectators M l), ∀ᵐ x ∂μ,
                ‖columnMult (Λ.supercell l hl) W (Q.evaluation ((C.level []).val.fst x))‖ ≤
                  ‖columnMult (Λ.supercell l hl) W (Q.evaluation (u x))‖) ∧
              (∀ j, ∀ᵐ x ∂μ, ‖x‖ < ρE → (R j).J.value (Q.evaluation ((C.level []).val.fst x)) =
                (R j).J.value (Q.evaluation (u x))) ∧
              (∀ j, (R j).J = gateMask Q inj
                ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l)
                  (Transport.cellPoint (Λ.supercell l hl) c)
                  (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ)))).mul
                  (first (E.oneHoleWeightFn_smooth η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2))))
                (rep_mul_perm (oneHoleSmoothRep_perm (Transport.cellPoint (Λ.supercell l hl) c)
                  (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ))) _)
                  (E.oneHoleWeightRep_perm η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)))) ∧
              (∀ j, ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, (R j).F₀.val x p q =
                  2 * (E.oneHoleRegularFormPair g (Transport.cellPoint (Λ.supercell l hl) c)
                      (twoHoleSiteCharge M l hl (Transport.cellPoint (Λ.supercell l hl) c)) x
                      (Q.evaluation p) (Q.evaluation q) +
                    (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)) ∧
              (∀ j, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                tsupport φ ⊆ ball (0 : Phys) ρE → ∀ f,
                tagFormRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic Z
                  (fun x => (R j).F₀.val x + angularTransverseForm
                    (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic
                    (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).dy
                    (R j).vel.derivative 0 κ)
                  (C.level []).val.fst φ ((R j).J.full ((R j).J.full f)) = 0) ∧
              (∀ j < P, (∀ h, ‖(R j).J.value h‖ ^ 2 ≤ ‖(R (j+1)).J.value h‖ ^ 2) ∧
                ∀ f, ∑ i, ‖(R j).A.derivative i f‖ ^ 2 ≤ K *
                  ‖(R (j+1)).J.value
                    ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).embed f)‖ ^ 2) ∧
              ∀ j ≤ P, ∀ (wide : ℝ → ℝ), (∀ r, |wide r| ≤ 1) →
                Pays wide (R j).J.value (angularTail 0
                  ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp
                    (C.level []).val.fst)) Cm := by
  intro a b ha kTop N P
  have TW := oneHole_conormal_tower_gates_holds M c ρ_c Z δ hc hδ kTop N
  obtain ⟨r_row, shift, κ₀, C₁, L₁, χ, hr_row, hrρ, hshift, hκ₀, hC₁, χs, χc, χb, χ1, χ0, tower⟩ :=
    TW
  have MO := mom a (b + P) ha (2 * r_row)
  obtain ⟨Cm, L₂, hCm, mass⟩ := MO
  have LA := oneHoleWeight_ladder M η hη r_obs
  obtain ⟨B, hB, L₃, ladder⟩ := LA
  have DO := oneHole_weighted_tower_dominations
  obtain ⟨K₀, hK₀, dom⟩ := DO
  obtain ⟨CW, hCW⟩ : ∃ CW, CW = 2 * B * ((a : ℝ) ^ 2 + ((b : ℝ) + (P : ℝ) / 2) ^ 2) := ⟨_, rfl⟩
  have CW0 : 0 ≤ CW := by rw [hCW]; positivity
  refine ⟨r_row, shift, κ₀, C₁, 2 * (K₀ * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 + CW), 2 * Cm,
    max L₁ (max L₂ L₃), χ, hr_row, hrρ, hshift, hκ₀, hC₁, by positivity, by positivity,
    χs, χc, χb, χ1, χ0, ?_⟩
  intro l hl hL E
  have hL₁ : L₁ ≤ l := (le_max_left _ _).trans hL
  have hL₂ : L₂ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL₃ : L₃ ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have lpos : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  have TE := tower l hl hL₁ E
  obtain ⟨g, Q, inj, κ, u, du, hκ, hκ', hEval, weak, rest⟩ := TE
  have LE := ladder a b (Nat.cast_nonneg b) P l hL₃ hl E c
  obtain ⟨lad, ladd⟩ := LE
  have eplat : ∀ j q, oneHoleSmoothRep (Transport.cellPoint (Λ.supercell l hl) c)
      (2 ^ (N + 1) * (δ / (l : ℝ))) (spectators M l) q *
      (oneHoleSmoothRep (Transport.cellPoint (Λ.supercell l hl) c)
        (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ))) (spectators M l) *
        E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)) q =
      (oneHoleSmoothRep (Transport.cellPoint (Λ.supercell l hl) c)
        (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ))) (spectators M l) *
        E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)) q := by
    intro j q
    have hx : 0 < δ / (l : ℝ) := div_pos hδ lpos
    refine weighted_gate_plateau _ (by positivity) ?_ _ _ q
    have hp : (2 : ℝ) ^ (N + 2) ≤ 2 ^ (N + 2 + (P - j)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * (2 ^ (N + 1) * (δ / (l : ℝ))) = 2 ^ (N + 2) * (δ / (l : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hx.le
  have RE := rest
    (fun j => oneHoleSmoothRep (Transport.cellPoint (Λ.supercell l hl) c)
        (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ))) (spectators M l) *
        E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2))
    (fun j => (oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l)
        (Transport.cellPoint (Λ.supercell l hl) c)
        (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ)))).mul
        (first (E.oneHoleWeightFn_smooth η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2))))
    (fun j => rep_mul_perm (oneHoleSmoothRep_perm (Transport.cellPoint (Λ.supercell l hl) c)
        (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ))) _)
        (E.oneHoleWeightRep_perm η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)))
    eplat
  obtain ⟨ρE, C, R, hρE, hρE', hρEN, contr, rootEq, hJ, hIMS, hF, hroot⟩ := RE
  refine ⟨g, Q, inj, κ, u, du, hκ, hκ', hEval, weak, ρE, C, R, hρE, hρE', hρEN, contr, rootEq, hJ, hF,
    hroot, ?_, ?_⟩
  · intro j hj
    have hW : ∀ j < P, ∀ q, |E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2) q| ≤
        E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + ((j + 1 : ℕ) : ℝ) / 2) q := fun j _ q =>
      (abs_of_nonneg (lad j q).1).symm ▸ (lad j q).2
    have hdW : ∀ j < P, ∀ q, (∑ i, ∑ k,
        ((first (E.oneHoleWeightFn_smooth η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2))).d i k q) ^ 2) ≤
        CW * (E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + ((j + 1 : ℕ) : ℝ) / 2) q) ^ 2 :=
      fun j hj q => hCW ▸ ladd j hj q
    exact dom Q inj (Transport.cellPoint (Λ.supercell l hl) c) hδ N P kTop
      (fun j => E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2))
      (fun j => first (E.oneHoleWeightFn_smooth η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)))
      (fun j => E.oneHoleWeightRep_perm η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)) CW hW hdW R hJ
      hIMS j hj
  · intro j hj wide hw
    have hT : ∀ h, (R j).J.value h = columnMult (Λ.supercell l hl)
        (oneHoleSmoothRep (Transport.cellPoint (Λ.supercell l hl) c)
          (2 ^ (N + 2 + (P - j)) * (δ / (l : ℝ))) (spectators M l) *
          E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)) h := by
      intro h
      rw [hJ j, gateMask_value]
    have hΦ : ∀ p : ColumnIndex (spectators M l),
        (E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2) p.2.2) ^ 2 ≤
          E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * a) *
            oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2 * (b + P)) := fun p =>
      ladder_weight_sq_le (E.one_le_oneHoleFieldFn η c r_obs _)
        (GroundCell.one_le_oneHoleCountFn c _) a b P j hj
    have hχ : ∀ r, |χ r| ≤ 1 := fun r => abs_le.mpr ⟨by linarith [(χb r).1], (χb r).2⟩
    have hX := weighted_mass_le_of_chart_moment Q.evaluation
      (E.oneHoleWeightRep η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2))
      (fun p => E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * a) *
            oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2 * (b + P))) hΦ
      (oneHoleSmoothMask (Λ.supercell l hl) (spectators M l)
        (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)))
      (E.chartColumn c) χ hχ χ0 u hEval hCm (mass l hl hL₂ E)
    exact weighted_root_pays Q.evaluation inj _
      (abs_oneHoleSmoothRep_le _ _ _) (R j).J.value hT wide hw _ u (contr _) hX

end ThermalCrystals.Ground
