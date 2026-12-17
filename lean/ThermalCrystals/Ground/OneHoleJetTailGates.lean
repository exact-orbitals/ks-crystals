import ThermalCrystals.Ground.OneHoleJetTailSetup

/-! # The uniform one-hole conormal tower with arbitrary energy gates

`oneHole_conormal_tower_gates_holds` applies the gated tower from `OneHoleJetTailSetup`
to the strong physical row. All energy gates share a single shifted form and column.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground

local notation "μ" => (volume : Measure Phys)

open ColumnEngine GateKinetic in
/-- **The uniform one-hole conormal tower with arbitrary energy gates.** The data of
`oneHole_conormal_tower_holds`, with the energy pads carrying any symmetric gates `egate j`
in the plateau of the one-hole mask of width `2 ^ (N + 1) δ / l`. -/
theorem oneHole_conormal_tower_gates_holds {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (ρ_c Z δ : ℝ) (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (kTop N : ℕ) :
    ∃ (r_row shift κ₀ C₁ : ℝ) (L₀ : ℕ) (χ : ℝ → ℝ),
      0 < r_row ∧ r_row ≤ ρ_c ∧ 0 ≤ shift ∧ 0 ≤ κ₀ ∧ 0 ≤ C₁ ∧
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
          ∀ (egate : ℕ → Rep (spectators M l))
            (ed : ∀ j, FirstDerivatives (Λ.supercell l hl) (egate j))
            (esym : ∀ j (π : Equiv.Perm (Fin (spectators M l))) q, egate j (q ∘ π) = egate j q),
            (∀ j q, oneHoleSmoothRep (Transport.cellPoint (Λ.supercell l hl) c)
              (2 ^ (N + 1) * (δ / (l : ℝ))) (spectators M l) q * egate j q = egate j q) →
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
            (∀ j, (R j).J = gateMask Q inj (ed j) (esym j)) ∧
            (∀ j f, ∑ i, ‖(R j).A.derivative i f‖ ^ 2 = 2 * ∑ i, ∑ k,
                ‖columnMult (Λ.supercell l hl) ((ed j).d i k) (Q.evaluation f)‖ ^ 2) ∧
            (∀ j, ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, (R j).F₀.val x p q =
                2 * (E.oneHoleRegularFormPair g (Transport.cellPoint (Λ.supercell l hl) c)
                    (twoHoleSiteCharge M l hl (Transport.cellPoint (Λ.supercell l hl) c)) x
                    (Q.evaluation p) (Q.evaluation q) +
                  (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)) ∧
            ∀ j, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
              tsupport φ ⊆ ball (0 : Phys) ρE → ∀ f,
              tagFormRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic Z
                (fun x => (R j).F₀.val x + angularTransverseForm
                  (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic
                  (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).dy
                  (R j).vel.derivative 0 κ)
                (C.level []).val.fst φ ((R j).J.full ((R j).J.full f)) = 0 := by
  -- Eliminators and projections rather than `obtain`: `cases` on this goal times out.
  have strong := oneHole_physical_row_strong_holds M c ρ_c Z δ hc hδ kTop
  refine strong.elim fun r h => h.elim fun shift₁ h => h.elim fun κ₀ h => h.elim fun C₁ h =>
    h.elim fun L₁ h => h.elim fun χ h => ?_
  have hr := h.1
  have hrρ := h.2.1
  have hs₁ := h.2.2.1
  have hκ₀ := h.2.2.2.1
  have hC₁ := h.2.2.2.2.1
  have hχ := h.2.2.2.2.2.1
  have hcχ := h.2.2.2.2.2.2.1
  have hχ01 := h.2.2.2.2.2.2.2.1
  have hχ₁ := h.2.2.2.2.2.2.2.2.1
  have hχ₀ := h.2.2.2.2.2.2.2.2.2.1
  have row := h.2.2.2.2.2.2.2.2.2.2
  clear h
  have realization := oneHole_shifted_form_realization_holds M c δ hδ
  refine realization.elim fun shift₀ h => h.elim fun L₀ h => ?_
  have hs₀ := h.1
  have realize := h.2
  clear h
  refine ⟨r, max shift₀ shift₁, κ₀, C₁, max L₀ L₁, χ, hr, hrρ, hs₀.trans (le_max_left _ _), hκ₀,
    hC₁, hχ, hcχ, hχ01, hχ₁, hχ₀, ?_⟩
  intro l hl hL E
  refine E.exists_greenLocalRepresentative.elim fun g _ => ?_
  refine (realize l hl ((le_max_left _ _).trans hL) E g (max shift₀ shift₁) (le_max_left _ _)).elim
    fun Q => ?_
  have hroot : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation) :=
    (smul_right_injective (ColumnSpace (Λ.supercell l hl) (spectators M l)) hroot).comp
      Q.evaluation_injective'
  have rowQ := row l hl ((le_max_right _ _).trans hL) E g (max shift₀ shift₁) (le_max_right _ _) Q inj
  refine rowQ.elim fun κ h => h.elim fun u h => h.elim fun du h => ?_
  have hκ := h.1
  have hκb := h.2.1
  have hEval := h.2.2.1
  have weak := h.2.2.2.1
  have gate := h.2.2.2.2
  clear h
  refine ⟨g, Q, inj, κ, u, du, hκ, hκb, hEval, weak, ?_⟩
  have hw : 0 < δ / (l : ℝ) := div_pos hδ (Nat.cast_pos.mpr (by omega))
  have support : ∀ᵐ x ∂μ, x ∉ closedBall (0 : Phys) (2 * r) → u x = 0 := by
    filter_upwards [hEval] with x hx hout
    have hfar : 2 * r ≤ ‖x‖ := (lt_of_not_ge fun h => hout (mem_closedBall_zero_iff.mpr h)).le
    apply Q.evaluation_injective'
    rw [hx, hχ₀ _ hfar, map_zero]
    simp
  intro egate ed esym eplat
  exact oneHole_conormal_tower_gates hw hr hc.charge_nonneg hκ hC₁
    (twoHoleSiteCharge M l hl (Transport.cellPoint (Λ.supercell l hl) c)) u du weak (2 * r) support
    (fun gt dt st pt => by
      obtain ⟨R, -, hD, hJ, hF⟩ := gate gt dt st pt
      exact ⟨R, hJ, hD, hF⟩) N egate ed esym eplat

end ThermalCrystals.Ground
