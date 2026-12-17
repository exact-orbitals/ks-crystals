import ThermalCrystals.Ground.TwoHoleLiftStatements

/-! # The receiver estimates used by the cold contact theorem

This file states the three receiver conclusions that the cold contact theorem consumes. -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal ComplexConjugate InnerProductSpace Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- Receiver estimates for the lifted two-hole modes, uniformly in `l ≥ L₀` and
`E : GroundCell M l hl`, with constants chosen from the motif, the centre pair, the radii,
the masks, `ε` and `m₀` alone.

* Second-level regularity: for every degree `d ≤ m₀` and harmonic index `a`, the masked
  lifted mode `J₀ U_d^a` is bounded by `C` in
  `H_X^{d+4} H_y^2(K) ∩ H_X^{d+3} H_y^3(K) ∩ H_X^{d+3} H_y^2(Q)`.
* Trace equation: `V_d^a(y) = exp(-ζ‖y‖) U_d^a(0, y)` satisfies the interior `Q`-tested
  `y`-equation `L_y V_d^a = k_d^a - [A(0, y) - κ_d²/2] V_d^a` with
  `‖J₀ k_d^a‖_{H_y^2(K)} ≤ C`.
* Sphere bound: the angular tail of degree above `m₀` satisfies
  `‖J₀ E_{m₀+1} F(r ·, ·)‖_{L^2(S^2; H_y^2(K))} ≤ C r^{m₀+1-ε}` for `0 < r ≤ r_chart / 2`.

The weighted first-level estimate is `twoHole_firstLiftLevel_statement`. -/
def twoHole_receiver_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    (r₀ s₀ : ℝ),
    TwoHoleCentreData M c p_R r₀ s₀ →
    ∀ (m₀ : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      let R := crystalNucleus M p_R
      let Z := centreCharge M c
      let ζ : ℝ := M.charge p_R.1
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
        ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
          ∃ C_shift : ℝ, 0 ≤ C_shift ∧
          ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
              (hN : 2 ≤ M.q * l ^ 3),
              let S := Λ.supercell l hl
              let K := ColumnSpace' S (M.q * l ^ 3 - 2)
              have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
              let J₀ := E.twoHolePhysicalSmoothMask c R (8 * δ)
              ∃ (g : GreenLocalRepresentative S E.cell.green)
                (Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R)
                  ((δ / 2) / (l : ℝ)) C_shift),
                -- Second-level regularity and the trace equation, at every degree d ≤ m₀ and harmonic index a
                (∀ (d : ℕ), d ≤ m₀ → ∀ (a : Fin (2 * d + 1)),
                  -- Second-level regularity of the masked lifted mode: H_X^{d+4} H_y^2(K), H_X^{d+3} H_y^3(K), H_X^{d+3} H_y^2(Q)
                  (∃ (J_K0 : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K)
                     (J_Q0 : List (Fin (2 * d + 3)) → List (Fin 3) →
                       PartialWaveSpace d × Phys → Q.Carrier),
                     IsMixedSobolevJet (d + 4) 2 J_K0 ∧
                     mixedJetNormSq J_K0 (d + 4) 2 ≤ C ^ 2 ∧
                     IsMixedSobolevJet (d + 3) 3 J_K0 ∧
                     mixedJetNormSq J_K0 (d + 3) 3 ≤ C ^ 2 ∧
                     IsMixedSobolevJet (d + 3) 2 J_Q0 ∧
                     mixedJetNormSq J_Q0 (d + 3) 2 ≤ C ^ 2 ∧
                     (∀ wX wy, wX.length ≤ d + 3 → wy.length ≤ 2 →
                       (fun z => Q.evaluation (J_Q0 wX wy z)) =ᵐ[volume] J_K0 wX wy) ∧
                     (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
                       z.1 ∈ ball 0 r_chart → z.2 ∈ ball 0 s_chart →
                         J_K0 [] [] z = J₀ (E.twoHoleLiftedMode hN c R Z ζ d a z))) ∧
                  -- Interior Q-tested y-equation for the second trace V_d^a(y) = exp(-ζ‖y‖) U_d^a(0, y)
                  (let V_d := E.twoHoleSecondTrace hN c R Z ζ δ d a
                   ∃ (k_d : Phys → K) (J_kd : List (Fin 3) → Phys → K),
                     IsHilbertSobolevJet 2 J_kd ∧
                     hilbertJetNormSq J_kd 2 ≤ C ^ 2 ∧
                     (∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 s_chart → J_kd [] y = J₀ (k_d y)) ∧
                     (∀ Θ : Q.Carrier, J₀ (Q.evaluation Θ) = Q.evaluation Θ →
                       ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                         tsupport φ ⊆ ball 0 s_chart →
                         ∫ y : Phys,
                             (-(1 / 2 : ℝ) *
                                 (∑ i : Fin 3,
                                   iteratedFDeriv ℝ 2 φ y
                                     (fun _ => EuclideanSpace.single i (1 : ℝ))) -
                               (ζ / ‖y‖) * φ y) •
                               inner ℂ (Q.evaluation Θ) (V_d y) =
                           ∫ y : Phys,
                             φ y •
                               (inner ℂ (Q.evaluation Θ) (k_d y) -
                                 (E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R)
                                   Z ζ 0 y (Q.evaluation Θ) (J₀ (V_d y)) -
                                   ((twoHoleKappa Z d ^ 2 / 2 : ℝ) : ℂ) *
                                     inner ℂ (Q.evaluation Θ) (V_d y)))))) ∧
                -- High-degree sphere norm of the angular tail in L^2(S^2; H_y^2(K))
                (∃ J_tail : Phys → List (Fin 3) → Phys → K,
                   (∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r_chart),
                     (∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s_chart),
                       J_tail x [] y = J₀ (E.twoHoleAngularTail hN c R (m₀ + 1) (x, y))) ∧
                     IsHilbertSobolevJetOn (ball (0 : Phys) s_chart) 2 (J_tail x)) ∧
                   (∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (r_chart / 2)),
                     Integrable
                       (fun s_dir : sphere (0 : Phys) 1 =>
                         localJetNormSq (ball (0 : Phys) s_chart)
                           (J_tail (r • (s_dir : Phys))) 2)
                       sphMeasure ∧
                     ∫ s_dir,
                         localJetNormSq (ball (0 : Phys) s_chart)
                           (J_tail (r • (s_dir : Phys))) 2
                         ∂sphMeasure ≤
                       (C * r ^ ((m₀ : ℝ) + 1 - ε)) ^ 2))

end ThermalCrystals.Ground
