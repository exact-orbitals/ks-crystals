import ThermalCrystals.Ground.OneHoleJetLiftPrincipal

/-! # The physical radial input for the second mixed row

The new uniform payment is just a three-dimensional ball mass. Neither
the cutoff derivative nor the singular drift requires a further principal
derivative. The radial row is taken before angular projection.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ENNReal Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

-- Pay the derivative of the cutoff and the radial row separately, before
-- instantiating the spectator column and its shifted form.
private theorem radial_force_from_columns {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) (χ φ : Cutoff (2*d+3)) {R : ℝ}
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (u : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i))
    (K : H →L[ℝ] H) (F P G : Column (2*d+3) H) (t : ℝ)
    {T B U Y V : ℝ} (ht : |t| ≤ T)
    (low : ∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume P)‖ ≤ B)
    (src : ∀ i, ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume F)‖ ≤ U)
    (eq : ∀ ψ : Cutoff (2*d+3), tsupport (⇑ψ) ⊆ ball 0 R →
      tagMaskedColumn ψ K (F - t • P) =
        cutColumn ψ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a u))))
    (rad : ‖cutColumn φ (cuspSourceColumn κ χ (jetColumn
      (normalizedRealMode d a (oneHoleRadialRow d κ u du))))‖ ≤ Y)
    (full : ∀ dp : Fin (2*d+3) → Column (2*d+3) H,
      HasHilbertWeakGradientN (tagMaskedColumn φ K (F - t • P)) (fun i => dp i) →
      ∃ dg : Fin (2*d+3) → Column (2*d+3) H,
        HasHilbertWeakGradientN G (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ ‖dp i‖ + V) :
    ∃ dg : Fin (2*d+3) → Column (2*d+3) H,
      HasHilbertWeakGradientN G (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ U + T * B + Y + V := by
  have cost (i : Fin (2*d+3)) :
      ‖cutColumn (cutDeriv i φ) (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a u)))‖ ≤
        U + T * B := by
    have sub : tsupport (cutDeriv i φ) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset (f := ⇑φ) ℝ (EuclideanSpace.single i (1:ℝ))).trans inside
    let L := tagMaskedColumn (cutDeriv i φ) K
    have split : L (F - t • P) = L F - t • L P := by rw [map_sub, map_smul]
    have term : ‖t • L P‖ ≤ T * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht (low i) (norm_nonneg _) ((abs_nonneg _).trans ht)
    exact (congrArg norm ((eq _ sub).symm.trans split)).trans_le
      ((norm_sub_le _ _).trans (add_le_add (src i) term))
  refine Exists.elim (oneHole_radial_row_gradient d a κ u du weak χ φ plateau inside)
    (fun dp row => ?_)
  have wr : HasHilbertWeakGradientN (tagMaskedColumn φ K (F - t • P)) (fun i => dp i) := by
    rw [eq φ inside]
    exact row.1
  refine Exists.elim (full dp wr) (fun dg data => ?_)
  exact ⟨dg, data.1, fun i => (data.2 i).trans
    (add_le_add ((row.2 i).trans (add_le_add (cost i) rad)) le_rfl)⟩

/-- First derivative of the full gauged force from a local H¹ representative
of the signed, gated increment and a cap on its corrected radial derivative. -/
theorem oneHole_lift_higher_forcing_of_radial {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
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
            let κ := oneHoleCuspRate Z d
            ∀ (u : Column 3 (ColumnSpace S (spectators M l)))
              (du : Fin 3 → Column 3 (ColumnSpace S (spectators M l))),
              HasHilbertWeakGradientN u (fun i => du i) →
              (∀ᵐ x ∂volume, x ∈ ball 0 R →
                u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x)))) →
              (∫⁻ x in ball (0 : Phys) R, ‖oneHoleRadialRow d κ u du x‖ₑ ^ 2) ≤ ENNReal.ofReal A →
              ∃ dg : Fin (2*d+3) → Column (2*d+3) (ColumnSpace S (spectators M l)),
                HasHilbertWeakGradientN (tagMaskedColumn φ K
                  (originalDriftForcing I κ (⇑F) w)) (fun i => dg i) ∧ ∀ i, ‖dg i‖ ≤ B := by
  refine Exists.elim (exists_oneHoleNuclearPart_zero_bound M c hc) (fun N byNucleus => ?_)
  refine Exists.elim byNucleus.2 (fun L₀ nuc => ?_)
  refine Exists.elim (oneHole_lift_power_gradient M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q (m+1)) (fun B byBudget => ?_)
  refine Exists.elim byBudget (fun L₁ budget => ?_)
  refine Exists.elim (oneHole_lift_projected_forcing M c hc hδ η hη hr hfit hclear hRo shift d p q)
    (fun U bySrc => ?_)
  refine Exists.elim bySrc (fun L₂ src => ?_)
  refine Exists.elim (oneHole_lift_higher_forcing M c hc hδ η hη hr hfit hclear
    hR hRo shift D d p q m) (fun V byFull => ?_)
  refine Exists.elim byFull (fun L₃ full => ?_)
  let X := Real.sqrt (D^2 * U) + (|shift| + N) * B
  let Y := Real.sqrt (D^2 * ((partialWaveArea d).toReal * Real.exp (oneHoleCuspRate Z d * R)^2 * A))
  have hX : 0 ≤ X := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg
    (add_nonneg (abs_nonneg _) byNucleus.1) budget.1)
  refine ⟨X + Y + V, max L₀ (max L₁ (max L₂ L₃)),
    add_nonneg (add_nonneg hX (Real.sqrt_nonneg _)) full.1, ?_⟩
  intro l hl hL E g Q S z I W K a χ w F mode φ inside hφ hdφ hddφ b κ u du weak rep mass
  have h₀ := (max_le_iff.mp hL).1
  have r₁ := max_le_iff.mp (max_le_iff.mp hL).2
  have r₂ := max_le_iff.mp r₁.2
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift| + N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl h₀ E.cell.green_eq g))
  have source (i : Fin (2*d+3)) :
      ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume F)‖ ≤ Real.sqrt (D^2 * U) := by
    as_aux_lemma =>
      refine Exists.elim mode.source (fun P byPair => ?_)
      refine Exists.elim byPair (fun A₀ byGrad => ?_)
      refine Exists.elim byGrad (fun dP row => ?_)
      let r := δ / 2 / (l : ℝ)
      have sub : tsupport (cutDeriv i φ) ⊆ ball 0 R :=
        (tsupport_fderiv_apply_subset (f := ⇑φ) ℝ (EuclideanSpace.single i (1:ℝ))).trans inside
      let cost := fun v : Column (2*d+3) (ColumnSpace S (spectators M l)) =>
        ‖cutColumn (cutDeriv i φ) (K.compLpL 2 volume v)‖
      have raw := src.2 l hl r₂.1 E g P A₀ dP row.1 row.2.1 row.2.2.1
        (oneHoleLiftGateMap S z r W (m+2)) (oneHole_lift_power_contract (S := S) z r W (m+2))
        a χ mode.plateau (cutDeriv i φ) sub D (hdφ i)
      exact (congrArg cost row.2.2.2).trans_le (Real.le_sqrt_of_sq_le raw)
  have low := budget.2 l hl r₁.1 E g Q a χ w F mode φ inside hφ hdφ
  let G := tagMaskedColumn φ K (originalDriftForcing I κ (⇑F) w)
  exact radial_force_from_columns d a κ χ φ mode.plateau inside u du weak K F (energyValue I w) G t
    (T := |shift|+N) (B := B) (U := Real.sqrt (D^2*U)) (Y := Y) (V := V) ht low.1 source
    (oneHole_increment_projection mode hR K u rep)
    (oneHole_radial_row_mass d a hc.charge_nonneg χ φ mode.plateau inside hφ
      (oneHoleRadialRow d κ u du) hA mass)
    (full.2 l hl r₂.2 E g Q a χ w F mode φ inside hφ hdφ hddφ)

end ThermalCrystals.Ground
