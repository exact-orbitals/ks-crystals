import ThermalCrystals.Ground.G1RetainedModeRows
import ThermalCrystals.Ground.ColdWeights
import ThermalCrystals.Ground.TwoHoleLiftBase
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.ColdJetContraction
import ThermalCrystals.Ground.ColdPhysicalMask

/-! # The incoming mode on two nested windows

The retained mode carries the product of the requested weight and one
extra field factor. Commute the factors, remove the extra one by a
contraction, then match the wide observation of the masked Y state.
The two δ masks are both present. Only the final 2δ mask absorbs them.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic SpectatorSymbol GroundCell

/-- A contraction independent of X and Y acts on every weak derivative.
Only the empty word needs to agree with the physical mode on the ball. -/
theorem contract {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    {d : ℕ} {b D : ℝ} {f g : PartialWaveSpace d × Phys → K}
    {U : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K}
    (h : G1RetainedModeJet (d := d) b D f U)
    (T : K →L[ℝ] K) (hT : ‖T‖ ≤ 1) (act : ∀ z, T (f z) = g z) :
    G1RetainedModeJet (d := d) b D g (fun w v z => T (U w v z)) := by
  refine ⟨h.1.map_clm T, ?_, ?_⟩
  · exact (h.1.normSq_map_le T hT).trans h.2.1
  filter_upwards [h.2.2] with z hz
  exact (congrArg (fun v => T v) hz).trans (act z)

private theorem weights_commute {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o : ℝ) (w t : TwoHoleWeightW1)
    (v : ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)) :
    let W := E.twoHoleWeightW1Mul η c R Z ζ o
    W w (W t v) = W t (W w v) := by
  intro W
  let S := Λ.supercell l hl
  let symbol := fun u : TwoHoleWeightW1 =>
    E.twoHoleWeightRep η hη c R Z ζ o u.exponents.1 u.exponents.2
  have rep (u) : W u = twoHoleColumnMult S (symbol u) :=
    E.twoHoleWeightMul_eq_columnMult η hη c R Z ζ o u.exponents.1 u.exponents.2
  rw [rep w, rep t]
  have eq := congrArg (fun g => twoHoleColumnMult S g v) (mul_comm (symbol w) (symbol t))
  simpa only [twoHoleColumnMult_mul, ContinuousLinearMap.comp_apply] using eq

/-- One kinetic estimate works at each of the four available mask
depths. Removing the extra field leaves the same cap at every depth. -/
theorem modeAt (m : ℕ) (Z : ℝ) {rB sB b C ε : ℝ}
    (hb : 0 < b) (hr : b < min rB 1 / 4) (hs : b < sB)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) {hn : 2 ≤ M.q*l^3} {c R : Phys} {ζ σ o ρ Csh : ℝ}
      {η : NeutralSmear}, GreenSmear ρ η.profile →
    TwoHoleTailCell M c R Z ζ m (m+1) 1 (ε/2) σ rB sB o η ρ Csh C l hl E hn →
    ∀ (k : ℕ), k ≤ 3 → ∀ {δ : ℝ}, 8*σ/(2:ℝ)^(k+1) = δ →
    ∀ d ≤ m, ∀ (a : Fin (2*d+1)) (w : TwoHoleWeightW1),
      let W := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
      let J := E.twoHolePhysicalSmoothMask c R δ
      let f := E.twoHoleLiftedMode hn c R Z ζ d a
      ∃ U, G1RetainedModeJet (d := d) b D (fun z => J (W (f z))) U := by
  obtain ⟨D, hD, rows⟩ := g1_retained_mode_rows_at m Z hb hr hs hC he he'
  refine ⟨D, hD, ?_⟩
  intro Λ M l hl E hn c R ζ σ o ρ Csh η hη cell k hk δ width d hd a w W J f
  obtain ⟨V, hV⟩ := rows E hη cell k hk width d hd a w
  obtain ⟨T, hT, act⟩ := E.cold_weight_contraction η hη c R Z ζ (o+ρ) δ
    .one .field zero_le_one le_rfl
  let U := fun i v z => T (V i v z)
  have wide : G1RetainedModeJet (d := d) b D (fun z => J (W (f z))) U := by
    refine contract hV T hT ?_
    intro z
    have e := act (W (f z))
    rw [E.twoHoleWeightW1Mul_one, ContinuousLinearMap.id_apply] at e
    exact (congrArg (fun v => T (J v))
      (weights_commute E η hη c R Z ζ (o+ρ) w .field (f z))).trans e
  exact ⟨U, wide⟩

/-- The paired Y state already carries J. Reading with J ∘ W adds
one contraction to the jet at width δ. The generating tail may be
at width δ/4 (k = 0) or δ (k = 2). Both observations retain its radius. -/
theorem incomingAt (m : ℕ) (Z : ℝ) {rB sB b C ε : ℝ}
    (hb : 0 < b) (hr : b < min rB 1 / 4) (hs : b < sB)
    (hC : 0 ≤ C) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
      (E : GroundCell M l hl) {hn : 2 ≤ M.q*l^3} {c R : Phys} {ζ σ δ o ρ Csh : ℝ}
      {η : NeutralSmear}, 0 < δ → GreenSmear ρ η.profile →
    TwoHoleTailCell M c R Z ζ m (m+1) 1 (ε/2) σ rB sB o η ρ Csh C l hl E hn →
    ∀ k : ℕ, k ≤ 3 → 8*σ/(2:ℝ)^(k+1) = δ →
    ∀ d ≤ m, ∀ (a : Fin (2*d+1)) (w : TwoHoleWeightW1),
      let W := E.twoHoleWeightW1Mul η c R Z ζ (o+ρ) w
      let J := E.twoHolePhysicalSmoothMask c R δ
      let A := J.comp W
      let P := E.twoHolePhysicalSmoothMask c R (2*δ)
      let f := E.twoHoleLiftedMode hn c R Z ζ d a
      let fine := fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (f z)
      ∃ U, G1RetainedModeJet (d := d) b D (fun z => A (J (fine z))) U ∧
        G1RetainedModeJet (d := d) b D (fun z => P (W (f z))) (fun i v z => P (U i v z)) ∧
        ∃ profile : ℝ × Phys → ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2),
          ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)).restrict (ball 0 b),
            U [] [] z = profile (‖z.1‖, z.2) := by
  obtain ⟨D, hD, rows⟩ := modeAt m Z hb hr hs hC he he'
  refine ⟨D, hD, ?_⟩
  intro Λ M l hl E hn c R ζ σ δ o ρ Csh η hδ hη cell k hk width d hd a w
  intro W J A P f fine
  obtain ⟨V, raw⟩ := rows E hη cell k hk width d hd a w
  have observe := physicalMaskRead E c R hδ W
    (E.twoHoleWeightW1Mul_comm_mask η hη c R Z ζ (o+ρ) δ w)
  let U := fun i v z => J (V i v z)
  have wide : G1RetainedModeJet (d := d) b D (fun z => A (J (fine z))) U :=
    contract raw (J.restrictScalars ℝ) (physicalMask_norm_le E c R δ)
      (fun z => (observe (f z)).1.symm)
  obtain ⟨profile, radial⟩ := E.exists_profile_liftedMode hn c R Z ζ d a (J.comp A)
  refine ⟨U, wide, contract wide (P.restrictScalars ℝ) (physicalMask_norm_le E c R (2*δ))
    (fun z => (observe (f z)).2), profile, ?_⟩
  filter_upwards [wide.2.2] with z hz
  exact hz.trans ((observe (f z)).1.trans (radial z))

end ThermalCrystals.Ground.ColdGain
