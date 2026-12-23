module

public import ThermalCrystals.Ground.AveragedRotationCentreBoundSigned
public import ThermalCrystals.Ground.FieldCutoffFormUniform
public import ThermalCrystals.Ground.AveragedRotationTransportIncrement
public import ThermalCrystals.Ground.AveragedRotationLocalEnergy
public import ThermalCrystals.Ground.AveragedRotationRecentre
public import ThermalCrystals.Ground.PeriodicTwist

/-! # Energy increment of one local rotation of the trial -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

set_option maxHeartbeats 1700000 in
/-- **The averaged rotation of the trial changes the potential little.** Let `ρ` be the density of
the trial cut off at field energy `K D³`. If the electrons near a point `a` of the annulus are
rotated by the local rotation of amplitude `t` on the length `ℓ = D^(4/5)`, then the energy of `ρ`
in the potential of the nuclei and the electron held at `c` grows by at most `P + Q (t / ℓ) D³`. The
constants do not depend on `t`, `D`, `a`, the rotation or the supercell. -/
theorem cutoffTrial_compact_twist_centre_bound {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) {ψ : Phys → ℝ}
    (hψ : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1)
    {f : Phys → ℝ} (hf : ContDiff ℝ 2 f)
    (hrad : ∀ x y : Phys, ‖x‖ = ‖y‖ → f x = f y) (hoff : ∀ z, 1 ≤ ‖z‖ → f z = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hRange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (hOne : ∀ t ≤ 1, χ t = 1) (hOff : ∀ t, 2 ≤ t → χ t = 0)
    {Bχ : ℝ} (hχ' : ∀ t, |deriv χ t| ≤ Bχ) :
    ∃ K P Q : ℝ, 0 < K ∧ 0 ≤ P ∧ 0 ≤ Q ∧
      ∀ t : ℝ, 0 < t → t ≤ T.a → ∀ᶠ D : ℝ in atTop, ∀ᶠ j in atTop,
        let E := T.G.ensemble j
        let S := Λ.supercell (T.G.size j) (T.G.size_pos j)
        let n := spectators M (T.G.size j)
        let w := FieldWeightedJets.normalizeColumn (oneHoleMaskedTrace E c (centreCharge M c) T.δ T.m (T.i j))
        let u := spectatorMul S n
          (fun p => χ (restoredFieldEnergy E T.η T.a D c p.2.2 / (K * D ^ 3))) w
        let v := FieldWeightedJets.normalizeColumn u
        let ℓ := D ^ (4 / 5 : ℝ)
        (ENNReal.ofReal (1 / 2 : ℝ) ≤
          ∫⁻ p in {p | restoredFieldEnergy E T.η T.a D c p.2.2 ≤ K * D ^ 3},
            ‖w p‖ₑ ^ 2 ∂columnMeasure S n) ∧
        ∀ (ρ : Cell → ℝ), Measurable ρ → IsColumnDensity S v ρ →
        ∀ (g : GreenLocalRepresentative S E.cell.green), g.value = E.greenRep →
        ∀ (a : Phys), ψ (D⁻¹ • (a - c)) ≠ 0 → ∀ ω : RotationGroup,
          (∫ x, ρ (reducePosition S x) *
            (heldPotential M (T.G.size j) (T.G.size_pos j) g.value c (compactTwistAt ℓ t f a ω x) -
              heldPotential M (T.G.size j) (T.G.size_pos j) g.value c x)) ≤
            P + Q * (t / ℓ) * D ^ 3 := by
  have hχm : Measurable χ := hχ.continuous.measurable
  obtain ⟨K, H, A, B, hK, hH, hA, hB, htrial⟩ :=
    cutoffTrial_energy_bounds T χ hχ hRange hOne hOff hχ'
  obtain ⟨C, hC, hFlow⟩ := periodic_twist T hψ hf hrad hoff χ hχm hRange K
  obtain ⟨Cp, hCp, hTransport⟩ := compact_twist_kinetic_pair_increment M T.η T.a T.hη
  let b := oneHolePhysRadius Λ T.δ
  have hb : 0 < b := oneHolePhysRadius_pos Λ T.hδ
  obtain ⟨Cb, Lb, hLower⟩ := exists_oneHoleLowerAt M c b hb
  refine ⟨K, max Cb 0 + H, 2 * C * (2 * A + Cp * B), hK, by positivity, by positivity, ?_⟩
  intro t ht htA
  filter_upwards [hFlow t ht htA, eventually_ge_atTop (1 : ℝ)] with D hflow hD
  obtain ⟨Lf, hfit⟩ := chartFits_supercell Λ (2 * D)
  filter_upwards [htrial D hD, T.G.size_tendsto.eventually_ge_atTop Lb,
    T.G.size_tendsto.eventually_ge_atTop Lf] with j hv hjb hjf
  intro E S n w u v ℓ
  obtain ⟨hGood, hUnit, hForm, hUpper, hKin, hPair⟩ := hv
  refine ⟨hGood, ?_⟩
  intro ρ hρm hρ g hg a ha ω
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hfitD : ChartFits S (2 * D) := hfit _ (T.G.size_pos j) hjf
  obtain ⟨K₂, hL, hR, hRD, hfitR, hDist₀, hDist₁, hDist, h, hh₀, hh₁⟩ :=
    hflow j hfitD a ha ω
  let R := 3 * D / 2
  let φ : ℝ → Phys → Phys := fun s x => compactTwistAt ℓ s f a ω x
  have hL' : LocalFlow c R (C / ℓ) K₂ (twistVelocity ℓ f a ω) φ := hL
  have h' : MeasurePreserving (columnPush S c (φ (-t)) (n := n))
      (columnMeasure S n) (columnMeasure S n) := h
  have hh₀' : HasHole S c b v := hh₀
  have hh₁' : HasHole S c b (columnPull S c (φ (-t)) h' v) := hh₁
  obtain ⟨hKinR, hPairR⟩ := twist_local_energy_le E.cell.green_eq T.η c T.a hRD.le v hKin hPair
  obtain ⟨hW, _, hKP⟩ := hTransport E c hL' hR hfitR t hDist₀ hDist₁ h' v hForm
    (by positivity : 0 ≤ A * D ^ 3) (by positivity : 0 ≤ B * D ^ 3) hKinR hPairR
  have hScale := twist_kinetic_pair_scale hDist₀ hDist₁ hDist hCp hA hB hD₀
  have ha₀ : 0 ≤ T.a := T.hη.radius_pos.le
  have hRadius : R ≤ 3 * D / 2 + 5 * T.a := by
    change 3 * D / 2 ≤ 3 * D / 2 + 5 * T.a
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ha₀)
  have hfitFlow : ChartFits S R := chartFits_mono hfitR hRadius
  have hBound := compact_twist_signed_centre_bound E g hg c T.hη hL' hfitFlow t h' v ρ hρ hρm
    hForm hb (hLower _ (T.G.size_pos j) hjb E) hh₀' hUnit hUpper hW hh₁' (hKP.trans hScale)
  exact hBound.trans (add_le_add (add_le_add (le_max_left _ _) le_rfl) le_rfl)

end ThermalCrystals.Ground.AveragedRotation
