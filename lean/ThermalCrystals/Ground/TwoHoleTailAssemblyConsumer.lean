import ThermalCrystals.Ground.TwoHoleTailReduction
import ThermalCrystals.Ground.TwoHoleTailAssemblyExport
import ThermalCrystals.Ground.TwoHoleTailAssemblyT3

/-!
# Conditional consumer of the frozen 2B statement

The T1/T2 readouts use iterated nonnegative integrals on the chart plateau.
Tonelli gives the product-space integrability and ordinary integral bounds in the
frozen statement. T3 is the jet readout of `ColumnEngine.T3_ungauge_of_shells`.

This consumer does not supply the physical plateau representatives, the
fine-scale to statement-scale form lift, or cell-uniform physical payments.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace ThermalCrystals.Ground

open PhysicalBoundary Transport ColumnEngine

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

private theorem productPlateau_integral {f : Phys × Phys → ℝ} (hf : AEMeasurable f ν)
    (hf0 : ∀ z, 0 ≤ f z) (A U : Set Phys) {E : ℝ} (hE : 0 ≤ E)
    (h : (∫⁻ x in A, ∫⁻ y in U, ENNReal.ofReal (f (x, y))) ≤ ENNReal.ofReal E) :
    IntegrableOn f (A ×ˢ U) ν ∧ (∫ z in A ×ˢ U, f z) ≤ E := by
  have hb : (∫⁻ z in A ×ˢ U, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal E := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (lintegral_prod_le _).trans h
  have h0 : 0 ≤ᵐ[(volume : Measure (Phys × Phys)).restrict (A ×ˢ U)] f := .of_forall hf0
  have hfi : IntegrableOn f (A ×ˢ U) ν :=
    ⟨(hf.mono_measure Measure.restrict_le_self).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, (ENNReal.ofReal_le_ofReal_iff hE).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfi h0]
  exact hb

def tailT1PlateauDensity {K Q : Type*} [NormedAddCommGroup K] [NormedAddCommGroup Q]
    (a : ℝ) (u : Phys × Phys → K) (v : Phys × Phys → Q) (z : Phys × Phys) : ℝ :=
  ‖z.1‖ ^ (-2 * a - 2) * ‖u z‖ ^ 2 + ‖z.1‖ ^ (-2 * a) * ‖v z‖ ^ 2

def tailT2PlateauDensity {K Q : Type*} [NormedAddCommGroup K] [NormedAddCommGroup Q]
    (t : ℝ) (u : Phys × Phys → K) (v : Phys × Phys → Q) (z : Phys × Phys) : ℝ :=
  t ^ (-(3 : ℝ)) * (‖u z‖ ^ 2 + t ^ 2 * ‖v z‖ ^ 2)

/-- Plateau data for T1/T2 after transporting the form to the statement's carrier.
The norm bounds are still the iterated integrals, before passing to product volume. -/
def TailPlateauT12 {K Q : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (evaluation : Q →L[ℂ] K)
    (root : ℕ → ℕ → ℝ → ℝ → Phys × Phys → K)
    (m₀ j₀ : ℕ) (q_max ε r s C : ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ m₀ + 1 → ∀ (i : ℕ), i ≤ 4 →
    ∀ (p q : ℝ), 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ q_max →
      ∃ (u : List ConormalGenerator → List (Fin 3) → Phys × Phys → K)
        (v : List ConormalGenerator → List (Fin 3) → Phys × Phys → Q),
        (∀ᵐ z ∂ν, z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → u [] [] z = root k i p q z) ∧
        (∀ σ w, σ.length ≤ j₀ → w.length ≤ 2 →
          ∀ᵐ z ∂ν, z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → evaluation (v σ w z) = u σ w z) ∧
        (∀ w, w.length ≤ 2 → HasConormalWordChain r s (fun σ => u σ w) j₀) ∧
        (∀ σ, σ.length ≤ j₀ → ∀ᵐ x ∂(volume : Measure Phys).restrict (ball 0 r),
          IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => u σ w (x, y))) ∧
        (∀ σ w, σ.length ≤ j₀ → w.length ≤ 2 → MemLp (u σ w) 2 ν ∧ MemLp (v σ w) 2 ν) ∧
        (∀ w, w.length ≤ 2 →
          (∫⁻ x in ball (0 : Phys) r, ∫⁻ y in ball (0 : Phys) s,
            ENNReal.ofReal (tailT1PlateauDensity (angularExponent k ε) (u [] w) (v [] w) (x, y))) ≤
            ENNReal.ofReal (C^2)) ∧
        (∀ σ w, σ.length ≤ j₀ → w.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ r/2 →
          (∫⁻ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, ∫⁻ y in ball (0 : Phys) s,
            ENNReal.ofReal (tailT2PlateauDensity t (u σ w) (v σ w) (x, y))) ≤
            ENNReal.ofReal ((C * t ^ ((k : ℝ) - ε))^2))

/-- The plateau exports for one cell, before the final measure conversion. -/
def TwoHoleTailPlateauCell {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) (Z ζ : ℝ) (m₀ j₀ : ℕ)
    (q_max ε δ r_chart s_chart r_obs : ℝ) (η : NeutralSmear) (ρ C_shift C : ℝ)
    (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3) : Prop :=
  let S := Λ.supercell l hl
  let K := ColumnSpace' S (M.q * l ^ 3 - 2)
  have hN' : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2 := by omega
  ∃ (g : GreenLocalRepresentative S E.cell.green)
    (Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R)
      ((δ / 2) / (l : ℝ)) C_shift),
    TailPlateauT12 Q.evaluation
      (fun k i p q z => E.twoHoleDepthSmoothMask c R δ i
        (E.twoHoleWeightMul η c R Z ζ (r_obs + ρ) p q (E.twoHoleGaugedAngularTail hN c R ζ k z)))
      m₀ j₀ q_max ε r_chart s_chart C ∧
    TailPlateauT3
      (fun z => E.twoHoleDepthSmoothMask c R δ 0 (E.twoHoleAngularTail hN c R (m₀ + 1) z))
      r_chart s_chart ((m₀ : ℝ) + 1 - ε) C


/-- The uniform small-exponent data consumed by the exact frozen statement. -/
def TwoHoleTailPlateauBody {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) (r₀ s₀ : ℝ) (m₀ j₀ : ℕ) (q_max ε : ℝ) : Prop :=
  let R := crystalNucleus M p_R
  let Z := centreCharge M c
  let ζ : ℝ := M.charge p_R.1
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ r_chart : ℝ, 0 < r_chart ∧ r_chart ≤ r₀ ∧
    ∃ s_chart : ℝ, 0 < s_chart ∧ s_chart ≤ s₀ ∧
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ r_obs : ℝ, 0 < r_obs ∧
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
      ∃ C_shift : ℝ, 0 ≤ C_shift ∧
      ∃ L₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (l : ℕ), L₀ ≤ l → ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
          (hN : 2 ≤ M.q * l ^ 3),
          TwoHoleTailPlateauCell M c R Z ζ m₀ j₀ q_max ε δ r_chart s_chart r_obs η ρ C_shift C l hl E hN


/-- Consume the iterated-integral plateau exports in the exact cell-level statement. -/
theorem TwoHoleTailPlateauCell.toCell {Λ : Lattice} {M : NeutralMotif Λ} {c R : Phys} {Z ζ : ℝ}
    {m₀ j₀ : ℕ} {q_max ε δ r s r_obs : ℝ} {η : NeutralSmear} {ρ C_shift C : ℝ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {hN : 2 ≤ M.q * l ^ 3}
    (h : TwoHoleTailPlateauCell M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C l hl E hN) :
    TwoHoleTailCell M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C l hl E hN := by
  obtain ⟨g, Q, ht, hT3⟩ := h
  refine ⟨g, Q, ?_, hT3⟩
  intro k hk i hi p q hp hp₂ hq hq₂
  obtain ⟨u, v, hbase, heval, hwords, hjets, hL, h1, h2⟩ := ht k hk i hi p q hp hp₂ hq hq₂
  refine ⟨u, v, hbase, heval, hwords, hjets, ?_, ?_⟩
  · intro w hw
    let a := angularExponent k ε
    let f := tailT1PlateauDensity a (u [] w) (v [] w)
    have hkn : AEMeasurable (fun z => ‖u [] w z‖^2) ν :=
      ((hL [] w (by simp) hw).1.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ))
    have hqn : AEMeasurable (fun z => ‖v [] w z‖^2) ν :=
      ((hL [] w (by simp) hw).2.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ))
    have hm : AEMeasurable f ν :=
      (((measurable_norm.comp measurable_fst).pow_const (-2*a-2)).aemeasurable.mul hkn).add
        (((measurable_norm.comp measurable_fst).pow_const (-2*a)).aemeasurable.mul hqn)
    exact productPlateau_integral hm (fun z => by dsimp [f, tailT1PlateauDensity]; positivity)
      (ball 0 r) (ball 0 s) (sq_nonneg C) (h1 w hw)
  · intro σ w hσ hw t ht0 htr
    let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
    let f := tailT2PlateauDensity t (u σ w) (v σ w)
    have hkn : AEMeasurable (fun z => ‖u σ w z‖^2) ν :=
      ((hL σ w hσ hw).1.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ))
    have hqn : AEMeasurable (fun z => ‖v σ w z‖^2) ν :=
      ((hL σ w hσ hw).2.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ))
    have hm : AEMeasurable f ν := aemeasurable_const.mul (hkn.add (aemeasurable_const.mul hqn))
    have hI := productPlateau_integral hm (fun z => by dsimp [f, tailT2PlateauDensity]; positivity)
      A (ball 0 s) (sq_nonneg (C * t ^ ((k : ℝ) - ε))) (h2 σ w hσ hw t ht0 htr)
    refine ⟨(hL σ w hσ hw).1.mono_measure Measure.restrict_le_self,
      (hL σ w hσ hw).2.mono_measure Measure.restrict_le_self, ?_⟩
    rw [← integral_const_mul]
    exact hI.2

/-- The conditional consumer concludes the exact frozen 2B proposition. -/
theorem twoHole_conormal_tail_2B_of_plateau_exports
    (h : ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
      (r₀ s₀ : ℝ), TwoHoleCentreData M c p_R r₀ s₀ →
      ∀ (m₀ j₀ : ℕ) (q_max ε : ℝ), 0 ≤ q_max → 0 < ε → ε < 1 / 4 →
        TwoHoleTailPlateauBody M c p_R (min r₀ 1) s₀ m₀ j₀ q_max ε) :
    twoHole_conormal_tail_2B_statement := by
  apply twoHole_conormal_tail_2B_of_small
  intro Λ M c p_R r₀ s₀ hcentre m₀ j₀ q_max ε hq he he4
  obtain ⟨δ₀, hd₀, hδ⟩ := h M c p_R r₀ s₀ hcentre m₀ j₀ q_max ε hq he he4
  refine ⟨δ₀, hd₀, fun δ hd hdd => ?_⟩
  obtain ⟨r, hr, hr₀, s, hs, hs₀, ρ₀, hρ₀, r_obs, hro, hη⟩ := hδ δ hd hdd
  refine ⟨r, hr, hr₀, s, hs, hs₀, ρ₀, hρ₀, r_obs, hro, fun η ρ hG hρ => ?_⟩
  obtain ⟨C_shift, hCs, L₀, C, hC, hcell⟩ := hη η hG hρ
  exact ⟨C_shift, hCs, L₀, C, hC, fun l hL hl E hN => (hcell l hL hl E hN).toCell⟩

end ThermalCrystals.Ground
