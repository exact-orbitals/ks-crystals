import ThermalCrystals.Ground.PhysicalBound
import ThermalCrystals.Ground.AuxSplit

/-! Uniform displacement mass for any supported test at a fixed harmonic degree. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport GateKinetic RadialCountGate SharedWard

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q*T.seq.size j^3-2)

/-- Choose the mass cap before the volume, test and harmonic index.
Only the projected area factor depends on the degree. -/
theorem aux_mass (mult : theoremJ_tagMultiplier_statement) :
    ∃ s₀ > (0 : ℝ), ∀ s > (0 : ℝ), s ≤ s₀ →
    ∃ a > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∃ r₀ > (0 : ℝ),
    ∀ {η : NeutralSmear} {ρ r : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ → 0 < r → r ≤ r₀ →
    ∀ K U : ℝ, ∀ {L : ℝ}, 0 < L → L ≤ a →
    ∀ d : ℕ, ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ j in atTop,
    ∀ {green : T.TestGreen} {x : T.TestColumn j}, T.axisTest s U j x →
      (∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 → T.auxPlateau η r s K j p) →
      ∀ b : Fin (2*d+1),
      AEStronglyMeasurable (T.auxDisp green s j x d b) (volume.restrict (ball 0 L)) ∧
      (∫⁻ z in ball 0 L, ‖T.auxDisp green s j x d b z‖ₑ^2) ≤ D := by
  have ne : c ≠ R := T.pair.ne_centre.symm
  obtain ⟨s₁,h₁,inc⟩ := exists_twoHole_increment_bound M ne
  obtain ⟨s₂,h₂,cmp⟩ := exists_twoHole_compact_multiplier M ne
  obtain ⟨s₃,h₃,tag⟩ := mult M c T.p T.r T.r T.pair 0 0
  obtain ⟨w,hw,A,hA,J,pc⟩ := twoHoleSelectedPairIncrement_joint_jets Λ ne
  refine ⟨min (min s₁ s₂) s₃,lt_min (lt_min h₁ h₂) h₃,?_⟩
  intro s hs small
  obtain ⟨a₁,ha₁,J₁,inc⟩ := inc s hs (small.trans ((min_le_left ..).trans (min_le_left ..)))
  obtain ⟨a₂,ha₂,J₂,cmp⟩ := cmp s hs (small.trans ((min_le_left ..).trans (min_le_right ..)))
  obtain ⟨a₃,ha₃,ρ₀,hρ,r₀,hr,tag⟩ := tag s hs (small.trans (min_le_right ..))
  refine ⟨min (min a₁ a₂) (min w a₃)/2,half_pos (lt_min (lt_min ha₁ ha₂) (lt_min hw ha₃)),
    ρ₀,hρ,r₀,hr,?_⟩
  intro η ρ r hη hρ' hr' cut K U L hL hfit d
  have smallL := hfit.trans_lt (half_lt_self (lt_min (lt_min ha₁ ha₂) (lt_min hw ha₃)))
  have left := smallL.trans_le (min_le_left ..)
  have right := smallL.trans_le (min_le_right ..)
  obtain ⟨P,hP,mass⟩ := displacement_mass T hL
  obtain ⟨J₃,B,hB,tag⟩ := tag η hη hρ' r hr' cut (3*K)
  obtain ⟨J₄,inj⟩ := exists_supercell_injectivity_gt Λ L
  let W := B+B+A 0
  have hW : 0 ≤ W := add_nonneg (add_nonneg hB hB) (hA 0)
  refine ⟨partialWaveArea d * (ENNReal.ofReal (W*U)^2 * P),?_,?_⟩
  · rw [sq]
    exact (ENNReal.mul_lt_top (partialWaveArea_ne_top _).lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hP.lt_top)).ne
  filter_upwards [mass,T.seq.size_tendsto.eventually_ge_atTop J,
    T.seq.size_tendsto.eventually_ge_atTop J₁,T.seq.size_tendsto.eventually_ge_atTop J₂,
    T.seq.size_tendsto.eventually_ge_atTop J₃,T.seq.size_tendsto.eventually_ge_atTop J₄]
    with j hj j₀ j₁ j₂ j₃ j₄
  intro green x test supp b
  let E := T.seq.ensemble j
  let hn := (Nat.sub_add_cancel (T.two j)).symm
  obtain ⟨D,hD⟩ := inc _ (T.seq.size_pos j) j₁ E hn (green j) (left.trans_le (min_le_left ..))
  obtain ⟨Fm,hFm,hFmeq,_⟩ := cmp _ (T.seq.size_pos j) j₂ E hn (green j)
  have cont := (E.continuousOn_twoHoleBMultiplier (T.two j) (green j) c R s Fm
    hFm.continuousOn hFmeq).mono (ball_subset_ball (left.trans_le (min_le_right ..)).le)
  refine E.displacement_bound (T.two j) (green j) c R hs (inj _ (T.seq.size_pos j) j₄).le
    x test.1 test.2 cont hD hW ?_ hP hj d b
  intro z hz
  have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have delay := right.trans_le (min_le_right ..)
  have hpa := (pc _ j₀ (T.seq.size_pos j) E.cell.green_eq (green j) z.1 z.2
    (hx.trans_le (right.trans_le (min_le_left ..)).le).le
    (hy.trans_le (right.trans_le (min_le_left ..)).le).le).2.2 0
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hpa
  filter_upwards [supp] with p hp nz
  have bounds := (tag _ j₃ (T.seq.size_pos j) E (green j)).1 p (hp nz)
  have cx := bounds.2.2.1 0 (by norm_num) z.1 (mem_ball_zero_iff.mpr (hx.trans delay))
  have cy := bounds.2.2.2 0 (by norm_num) z.2 (mem_ball_zero_iff.mpr (hy.trans delay))
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at cx cy
  rw [E.twoHolePotentialIncrement_split]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add cx cy)) hpa.1)

end ThermalCrystals.Ground.CFinalGDRetained
