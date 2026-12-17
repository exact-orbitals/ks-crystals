import ThermalCrystals.Ground.ShortDefectEstimate

/-! The common Taylor order q+8 leaves at least nine powers after projecting
at any auxiliary degree d ≤ q. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric
open scoped ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport
open private remainder_nine from ThermalCrystals.Ground.ShortDefectEstimate

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Use the same Taylor polynomial for all auxiliary degrees, weakening
only the pointwise bound on its remainder inside the unit ball. -/
theorem aux_nine {d : ℕ} (hd : d ≤ T.q) (b : Fin (2*d+1)) :
    ∃ Y ≥ (0 : ℝ), ∀ {s L A U D : ℝ} {j : ℕ} {ξ : T.TestColumn j}
      {G : Set (ColumnIndex' N(j))} {rem : Phys → Phys → ColumnIndex' N(j) → ℝ},
    L ≤ 1 → T.axisTest s U j ξ → 0 ≤ A → 0 ≤ D →
    (∀ y v : Phys, ‖y‖ < L → ‖v‖ < L → BddSymbol (G.indicator (rem y v)) ∧
      ∀ p ∈ G, |rem y v p| ≤ A * ‖v‖^(T.q+8+1)) →
    ∀ z ∈ ball (0 : Chart d) L,
    (∫⁻ ω, ‖(T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
      ((T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (‖z.1‖ • (ω : Phys),z.2))‖ₑ
      ∂sphMeasure ≤ ENNReal.ofReal D) →
    ‖remTerm d b ‖z.1‖ ξ
      (fun v => (T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (v,z.2)) G (rem z.2)‖ ≤
        Y * A * U * D * ‖z.1‖^9 := by
  have hc : Continuous fun ω : sphere (0 : Phys) 1 => Yk ⟨d,b⟩ (ω : Phys) :=
    (continuous_Yk _).comp continuous_subtype_val
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hY : 0 ≤ max B 0 := le_max_right _ _
  have harmonic (ω : sphere (0 : Phys) 1) : ‖(Yk ⟨d,b⟩ ω : ℂ)‖ ≤ max B 0 := by
    rw [Complex.norm_real]
    exact (hB ω (Set.mem_univ _)).trans (le_max_left _ _)
  refine ⟨max B 0,hY,?_⟩
  intro s L A U D j ξ G rem small test hA hD bound z hz column
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hr := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
  let g := twoHoleSmooth (cellPoint S(j) c) (cellPoint S(j) R) (2*s/(T.seq.size j : ℝ)) N(j)
  have hg : BddSymbol g :=
    ⟨measurable_twoHoleSmooth _ _ _ _,1,abs_twoHoleSmooth_le _ _ _ _⟩
  have map : Continuous fun ω : sphere (0 : Phys) 1 => (‖z.1‖ • (ω : Phys),z.2) := by
    fun_prop
  refine remainder_nine d b (norm_nonneg z.1) hY harmonic test.1 hA hD hg test.2
    (fun v => (T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (v,z.2))
    (G := G) (rem z.2) ?_
    (((T.seq.ensemble j).twoHoleChartColumn_stronglyMeasurable (T.two j) c R).comp_measurable
      map.measurable) column
  intro v hv
  have hvL := hv.trans_lt hr
  obtain ⟨bdd,est⟩ := bound z.2 v hy hvL
  refine ⟨bdd, fun p hp => (est p hp).trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  exact pow_le_pow_of_le_one (norm_nonneg v) (hvL.le.trans small) (by omega)

end ThermalCrystals.Ground.CFinalGDRetained
