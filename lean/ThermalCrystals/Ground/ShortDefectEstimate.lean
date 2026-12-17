import ThermalCrystals.Ground.ShortDefect

/-! The Taylor error has nine powers of the first radius left after projection. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Nat InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport

private theorem defect_power (r : ℝ) (d : ℕ) :
    r⁻¹ ^ d * r ^ (d+8+1) = r ^ 9 := by
  rw [show d+8+1 = d+9 by omega,pow_add,← mul_assoc,← mul_pow]
  by_cases hr : r = 0
  · simp [hr]
  · rw [inv_mul_cancel₀ hr,one_pow,one_mul]

private theorem remainder_nine {S : Lattice} {n : ℕ} (d : ℕ) (b : Fin (2*d+1))
    {r Y A U D : ℝ} (hr : 0 ≤ r) (hY : 0 ≤ Y)
    (harmonic : ∀ ω : sphere (0 : Phys) 1, ‖(Yk ⟨d,b⟩ ω : ℂ)‖ ≤ Y)
    {ξ : ColumnSpace' S n} (test : ‖ξ‖ ≤ U) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {g : ColumnIndex' n → ℝ} (hg : BddSymbol g) (fixed : spectatorMul' S n g ξ = ξ)
    (F : Phys → ColumnSpace' S n) {G : Set (ColumnIndex' n)}
    (rem : Phys → ColumnIndex' n → ℝ)
    (bound : ∀ v : Phys, ‖v‖ = r → BddSymbol (G.indicator (rem v)) ∧
      ∀ p ∈ G, |rem v p| ≤ A * ‖v‖ ^ (d+8+1))
    (meas : StronglyMeasurable fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys)))
    (column : ∫⁻ ω, ‖spectatorMul' S n g (F (r • (ω : Phys)))‖ₑ ∂sphMeasure ≤
      ENNReal.ofReal D) :
    ‖remTerm d b r ξ F G rem‖ ≤ Y * A * U * D * r ^ 9 := by
  let B := A * r ^ (d+8+1)
  have hB : 0 ≤ B := mul_nonneg hA (pow_nonneg hr _)
  have hU := (norm_nonneg _).trans test
  have inv : 0 ≤ r⁻¹ ^ d := pow_nonneg (inv_nonneg.mpr hr) _
  let V := fun ω : sphere (0 : Phys) 1 => spectatorMul' S n g (F (r • (ω : Phys)))
  have mV : AEStronglyMeasurable V sphMeasure :=
    ((spectatorMul' S n g).continuous.comp_stronglyMeasurable meas).aestronglyMeasurable
  have iV : Integrable V sphMeasure := ⟨mV,lt_of_le_of_lt column ENNReal.ofReal_lt_top⟩
  have mass : ∫ ω, ‖V ω‖ ∂sphMeasure ≤ D := by
    rw [integral_norm_eq_lintegral_enorm mV]
    exact ENNReal.toReal_le_of_le_ofReal hD column
  let H := fun ω : sphere (0 : Phys) 1 =>
    (Yk ⟨d,b⟩ ω : ℂ) * inner ℂ ξ
      (spectatorMul' S n (G.indicator (rem (r • (ω : Phys)))) (F (r • (ω : Phys))))
  have cap : ∀ᵐ ω ∂sphMeasure, ‖H ω‖ ≤ Y * (B * U) * ‖V ω‖ := by
    refine ae_of_all _ fun ω => ?_
    let v := r • (ω : Phys)
    have hv : ‖v‖ = r := by
      simp only [v,norm_smul,Real.norm_of_nonneg hr,norm_eq_of_mem_sphere ω,mul_one]
    obtain ⟨bounded,small⟩ := bound v hv
    have point (p : ColumnIndex' n) : |G.indicator (rem v) p| ≤ B := by
      by_cases hp : p ∈ G
      · rw [Set.indicator_of_mem hp]
        simpa only [B,hv] using small p hp
      · rw [Set.indicator_of_notMem hp,abs_zero]
        exact hB
    have swap : inner ℂ ξ (spectatorMul' S n (G.indicator (rem v)) (F v)) =
        inner ℂ (spectatorMul' S n (G.indicator (rem v)) ξ) (spectatorMul' S n g (F v)) := by
      rw [inner_spectatorMul'_left bounded,inner_spectatorMul'_left hg,
        spectatorMul'_comm hg bounded,fixed]
    have action : ‖spectatorMul' S n (G.indicator (rem v)) ξ‖ ≤ B * U :=
      ((spectatorMul' S n _).le_of_opNorm_le
        (norm_spectatorMul'_le bounded.meas hB point) ξ).trans
        (mul_le_mul_of_nonneg_left test hB)
    change ‖(Yk ⟨d,b⟩ ω : ℂ) * inner ℂ ξ
      (spectatorMul' S n (G.indicator (rem v)) (F v))‖ ≤ _
    rw [norm_mul,swap,mul_assoc Y]
    exact mul_le_mul (harmonic ω) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right action (norm_nonneg _))) (norm_nonneg _) hY
  have est : ‖∫ ω, H ω ∂sphMeasure‖ ≤ Y * (B * U) * D := by
    refine (norm_integral_le_of_norm_le (iV.norm.const_mul _) cap).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left mass (mul_nonneg hY (mul_nonneg hB hU))
  unfold remTerm
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg inv]
  refine (mul_le_mul_of_nonneg_left est inv).trans_eq ?_
  unfold B
  rw [← defect_power r d]
  ring

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- The constant depends only on the selected harmonic. The support and
Taylor bounds are exactly those returned by `supported_B` for either test. -/
theorem measuredDefect_le (b : Fin (2*T.q+1)) :
    ∃ Y ≥ (0 : ℝ), ∀ {green : T.TestGreen} {s L Cm CL U D : ℝ}
      {j : ℕ} {ξ : T.TestColumn j}
      {γ : (t : ℕ) → (Fin t → Fin 3) → SectorConfig N(j) → ℝ}
      {G : Set (ColumnIndex' N(j))},
    T.axisTest s U j ξ → 0 ≤ Cm+CL → 0 ≤ D →
    (∀ᵐ p ∂columnMeasure' S(j) N(j), ξ p ≠ 0 → p ∈ G) →
    (∀ p ∈ G, ∀ t, 1 ≤ t → t ≤ T.q+8 → ∀ ι : Fin t → Fin 3,
      T.lowerCoeff green j t ι p.2.2.2 = Cm * γ t ι p.2.2.2) →
    let P := fun y => pairTaylorFn (S(j).lift (green j).value) (R-c+y)
    let f := fun y v => (T.seq.ensemble j).firstTagSymbol (T.two j) (green j) c R s v y
    let rem := fun y v (p : ColumnIndex' N(j)) => f y v p -
      ∑ t ∈ Finset.range (T.q+8+1), ∑ ι : Fin t → Fin 3,
        ((t ! : ℝ)⁻¹ * ∏ i, v (ι i)) * symbolCoeff Cm γ (P y) t ι p
    (∀ y v : Phys, ‖y‖ < L → ‖v‖ < L → BddSymbol (G.indicator (rem y v)) ∧
      ∀ p ∈ G, |rem y v p| ≤ (Cm+CL)*‖v‖^(T.q+8+1)) →
    ∀ z ∈ ball (0 : Chart T.q) L,
    (∫⁻ ω, ‖(T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
      ((T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (‖z.1‖ • (ω : Phys),z.2))‖ₑ
      ∂sphMeasure ≤ ENNReal.ofReal D) →
    ‖T.measuredDefect green s j ξ b z‖ ≤ Y * (Cm+CL) * U * D * ‖z.1‖^9 := by
  have hc : Continuous fun ω : sphere (0 : Phys) 1 => Yk ⟨T.q,b⟩ (ω : Phys) :=
    (continuous_Yk _).comp continuous_subtype_val
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hY : 0 ≤ max B 0 := le_max_right _ _
  have harmonic (ω : sphere (0 : Phys) 1) : ‖(Yk ⟨T.q,b⟩ ω : ℂ)‖ ≤ max B 0 := by
    rw [Complex.norm_real]
    exact (hB ω (Set.mem_univ _)).trans (le_max_left _ _)
  refine ⟨max B 0,hY,?_⟩
  intro green s L Cm CL U D j ξ γ G test hA hD carry agree P f rem bound z hz column
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have hr := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
  have atRadius (v : Phys) (hv : ‖v‖ = ‖z.1‖) :=
    bound z.2 v hy (hv.trans_lt hr)
  have eq := T.defect_eq (green := green) (s := s) (j := j) (ξ := ξ)
    (Cm := Cm) (γ := γ) (G := G) b z carry agree (fun v hv => (atRadius v hv).1)
  rw [← eq]
  let g := twoHoleSmooth (cellPoint S(j) c) (cellPoint S(j) R) (2*s/(T.seq.size j : ℝ)) N(j)
  have hg : BddSymbol g :=
    ⟨measurable_twoHoleSmooth _ _ _ _,1,abs_twoHoleSmooth_le _ _ _ _⟩
  have map : Continuous fun ω : sphere (0 : Phys) 1 => (‖z.1‖ • (ω : Phys),z.2) := by
    fun_prop
  exact remainder_nine T.q b (norm_nonneg z.1) hY harmonic test.1 hA hD hg test.2
    (fun v => (T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (v,z.2))
    (G := G) (rem z.2) atRadius
    (((T.seq.ensemble j).twoHoleChartColumn_stronglyMeasurable (T.two j) c R).comp_measurable
      map.measurable) column

end ThermalCrystals.Ground.CFinalGDRetained
