module

public import ThermalCrystals.Ground.AngularHardy

/-! # Spectator multiplier moments on a finite sequence of padded charts -/

@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The mass measure of a masked column, including its chart and spectator variables. -/
def maskedColumnMeasure {Ω H : Type*} [MeasurableSpace Ω] [Norm H]
    (μ : Measure Ω) (mask : Ω → ℝ) (F : Ω → H) : Measure Ω :=
  μ.withDensity fun w => ENNReal.ofReal ((mask w)^2 * ‖F w‖^2)

/-- The smooth positive weight associated with a signed field observation. -/
def fieldBracket (v : ℝ) : ℝ := Real.sqrt (1 + v^2)

theorem fieldBracket_one_le (v : ℝ) : 1 ≤ fieldBracket v := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg v]

private theorem fieldBracket_step (v : ℝ) : fieldBracket v ≤ 1 + v^2 / fieldBracket v := by
  have h := fieldBracket_one_le v
  have hs : (fieldBracket v)^2 = 1 + v^2 := Real.sq_sqrt (by positivity)
  have hp : 0 < fieldBracket v := by linarith
  field_simp
  nlinarith

/-- The integer `n` records the exponent `2p` of `⟨M⟩`, and `b` records the power of `S`.
All half-integer field orders are included by letting `n` vary. -/
def multiplierDensity {Ω : Type*} (M S : Ω → ℝ) (n b : ℕ) (w : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (fieldBracket (M w))^n * ENNReal.ofReal (S w)^b

/-- The exact signed-form pairing of the two multiplier tests after their common cutoff
has been removed on the core: `M² ⟨M⟩^{n-1} S^b`. -/
def multiplierPairDensity {Ω : Type*} (M S : Ω → ℝ) (n b : ℕ) (w : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((M w)^2 / fieldBracket (M w)) * multiplierDensity M S n b w

private theorem density_succ {Ω : Type*} (M S : Ω → ℝ) (n b : ℕ) (w : Ω) :
    multiplierDensity M S (n+1) b w ≤ multiplierDensity M S n b w + multiplierPairDensity M S n b w := by
  have hi : ENNReal.ofReal (fieldBracket (M w)) ≤ 1 + ENNReal.ofReal ((M w)^2 / fieldBracket (M w)) := by
    simpa [ENNReal.ofReal_add (show (0:ℝ) ≤ 1 by norm_num) (div_nonneg (sq_nonneg _) (zero_le_one.trans (fieldBracket_one_le _)))]
      using ENNReal.ofReal_le_ofReal (fieldBracket_step (M w))
  calc multiplierDensity M S (n+1) b w
      = ENNReal.ofReal (fieldBracket (M w)) * multiplierDensity M S n b w := by
        simp [multiplierDensity,pow_succ,mul_comm,mul_left_comm]
    _ ≤ (1+ ENNReal.ofReal ((M w)^2 / fieldBracket (M w))) * multiplierDensity M S n b w :=
        mul_le_mul_left hi _
    _ = _ := by simp [add_mul,multiplierPairDensity]

/-- The core on which the two field/count cutoff factors at scale `T` both equal one. -/
def multiplierCore {Ω : Type*} (M S : Ω → ℝ) (T : ℕ) : Set Ω :=
  {w | fieldBracket (M w) ≤ T ∧ S w ≤ T}

private theorem multiplierCore_exhaust {Ω : Type*} (M S : Ω → ℝ) :
    (⋃ T : ℕ, multiplierCore M S T) = univ := by
  apply eq_univ_of_forall
  intro w
  obtain ⟨T,hT⟩ := exists_nat_ge (max (fieldBracket (M w)) (S w))
  exact mem_iUnion.mpr ⟨T,(le_max_left _ _).trans hT,(le_max_right _ _).trans hT⟩

/-- Bootstraps the exact truncated field pairings across nested masks. The input bounds only
that pairing on each finite core, uniformly in the cutoff and in the column/observation.
Each additional field power requires one wider mask. -/
theorem multiplierMoments_of_truncatedPairing {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : ι → ℕ → Measure Ω) (M S : ι → Ω → ℝ)
    (hM : ∀ i, Measurable (M i)) (hS : ∀ i, Measurable (S i))
    (depth : ℕ) (count : ∀ b j, j ≤ depth → ∃ C : ℝ≥0, ∀ i,
      (∫⁻ w, ENNReal.ofReal (S i w)^b ∂μ i j) ≤ C)
    (pair : ∀ n b j, j < depth → ∃ C : ℝ≥0, ∀ i T,
      (∫⁻ w in multiplierCore (M i) (S i) T, multiplierPairDensity (M i) (S i) n b w ∂μ i j) ≤
        C * ((∫⁻ w, multiplierDensity (M i) (S i) n b w ∂μ i (j+1)) +
          ∫⁻ w, multiplierDensity (M i) (S i) n (b+1) w ∂μ i (j+1))) :
    ∀ n b j, j+n ≤ depth → ∃ C : ℝ≥0, ∀ i,
      (∫⁻ w, multiplierDensity (M i) (S i) n b w ∂μ i j) ≤ C := by
  intro n
  induction n with
  | zero =>
    intro b j hj
    obtain ⟨C,hC⟩ := count b j (by omega)
    exact ⟨C, fun i => by simpa [multiplierDensity] using hC i⟩
  | succ n ih =>
    intro b j hj
    obtain ⟨K,hK⟩ := pair n b j (by omega)
    obtain ⟨A,hA⟩ := ih b j (by omega)
    obtain ⟨D,hD⟩ := ih b (j+1) (by omega)
    obtain ⟨E,hE⟩ := ih (b+1) (j+1) (by omega)
    refine ⟨A+K*(D+E), fun i => ?_⟩
    have hdir : Directed (· ⊆ ·) (multiplierCore (M i) (S i)) := by
      apply Monotone.directed_le
      intro a b hab w hw
      exact ⟨hw.1.trans (by exact_mod_cast hab),hw.2.trans (by exact_mod_cast hab)⟩
    have hpair : (∫⁻ w, multiplierPairDensity (M i) (S i) n b w ∂μ i j) ≤ K*((D:ℝ≥0∞)+E) := by
      rw [←setLIntegral_univ, ←multiplierCore_exhaust (M i) (S i),setLIntegral_iUnion_of_directed _ hdir]
      exact iSup_le fun T => (hK i T).trans (mul_le_mul_right (add_le_add (hD i) (hE i)) _)
    have hm : Measurable (multiplierDensity (M i) (S i) n b) := by
      unfold multiplierDensity fieldBracket
      fun_prop (disch := first | exact hM i | exact hS i)
    calc (∫⁻ w, multiplierDensity (M i) (S i) (n+1) b w ∂μ i j)
        ≤ ∫⁻ w, multiplierDensity (M i) (S i) n b w + multiplierPairDensity (M i) (S i) n b w ∂μ i j :=
          lintegral_mono (density_succ (M i) (S i) n b)
      _ ≤ _ := by rw [lintegral_add_left hm]; simpa using add_le_add (hA i) hpair

end ThermalCrystals.Ground.ColumnRegularity
