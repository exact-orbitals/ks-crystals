module

public import ThermalCrystals.GibbsFieldComparison
public import ThermalCrystals.GibbsFieldCollar
public import ThermalCrystals.RadialSmear

/-! The expected field energy in a bounded set is bounded uniformly in the supercell and in the
position of the set, if the total field energy is at most proportional to the volume and the law of
the configuration is invariant under primitive translations. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Interacting
open CubePartition

variable {Λ : Lattice}

/-- The expected field energy in every translate of `O` is bounded by a constant independent of
the supercell. -/
def UniformCollarEnergy {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) (η : NeutralSmear)
    (O : Set Phys) : Prop :=
  ∃ D : NNReal, ∀ l (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ a : Fin 3 → ℝ,
    (∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy O (fullSmearChart B.toGibbsCell η x a))
      ∂B.configurationLaw) ≤ (D : ℝ≥0∞)

/-- For smears of arbitrarily small radius the expected field energy in every bounded set is
bounded uniformly in the supercell, in the states of the family, and in the position of the set. -/
def LocalFieldBound {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β) : Prop :=
  ∀ d > (0:ℝ), ∃ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile ∧ 4*a < d ∧
    ∀ O : Set Phys, IsCompact O → UniformCollarEnergy 𝒮 η O

/-- For a compact set `O` there is a number `K` such that, in every invariant mixture, the expected
squared field in every translate of `O` is at most `K` times the average per primitive cell. -/
theorem field_square_collar_le (Λ : Lattice) {O : Set Phys} (hO : IsCompact O) :
    ∃ K : ℕ, ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : StateMixture M β l hl), B.Invariant →
      ∀ (η : NeutralSmear) (p : Fin 3 → ℝ),
      let S := Λ.supercell l hl
      (∫ v in O, B.expectedFieldSquare η (toCell (p+toCoord S v))) ≤
        (K:ℝ)*((∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S)/(l:ℝ)^3) := by
  obtain ⟨K, hK⟩ := primitive_field_collar Λ hO
  refine ⟨K, fun M l hl β B inv η p => ?_⟩
  intro S
  let f := B.expectedFieldSquare η
  obtain ⟨F, hF⟩ := descend_period l hl (B.continuous_expectedFieldSquare η)
    (B.expectedFieldSquare_translate inv η)
  have hpos (θ : Cell) : 0 ≤ F θ := by
    obtain ⟨r, hr⟩ := DivisibleBy.surjective_smul Cell ℤ (show (l : ℤ) ≠ 0 by omega) θ
    have hk : l • r = θ := by simpa only [natCast_zsmul] using hr
    rw [← hk, hF]
    exact B.expectedFieldSquare_nonneg η r
  let b := l • toCell p
  have fold (v : Phys) : l • toCell (p + toCoord S v) = Λ.lift id v + b := by
    have eqn := congrFun (primitive_lift_fold Λ l hl (id : Cell → Cell)) v
    change l • toCell (toCoord S v) = Λ.lift id v at eqn
    change l • (toCell p + toCell (toCoord S v)) = _
    rw [nsmul_add, eqn, add_comm]
  have hf := F.continuous.integrable_of_hasCompactSupport (μ := μcell) (.of_compactSpace _)
  have cover := hK l hl F F.continuous.measurable hf hpos b
  rw [primitive_cover_integral Λ l hl hf] at cover
  have mass : (∫ θ, F θ ∂μcell) = ∫ θ, f θ ∂μcell := by
    rw [← integral_fold l hl F.continuous]
    simp only [hF, f]
  have total : (∫ θ, f θ ∂cellMeasure S) = (l : ℝ) ^ 3 * Λ.vol * ∫ θ, f θ ∂μcell := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos S).le, smul_eq_mul,
      supercell_volume]
  have point (v : Phys) : f (toCell (p + toCoord S v)) = F (Λ.lift id v + b) := by
    rw [← fold, hF]
  change (∫ v in O, f (toCell (p + toCoord S v))) ≤
    (K : ℝ) * ((∫ θ, f θ ∂cellMeasure S) / (l : ℝ) ^ 3)
  simp_rw [point]
  rw [total, ← mass]
  exact cover

/-- If the expected total field energy is at most `C ℓ³` in all states of a family of invariant
mixtures, the expected field energy in the translates of `O` is bounded uniformly. -/
theorem uniformCollarEnergy_of_extensive {M : NeutralMotif Λ} {β : ℝ} {𝒮 : StateFamily M β}
    (inv : ∀ l (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, B.Invariant) (η : NeutralSmear) {C : ℝ}
    (ext : ∀ l (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl,
      (∫ θ, B.expectedFieldSquare η θ ∂cellMeasure (Λ.supercell l hl))/(8*Real.pi) ≤ C*(l:ℝ)^3)
    {O : Set Phys} (hO : IsCompact O) : UniformCollarEnergy 𝒮 η O := by
  obtain ⟨K,collar⟩ := field_square_collar_le Λ hO
  let D : ℝ := (K:ℝ) * (8*Real.pi*max C 0)
  refine ⟨D.toNNReal,fun l hl B hB p => ?_⟩
  let S := Λ.supercell l hl
  let I := ∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S
  have lp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have vol : 0 < (l:ℝ)^3 := pow_pos lp _
  have pi8 : 0 < 8*Real.pi := by positivity
  have scaled : I/(8*Real.pi) ≤ max C 0*(l:ℝ)^3 :=
    (ext l hl B hB).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) vol.le)
  have cap : I/(l:ℝ)^3 ≤ 8*Real.pi*max C 0 := (div_le_iff₀ vol).mpr
    (((div_le_iff₀ pi8).mp scaled).trans_eq (by ring))
  rw [B.collar_expectedFieldSquare η p hO]
  exact ENNReal.ofReal_le_ofReal ((collar M l hl β B (inv l hl B hB) η p).trans
    (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg K)))

end ThermalCrystals.Interacting
