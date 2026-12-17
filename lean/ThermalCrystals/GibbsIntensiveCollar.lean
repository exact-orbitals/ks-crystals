import ThermalCrystals.GibbsFieldOfShortRange
import ThermalCrystals.GibbsPrimitiveTranslation
import ThermalCrystals.GibbsAveragedShellWork

/-! # Intensive single-center field on the actual physical count shells -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
open WardShell

/-- Each actual collar obeys the averaged geometric bound because primitive
translation preserves the full configuration law, including degenerate levels. -/
theorem physical_field_collar (Λ : Lattice) {O : Set Phys} (hO : IsCompact O) :
    ∃ K : ℕ, ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : GibbsCell M β l hl)
      (η : NeutralSmear) (p : Fin 3 → ℝ),
      let S := Λ.supercell l hl
      (∫ v in O, B.expectedFieldSquare η (toCell (p+toCoord S v))) ≤
        (K:ℝ)*((∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S)/(l:ℝ)^3) := by
  obtain ⟨K,bound⟩ := averaged_gibbs_field_collar Λ hO
  refine ⟨K,fun M l hl β B η p => ?_⟩
  intro S
  let q (j : Fin 3 → Fin l) := toCell (fun i => ((j i : ℕ):ℝ)/l)
  have period (j) : l • q j=0 := by
    funext i
    apply (AddCircle.nsmul_eq_zero_iff (show 0 < l by omega)).2
    exact ⟨j i,(j i).isLt,by simp [q,toCell]⟩
  have move (j θ) : B.expectedFieldSquare η (θ+q j) = B.expectedFieldSquare η θ :=
    B.expectedFieldSquare_translate η _ (period j) (B.configurationLaw_primitive _ (period j)) θ
  have h := bound M l hl β B η p
  change (∑ j, ∫ v in O, B.expectedFieldSquare η (toCell (p+toCoord S v)+q j))/(l:ℝ)^3 ≤ _ at h
  have lne : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  simpa only [move,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero 3 lne)] using h

/-- The intensive collar input now follows for every center and volume from
the sole remaining per-level short-range stability estimate. -/
theorem intensive_collar_of_short_range {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (K₀ : ℝ) (c : ∀ l : ℕ, 1 ≤ l → ℝ)
    (stability : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) n,
      c l hl+a*B.levelKineticEnergy n+B.levelDirichletEnergy η n-K₀*(l:ℝ)^3 ≤ B.levels.energy n+c l hl)
    {O : Set Phys} (hO : IsCompact O) : UniformGibbsCollarEnergy Λ M β η O := by
  obtain ⟨U,estimate⟩ := canonical_field_of_short_range M η hβ ha K₀ c stability
  obtain ⟨K,collar⟩ := physical_field_collar Λ hO
  let D : ℝ := (K:ℝ) * (8*Real.pi*max U 0)
  refine ⟨D.toNNReal,fun l hl B p => ?_⟩
  let S := Λ.supercell l hl
  let I := ∫ θ, B.expectedFieldSquare η θ ∂cellMeasure S
  have lp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have vol : 0 < (l:ℝ)^3 := pow_pos lp _
  have pi8 : 0 < 8*Real.pi := by positivity
  have scaled : I/(8*Real.pi) ≤ max U 0*(l:ℝ)^3 :=
    (estimate l hl B).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) vol.le)
  have cap : I/(l:ℝ)^3 ≤ 8*Real.pi*max U 0 := (div_le_iff₀ vol).mpr
    (((div_le_iff₀ pi8).mp scaled).trans_eq (by ring))
  rw [B.collar_expectedFieldSquare η p hO]
  exact ENNReal.ofReal_le_ofReal ((collar M l hl β B η p).trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg K)))

/-- A single tagged count-shell work estimate under the true Gibbs law.
All shell cutoffs are summed, and the two constants are fixed before
the volume, center, shell width or supported anchor is chosen. -/
theorem countShellWork_of_collar {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {β : ℝ}
    {O : Set Phys} (hO : IsCompact O) (collar : UniformGibbsCollarEnergy Λ M β η O) :
    ∃ D : NNReal, ∃ C ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (p : Fin 3 → ℝ) (R h₀ : ℝ) (z : ℕ → Index → SectorConfig (M.q*l^3) → Fin (M.q*l^3) → Phys),
      let S := Λ.supercell l hl
      let h := CountShell.width h₀
      let A := CountShell.event (N:=M.q*l^3) (patch S (toCell p) R h₀)
      0 < h₀ →
      (∀ j, ∀ w ∈ labels R (h j), ∀ v ∈ Metric.closedBall (center (h j) w) (4*h j),
        ∀ y ∈ tsupport η.profile, v-y ∈ O) →
      (∀ j, ∀ x ∈ A j, ∀ w ∈ labels R (h j), ∀ i, theta S (toCell p) (h j) w (x i).1 ≠ 0 →
        z j w x i ∈ Metric.closedBall (center (h j) w) (4*h j)) →
      B.countShellWork η p R h₀ z ≤ ENNReal.ofReal (32000*h₀^2*smearMass η.profile)*D +
        ENNReal.ofReal (250*C*h₀^4) := by
  obtain ⟨D,bound⟩ := collar
  obtain ⟨C,hC,work⟩ := sum_gibbs_hamiltonian_work Λ η
  exact ⟨D,C,hC,fun l hl B p R h₀ z hpos support anchor =>
    (work M l hl β B p R h₀ O z hO hpos support anchor).trans
      (by gcongr; exact bound l hl B p)⟩

end ThermalCrystals.PhysicalBoundary
