import ThermalCrystals.Ground.CFinalCoefficientAllMasks
import ThermalCrystals.Ground.CFinalGlueStatements
import ThermalCrystals.Ground.CFinalGDNuclearReadouts

/-!
# The retained contact obstruction on a single extraction

Apply transport to the surviving degree and remove the centre. If every
off-centre retained trace decayed, the removal modulus would contradict
transport. Keep the resulting nucleus, failed radius, and all lower masks
on the same sequence. No two-hole decay theorem is assumed.
-/

noncomputable section

open Filter Topology Metric Set

namespace ThermalCrystals.Ground

open PhysicalBoundary FieldWeightedJets

variable {Λ : Lattice}

/-- The surviving degree is `q + 1`. The removal cutoff and the retained
radius are fixed before the Theorem J scale is chosen. -/
structure CFinalGDRetained (M : NeutralMotif Λ) (c : Phys) where
  seq : GroundSequence M
  two : ∀ j, 2 ≤ M.q * seq.size j ^ 3
  hn : ∀ j, spectators M (seq.size j) = (spectators M (seq.size j) - 1) + 1
  q : ℕ
  a : ℕ → Fin (2 * (q + 1) + 1)
  ρ_c : ℝ
  centre : OneHoleCentre M c ρ_c (centreCharge M c)
  δ : ℝ
  δ_pos : 0 < δ
  κ : ℝ
  κ_pos : 0 < κ
  floor : ∀ j, κ ≤ ‖oneHoleMaskedTrace (seq.ensemble j) c (centreCharge M c) δ (q + 1) (a j)‖
  lower : ∀ σ > (0 : ℝ), ∀ d < q + 1, ∀ b : Fin (2 * d + 1),
    Tendsto (fun j => ‖oneHoleMaskedTrace (seq.ensemble j) c (centreCharge M c) σ d b‖)
      atTop (𝓝 0)
  rcut : ℝ
  cut_pos : 0 < rcut
  cut_chart : 2 * rcut ≤ ρ_c
  cut_hole : 2 * rcut ≤ oneHolePhysRadius Λ δ
  p : (_ : M.Site) × (Fin 3 → ℤ)
  r : ℝ
  pair : TwoHoleCentreData M c p r r
  ρ : ℝ
  ρ_pos : 0 < ρ
  failed : ¬ Tendsto (fun j =>
    twoHoleRetainedTrace (Λ.supercell (seq.size j) (seq.size_pos j)) (hn j) cut_pos c
      (crystalNucleus M p) ρ (seq.size j)
      (oneHoleMaskedTrace (seq.ensemble j) c (centreCharge M c) δ (q + 1) (a j))) atTop (𝓝 0)

private theorem common_chart (M : NeutralMotif Λ) (c : Phys)
    (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : crystalNucleus M p ≠ c) :
    ∃ r : ℝ, TwoHoleCentreData M c p r r := by
  let R := crystalNucleus M p
  obtain ⟨u, hu, hcu⟩ := exists_chartSeparated M c
  obtain ⟨v, hv, hRv⟩ := exists_chartSeparated M R
  have hd : 0 < dist c R := dist_pos.mpr hp.symm
  let r := min (min u v) (dist c R) / 16
  have hr : 0 < r := by dsimp [r]; positivity
  have hru : 16 * r ≤ u := by
    have h := (min_le_left (min u v) (dist c R)).trans (min_le_left u v)
    dsimp [r]
    linarith
  have hrv : 16 * r ≤ v := by
    have h := (min_le_left (min u v) (dist c R)).trans (min_le_right u v)
    dsimp [r]
    linarith
  have hrd : 16 * r ≤ dist c R := by
    dsimp [r]
    linarith [min_le_right (min u v) (dist c R)]
  refine ⟨r, hr, hr, hp, hcu.mono (by linarith), hRv.mono (by linarith), ?_⟩
  apply Set.disjoint_left.2
  intro z hz hz'
  have h₁ : dist c z ≤ 4 * r := by rw [dist_comm]; exact mem_closedBall.mp hz
  have h₂ : dist z R ≤ 4 * r := mem_closedBall.mp hz'
  linarith [dist_triangle c z R]

/-- Absolute convergence at just the off-centre site chosen by transport. -/
def CFinalGDRetained.selectedSummable {M : NeutralMotif Λ} {c : Phys}
    (T : CFinalGDRetained M c) : Prop :=
  ∀ᶠ j in atTop,
    let S := Λ.supercell (T.seq.size j) (T.seq.size_pos j)
    let z := oneHoleMaskedTrace (T.seq.ensemble j) c (centreCharge M c) T.δ (T.q + 1) (T.a j)
    Summable fun i => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S T.cut_pos (crystalNucleus M T.p) θ : ℂ) •
        singleSelection S (T.hn j) z θ) i‖

/-- The nuclear inputs are needed only on surviving positive degrees at
the retained cutoff. The lower limits are available for every fixed mask. -/
def CFinalGDReadoutsOnSurvivors : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c δ : ℝ},
    OneHoleCentre M c ρ_c (centreCharge M c) → 0 < δ →
    ∀ (m : ℕ), 1 ≤ m → ∀ (G : GroundSequence M),
      (∀ j, 2 ≤ G.size j) →
      ∀ (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
        (a : ℕ → Fin (2 * m + 1)) {κ : ℝ}, 0 < κ →
      (∀ j, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m (a j)‖) →
      (∀ σ > (0 : ℝ), ∀ d < m, ∀ b : Fin (2 * d + 1),
        Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) σ d b‖)
          atTop (𝓝 0)) →
      ∀ hr₀ : 0 < min ρ_c (oneHolePhysRadius Λ δ) / 2,
        CFinalGDNuclearReadouts M c hr₀ G hn
          (fun j => oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) δ m (a j))

/-- Specialize frozen (4) to the same sequence, radius and masked column. -/
theorem cfinalGD_readoutsOnSurvivors_of_h4 (h4 : oneHole_nuclear_chart_regularity_statement) :
    CFinalGDReadoutsOnSurvivors := by
  intro Λ M c ρ_c δ hc hδ m _ G _ hn a κ hκ hfloor _ hr₀
  exact cfinalGD_nuclearReadouts_of_h4 h4 M c hc hδ hr₀
    (by linarith [min_le_left ρ_c (oneHolePhysRadius Λ δ)])
    (by linarith [min_le_right ρ_c (oneHolePhysRadius Λ δ)]) m G hn a hκ hfloor

/-- Extract once, then keep the removal obstruction and the site-specific
absolute convergence together on the extracted sequence. -/
theorem cfinalGD_retained_of_bad_density_of_readouts
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (hRead : CFinalGDReadoutsOnSurvivors)
    (hA : masked_column_budgets_of_patch_inputs_statement)
    (hGT : cfinal_oneHole_patch_moment_inputs_statement)
    (M : NeutralMotif Λ) (c : Phys) (G : GroundSequence M)
    (hbad : Tendsto (fun j => G.density j (greenProjection Λ c)) atTop (𝓝 0)) :
    ∃ T : CFinalGDRetained M c, T.selectedSummable := by
  obtain ⟨ρ_c, hρ_c, hc, G', hsize, m, hm, δ, hδ, κ, hκ, a, hfloor, hlow⟩ :=
    cfinal_surviving_coefficient_all_masks htrace M c G hbad
  have two (j : ℕ) : 2 ≤ M.q * G'.size j ^ 3 := by
    have h8 : 8 ≤ G'.size j ^ 3 := Nat.pow_le_pow_left (hsize j) 3
    exact (show 2 ≤ G'.size j ^ 3 by omega).trans (Nat.le_mul_of_pos_left _ M.q_pos)
  set Z := centreCharge M c with hZ
  set b := oneHolePhysRadius Λ δ with hb_def
  have hb : 0 < b := oneHolePhysRadius_pos Λ hδ
  set r₀ := min ρ_c b / 2 with hr₀_def
  have hr₀ : 0 < r₀ := by positivity
  have h2ρ : 2 * r₀ ≤ ρ_c := by rw [hr₀_def]; linarith [min_le_left ρ_c b]
  have h2b : 2 * r₀ ≤ b := by rw [hr₀_def]; linarith [min_le_right ρ_c b]
  have hn : ∀ j, spectators M (G'.size j) = (spectators M (G'.size j) - 1) + 1 :=
    fun j => by
      have := two j
      unfold spectators
      omega
  -- transport budgets from GT and Layer A
  obtain ⟨η, δ_sm, r_η, b', C_mass, C_res, C_fld, C_cnt, L₀, hη, hδ_sm, hlat, h2r, hb', h4r, -,
    hCm, hCr, hCf, hCc, hGTj⟩ := hGT M c ρ_c Z δ hc hδ m
  obtain ⟨C_bud, hCbud, hbudA⟩ := hA M η δ_sm r_η b' hη hδ_sm hlat h2r hb' h4r C_mass C_res C_fld
    C_cnt hCm hCr hCf hCc
  obtain ⟨t₀, C₀, C_Q, C_H, L₁, -, -, -, -, -, hHT⟩ := htrace M c ρ_c Z δ hc hδ m
  obtain ⟨L₂, hfit8⟩ := Transport.chartFits_supercell Λ (8 * b')
  have hbud : ∀ D : ℝ, 0 ≤ D → ∀ᶠ j in atTop,
      Transport.TransportBudgets M η r_η (G'.ensemble j) c D (C_bud / κ ^ 2)
        (normalizeColumn (oneHoleMaskedTrace (G'.ensemble j) c Z δ m (a j))) := by
    intro D hD
    filter_upwards [G'.size_tendsto.eventually_ge_atTop L₀,
      G'.size_tendsto.eventually_ge_atTop L₁, G'.size_tendsto.eventually_ge_atTop L₂]
      with j hj₀ hj₁ hj₂
    obtain ⟨-, hdom, -⟩ := hHT (G'.size j) (G'.size_pos j) hj₁ (G'.ensemble j) (a j)
    exact jetUnnormalizedBudgets_to_transportBudgets hdom hκ (hfloor j)
      (hbudA D hD (G'.size j) (G'.size_pos j) (G'.ensemble j) c _
        (hfit8 (G'.size j) (G'.size_pos j) hj₂)
        (hGTj (G'.size j) (G'.size_pos j) hj₀ (G'.ensemble j) (a j)))
  have hread := hRead M c hc hδ m hm G' hsize hn a hκ hfloor hlow hr₀
  obtain ⟨p, hp, hsum, ρ, hρ, hfailed⟩ :=
    cfinalGD_retainedFailure_of_nuclearReadouts htrace M c hc hδ hr₀ h2b m G' hn a
      hκ hfloor η r_η hη (C_bud / κ ^ 2) hbud hread
  obtain ⟨r, hpair⟩ := common_chart M c p hp
  cases m with
  | zero => omega
  | succ q =>
    exact ⟨⟨G', two, hn, q, a, ρ_c, hc, δ, hδ, κ, hκ, hfloor, hlow, r₀,
      hr₀, h2ρ, h2b, p, r, hpair, ρ, hρ, hfailed⟩, hsum⟩

/-- The original extraction from frozen (4). -/
theorem cfinalGD_retained_of_bad_density
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (hA : masked_column_budgets_of_patch_inputs_statement)
    (hGT : cfinal_oneHole_patch_moment_inputs_statement)
    (M : NeutralMotif Λ) (c : Phys) (G : GroundSequence M)
    (hbad : Tendsto (fun j => G.density j (greenProjection Λ c)) atTop (𝓝 0)) :
    Nonempty (CFinalGDRetained M c) := by
  obtain ⟨T, _⟩ := cfinalGD_retained_of_bad_density_of_readouts htrace
    (cfinalGD_readoutsOnSurvivors_of_h4 h4) hA hGT M c G hbad
  exact ⟨T⟩

end ThermalCrystals.Ground
