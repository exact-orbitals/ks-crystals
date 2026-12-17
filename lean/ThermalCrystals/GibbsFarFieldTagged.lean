import ThermalCrystals.GibbsFarField
import ThermalCrystals.SharedTaggedHessianRelocSplit
import ThermalCrystals.GibbsShortRangeLocalization

/-! # The smeared relocation profile from the count-weighted field energy

`SmearedRelocationProfile` (the far part of the tagged relocation cost) is
reduced to a single estimate, `CountWeightedFieldEnergy`: the
count-weighted local field energy of the smeared configuration potential.

The relocation difference of the smeared Coulomb energy is exactly a
difference of the doubly smeared potential `Ψ` of the configuration, plus the
single-source drop of the moved electron. The shared oscillation bound
`doubleSmear_oscillation_sq` controls the first by the local field energy
`fieldEnergy (closedBall 0 (2a))` of the smeared potential in the chart
centred at the window centre `y`; `doubleSmear_pair_drop` controls the
second. The window has uniformly bounded measure. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

/-! ## The estimate -/

/-- **Count-weighted local field energy at one window radius `a`.** The
Gibbs average of the local energy of the smeared field on the chart ball of
radius `2a` around the window centre, weighted by the window count
`1 + n_{countWindow y (a/2)}` and the tag cutoff `θ_{a/4}²` exactly as in the
relocation profile cost, is at most `A + C·W`. The summand `1` is the
count-weighted mass of the same weight. -/
def CountWeightedFieldEnergyAt (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (η : NeutralSmear)
    (W : ShellCost Λ M β) (k : ℕ) (a : ℝ) (ha : 0 < a) : Prop :=
  ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
    ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
      (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal
        ((1 + taggedCount (countWindow (Λ.supercell l hl) y (a/2)) x) *
          ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val
            (x ⟨0, particles_pos M hl⟩).1)^2 *
          (1 + WardShell.fieldEnergy (closedBall 0 (2*a))
            (fullSmearChart B η x (toCoord (Λ.supercell l hl) y)))) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ≤
      ENNReal.ofReal (A + C * W l hl B y a ha J k)

/-- **The count-weighted field energy.** On windows of every
small radius `a` there is a smear of radius at most `a/8` with the
count-weighted local field energy bound. -/
def CountWeightedFieldEnergy (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ (η : NeutralSmear) (r : ℝ), GreenSmear r η.profile ∧ 8 * r ≤ a ∧
    CountWeightedFieldEnergyAt Λ M β η W k a ha

/-! ## The relocation difference of the smeared Coulomb energy -/

theorem doubleSmearPotential_chargeList_snapshot {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (G : Cell → ℝ) (η : NeutralSmear) (x : SectorConfig (M.q*l^3)) (θ : Cell) :
    doubleSmearPotential (Λ.supercell l hl) G η (chargeList M hl x) θ =
      -snapshotPotential M hl (symmetricSmearPair (Λ.supercell l hl) G η) x θ := by
  classical
  let _ := M.fintypeSite
  simp [doubleSmearPotential, chargeList, snapshotPotential, List.map_ofFn, List.sum_ofFn,
    Finset.sum_map_toList, Fintype.sum_prod_type, Function.comp_def]
  ring

theorem coulomb_update_eq_moveTag {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) (G : Cell → ℝ)
    (x : SectorConfig (M.q*l^3)) (i : Fin (M.q*l^3)) (r : Cell × Fin 2) :
    coulomb M l hl G (Function.update x i r) = coulomb M l hl G (moveTag x i r.1) := by
  have h : ∀ j, (Function.update x i r j).1 = (moveTag x i r.1 j).1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [moveTag]
    · simp [moveTag, Function.update_of_ne hj]
  simp only [coulomb, h]

/-- **Exact relocation difference.** Moving tag `0` from `x₀` to `r` changes
the smeared Coulomb energy by `Ψ(x₀) - Ψ(r) - (K(r - x₀) - K(0))`. -/
theorem smearedCoulomb_relocation {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (x : SectorConfig (M.q*l^3)) (r : Cell × Fin 2) :
    let S := Λ.supercell l hl
    let Ψ := doubleSmearPotential S B.green η (chargeList M hl x)
    let K := symmetricSmearPair S B.green η
    let i : Fin (M.q*l^3) := ⟨0, particles_pos M hl⟩
    smearedCoulomb η l hl B (Function.update x i r) - smearedCoulomb η l hl B x =
      (Ψ (x i).1 - Ψ r.1) - (K (r.1 - (x i).1) - K 0) := by
  intro S Ψ K i
  have hx : moveTag x i (x i).1 = x := by simp [moveTag]
  have e := coulomb_move_difference M hl K x i r.1 (x i).1
  rw [hx] at e
  unfold smearedCoulomb
  rw [coulomb_update_eq_moveTag, e,
    tagPotential_eq_snapshot_sub_self M hl K (symmetricSmearPair_neg S B.green η),
    tagPotential_eq_snapshot_sub_self M hl K (symmetricSmearPair_neg S B.green η)]
  simp only [Ψ, sub_self]
  rw [doubleSmearPotential_chargeList_snapshot, doubleSmearPotential_chargeList_snapshot]
  ring

/-! ## The window has bounded measure -/

open private exists_radial_plateau from ThermalCrystals.GibbsShortRangeLocalization

theorem countWindow_measure_bound (Λ : Lattice) {a : ℝ} (ha : 0 < a) :
    ∃ V ≥ (0:ℝ), ∀ l (hl : 1 ≤ l) (y : Phys),
      cellMeasure (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (a/2)) ≤ ENNReal.ofReal V := by
  obtain ⟨B, J, hJ, hB⟩ := exists_radial_plateau ha
  refine ⟨J, hJ.le, fun l hl y => ?_⟩
  let S := Λ.supercell l hl
  let c : Cell := toCell (toCoord S y)
  let f : Cell → ℝ := fun θ => J * periodizedSmear S B.profile (θ - c)
  have hps : Continuous (periodizedSmear S B.profile) :=
    continuous_of_isSmoothCell (periodizedSmear_smooth S B.smooth B.compact)
  have hf : Continuous f := continuous_const.mul (hps.comp (continuous_id.sub continuous_const))
  have hper (θ : Cell) : 0 ≤ periodizedSmear S B.profile θ := by
    obtain ⟨x, rfl⟩ : ∃ x, toCell x = θ := ⟨_, chart_inputPoint S 0 θ⟩
    rw [periodizedSmear_toCell]
    exact tsum_nonneg fun _ => B.nonneg _
  have hind : (countWindow S y (a/2)).indicator (fun _ => (1:ℝ≥0∞)) ≤ fun θ => ENNReal.ofReal (f θ) := by
    intro θ
    by_cases hθ : θ ∈ countWindow S y (a/2)
    · rw [Set.indicator_of_mem hθ]
      obtain ⟨v, hv, rfl⟩ := hθ
      rw [mem_closedBall, show 2*(a/2) = a by ring] at hv
      have e : toCell (toCoord S v) - c = toCell (toCoord S (v - y)) := by
        rw [show toCoord S (v - y) = toCoord S v - toCoord S y from Matrix.mulVec_sub _ _ _]; rfl
      change (1:ℝ≥0∞) ≤ ENNReal.ofReal (J * periodizedSmear S B.profile (toCell (toCoord S v) - c))
      rw [e, periodizedSmear_toCell]
      have hsum := summable_smear_translates S B (toCoord S (v - y))
      have h0 := hsum.le_tsum 0 (fun m _ => B.nonneg _)
      have h1 : B.profile (fromCoord S (toCoord S (v - y) + fun i => ((0 : Fin 3 → ℤ) i : ℝ))) = 1/J := by
        rw [show (toCoord S (v - y) + fun i => ((0 : Fin 3 → ℤ) i : ℝ)) = toCoord S (v - y) by
          funext i; simp, fromCoord_toCoord]
        have := hB (v - y) (by rw [← dist_eq_norm]; exact hv)
        field_simp; linarith
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have : J * (1/J) = 1 := by field_simp
      rw [h1] at h0
      change 1 ≤ J * ∑' m : Fin 3 → ℤ, B.profile (fromCoord S (toCoord S (v - y) + fun i => (m i : ℝ)))
      nlinarith
    · rw [Set.indicator_of_notMem hθ]; exact zero_le
  have hint : Integrable f (cellMeasure S) := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmeas : MeasurableSet (countWindow S y (a/2)) := measurableSet_radialCoreBall _ _ _
  calc cellMeasure S (countWindow S y (a/2))
      = ∫⁻ θ, (countWindow S y (a/2)).indicator (fun _ => (1:ℝ≥0∞)) θ ∂cellMeasure S := by
        rw [lintegral_indicator_const hmeas, one_mul]
    _ ≤ ∫⁻ θ, ENNReal.ofReal (f θ) ∂cellMeasure S := lintegral_mono hind
    _ = ENNReal.ofReal (∫ θ, f θ ∂cellMeasure S) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun θ =>
          mul_nonneg hJ.le (hper _))).symm
    _ = ENNReal.ofReal J := by
        congr 1
        have htr : (∫ θ, periodizedSmear S B.profile (θ - c) ∂cellMeasure S) =
            ∫ θ, periodizedSmear S B.profile θ ∂cellMeasure S := by
          unfold cellMeasure
          rw [integral_smul_measure, integral_smul_measure, integral_sub_right_eq_self]
        simp only [f]
        rw [integral_const_mul, htr, periodizedSmear_mass S B.smooth B.compact, B.mass, mul_one]

theorem spaceSpin_window (S : Lattice) (U : Set Cell) :
    spaceSpinMeasure S (Prod.fst ⁻¹' U) = 2 * cellMeasure S U := by
  rw [← Set.prod_univ, Measure.prod_prod, Measure.count_univ, mul_comm]
  simp

/-! ## The pointwise relocation profile -/

/-- **Pointwise relocation profile of the smeared Coulomb energy.** For a tag
in the inner window, the profile is at most the window measure times
`8a²‖η‖₂²·fieldEnergy + 32A²a⁴`. -/
theorem relocProfile_smearedCoulomb_le {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) {η : NeutralSmear} {r : ℝ} (hη : GreenSmear r η.profile) {a : ℝ} (ha : 0 < a)
    (hr : 8 * r ≤ a) {A : ℝ} (hA : 0 ≤ A)
    (hdrop : ∀ v w : Phys, |symmetricSmearPair (Λ.supercell l hl) B.green η (greenProjection (Λ.supercell l hl) v) -
        symmetricSmearPair (Λ.supercell l hl) B.green η (greenProjection (Λ.supercell l hl) w)| ≤
          A * (‖v‖^2 + ‖w‖^2))
    (y : Phys) (x : SectorConfig (M.q*l^3))
    (hx : (x ⟨0, particles_pos M hl⟩).1 ∈ countWindow (Λ.supercell l hl) y (a/4)) :
    relocProfile (Λ.supercell l hl) (particles_pos M hl) (smearedCoulomb η l hl B)
        (countWindow (Λ.supercell l hl) y (a/2)) x ≤
      spaceSpinMeasure (Λ.supercell l hl) (Prod.fst ⁻¹' countWindow (Λ.supercell l hl) y (a/2)) *
        ENNReal.ofReal (8*a^2*WardShell.smearMass η.profile *
          WardShell.fieldEnergy (closedBall 0 (2*a)) (fullSmearChart B η x (toCoord (Λ.supercell l hl) y)) +
          32*A^2*a^4) := by
  set S := Λ.supercell l hl
  set i : Fin (M.q*l^3) := ⟨0, particles_pos M hl⟩
  set U := countWindow S y (a/2)
  set F := WardShell.fieldEnergy (closedBall 0 (2*a)) (fullSmearChart B η x (toCoord S y))
  set T := 8*a^2*WardShell.smearMass η.profile * F + 32*A^2*a^4
  have hU : MeasurableSet (Prod.fst ⁻¹' U : Set (Cell × Fin 2)) :=
    measurable_fst (measurableSet_radialCoreBall _ _ _)
  have hsupp : tsupport η.profile ⊆ closedBall 0 r :=
    closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall
  have hr0 : 0 < r := hη.radius_pos
  obtain ⟨w, hw, hwe⟩ := hx
  rw [mem_closedBall, show 2*(a/4) = a/2 by ring] at hw
  have chart (u : Phys) : toCell (toCoord S y + toCoord S (u - y)) = toCell (toCoord S u) := by
    rw [show toCoord S (u - y) = toCoord S u - toCoord S y from Matrix.mulVec_sub _ _ _, add_sub_cancel]
  unfold relocProfile
  rw [show spaceSpinMeasure S (Prod.fst ⁻¹' U) * ENNReal.ofReal T =
      ENNReal.ofReal T * spaceSpinMeasure S (Prod.fst ⁻¹' U) from mul_comm _ _,
    ← lintegral_indicator_const hU]
  refine lintegral_mono fun ρ => ?_
  by_cases hρ : ρ ∈ Prod.fst ⁻¹' U
  · rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hρ]
    obtain ⟨v, hv, hve⟩ := (show ρ.1 ∈ U from hρ)
    rw [mem_closedBall, show 2*(a/2) = a by ring] at hv
    have e := smearedCoulomb_relocation B η x ρ
    simp only at e
    rw [e, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    apply ENNReal.ofReal_le_ofReal
    -- the doubly smeared oscillation
    have osc := doubleSmear_oscillation_sq S B.green_eq η (chargeList M hl x) (toCoord S y)
      (isCompact_closedBall (0:Phys) (2*a)) (h := a/4) (by positivity) (y := w - y) (z := v - y)
      (by rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; linarith)
      (by rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; linarith)
      (by
        intro u hu t ht
        have := hsupp ht
        rw [mem_closedBall, dist_zero_right] at hu this ⊢
        exact (norm_sub_le _ _).trans (by linarith))
    simp only at hwe hve
    rw [chart, chart, hwe, hve] at osc
    -- the single-source drop
    have hd := hdrop (v - w) 0
    have e1 : greenProjection S (v - w) = ρ.1 - (x i).1 := by
      rw [← hve, ← hwe, greenProjection_eq]
      have := chart_toCell_sub S 0 v w
      simpa only [zero_add] using this.symm
    have e0 : greenProjection S 0 = 0 := by
      rw [greenProjection_eq]; change toCell (S.A⁻¹.mulVec 0) = 0; rw [Matrix.mulVec_zero]; rfl
    rw [e1, e0, norm_zero] at hd
    have hvw : ‖v - w‖ ≤ 2*a := by
      rw [← dist_eq_norm]; exact (dist_triangle v y w).trans (by rw [dist_comm y w]; linarith)
    have hd' : |symmetricSmearPair S B.green η (ρ.1 - (x i).1) - symmetricSmearPair S B.green η 0| ≤
        4*A*a^2 := by
      refine hd.trans ?_
      have := pow_le_pow_left₀ (norm_nonneg _) hvw 2
      nlinarith
    have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd' 2
    rw [sq_abs] at hd2
    have hF : WardShell.fieldEnergy (closedBall 0 (2*a)) (smearChart S B.green η (chargeList M hl x) (toCoord S y)) = F := rfl
    rw [hF] at osc
    have hsq : ∀ p q' : ℝ, (p - q')^2 ≤ 2*p^2 + 2*q'^2 := fun p q' => by nlinarith [sq_nonneg (p+q')]
    refine (hsq _ _).trans ?_
    simp only [T]
    nlinarith
  · rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hρ]

/-! ## The smeared relocation profile -/

/-- **`SmearedRelocationProfile` from the count-weighted field energy.** The
far part of the tagged relocation cost follows, for any
cost functional `W`, from `CountWeightedFieldEnergy`. -/
theorem smearedRelocationProfile_of_weighted {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {W : ShellCost Λ M β} {k : ℕ} (h : CountWeightedFieldEnergy Λ M β W k) :
    SmearedRelocationProfile Λ M β W k := by
  obtain ⟨a₀, ha₀, h⟩ := h
  refine ⟨a₀, ha₀, fun a ha hle => ?_⟩
  obtain ⟨η, r, hη, hr, A, C, hC, ev⟩ := h a ha hle
  refine ⟨η, r, hη, hr, ?_⟩
  obtain ⟨Ad, hAd, hdrop⟩ := doubleSmear_pair_drop Λ η
  obtain ⟨V, hV, hvol⟩ := countWindow_measure_bound Λ ha
  set sm := WardShell.smearMass η.profile
  have hsm : 0 ≤ sm := integral_nonneg fun _ => sq_nonneg _
  set κ := 8*a^2*sm + 32*Ad^2*a^4
  have hκ : 0 ≤ κ := by positivity
  set c := 2*V*κ
  have hc : 0 ≤ c := by positivity
  refine ⟨c * A, c * C, by positivity, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*(a/4) by positivity)] with l hev hfit hl B y J
  set S := Λ.supercell l hl
  set i : Fin (M.q*l^3) := ⟨0, particles_pos M hl⟩
  set U := countWindow S y (a/2)
  let wt : SectorConfig (M.q*l^3) → ℝ := fun x => (1 + taggedCount U x) *
    ((physicalCountProfile S y (div_pos ha four_pos)).val (x i).1)^2
  let F : SectorConfig (M.q*l^3) → ℝ := fun x =>
    WardShell.fieldEnergy (closedBall 0 (2*a)) (fullSmearChart B η x (toCoord S y))
  have hF0 (x : SectorConfig (M.q*l^3)) : 0 ≤ F x := integral_nonneg fun _ => sq_nonneg _
  have hwt0 (x : SectorConfig (M.q*l^3)) : 0 ≤ wt x := by
    have : 0 ≤ taggedCount U x := by
      unfold taggedCount regionTagCount; exact Nat.cast_nonneg _
    positivity
  have point (x : SectorConfig (M.q*l^3)) :
      ENNReal.ofReal (wt x) * relocProfile S (particles_pos M hl) (smearedCoulomb η l hl B) U x ≤
        ENNReal.ofReal c * ENNReal.ofReal (wt x * (1 + F x)) := by
    have hθ := countProfile_le_window S y (div_pos ha four_pos) (hfit hl) (x i).1
    by_cases hx : (x i).1 ∈ countWindow S y (a/4)
    · have hp := relocProfile_smearedCoulomb_le B hη ha hr hAd (hdrop l hl B.green B.green_eq) y x hx
      have hT : 8*a^2*sm*F x + 32*Ad^2*a^4 ≤ κ * (1 + F x) := by
        have := hF0 x
        have h1 : 0 ≤ 8*a^2*sm := by positivity
        have h2 : 0 ≤ 32*Ad^2*a^4 * F x := by positivity
        simp only [κ]
        nlinarith
      calc ENNReal.ofReal (wt x) * relocProfile S (particles_pos M hl) (smearedCoulomb η l hl B) U x
          ≤ ENNReal.ofReal (wt x) * (2 * ENNReal.ofReal V * ENNReal.ofReal (κ * (1 + F x))) := by
            gcongr
            refine hp.trans ?_
            rw [spaceSpin_window]
            exact mul_le_mul' (mul_le_mul' le_rfl (hvol l hl y)) (ENNReal.ofReal_le_ofReal hT)
        _ = ENNReal.ofReal c * ENNReal.ofReal (wt x * (1 + F x)) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (hwt0 x), ← ENNReal.ofReal_mul hc]
            congr 1
            simp only [c]
            ring
    · have h0 : (physicalCountProfile S y (div_pos ha four_pos)).val (x i).1 = 0 := by
        have := hθ.2
        rw [Set.indicator_of_notMem hx] at this
        exact le_antisymm this hθ.1.1
      have : wt x = 0 := by simp only [wt, h0]; ring
      rw [this, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  have cost (t : ℕ) : B.relocProfileCost (smearedCoulomb η l hl B) y ha t ≤
      ENNReal.ofReal c * (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (wt x * (1 + F x)) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S (M.q*l^3)) := by
    unfold GibbsCell.relocProfileCost
    rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
    rw [← mul_assoc]
    exact mul_le_mul' (point x) le_rfl
  calc ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
        B.relocProfileCost (smearedCoulomb η l hl B) y ha t
      ≤ ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
        (ENNReal.ofReal c * (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (wt x * (1 + F x)) *
          ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S (M.q*l^3))) := by
        gcongr with t _
        exact cost t
    _ = ENNReal.ofReal c * ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
        (((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (wt x * (1 + F x)) *
          ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S (M.q*l^3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (A + C * W l hl B y a ha J k) := by
        gcongr
        exact hev hl B y J
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring

/-- **`CoulombRelocationCost` from the short profile and the count-weighted
field energy.** -/
theorem coulombRelocationCost_of_weighted {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {k : ℕ}
    (hs : ShortRelocationProfile Λ M β wideCost k) (hf : CountWeightedFieldEnergy Λ M β wideCost k) :
    CoulombRelocationCost Λ M β wideCost k :=
  coulombRelocationCost_of_smear_split hs (smearedRelocationProfile_of_weighted hf)

end ThermalCrystals.PhysicalBoundary
