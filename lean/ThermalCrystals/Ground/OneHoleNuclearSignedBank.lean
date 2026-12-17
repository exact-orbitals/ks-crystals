import ThermalCrystals.Ground.OneHoleNuclearTaggedHardy
import ThermalCrystals.Ground.OneHoleNuclearOriginalProbe
import ThermalCrystals.WeightedShellCoulombBank

/-! # Signed commutator over an arbitrary finite set of Fourier probes

The mode sum precedes the pole estimates. The remaining integrals have
no dependence on the mode set. Both retain the selected label, so the
factor n must still be exchanged against the sum over labels.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic Transport
open private shortPole_measurable_joint from ThermalCrystals.WeightedShellCoulombBank

private theorem split_price (μ d e R u : ℝ≥0∞) (N θ G P : ℝ) (hn : 0 ≤ N)
    (h : θ ≠ 0 → G ≠ 0 → R ≤ 2 * d + 2 * (2 * e + 2 * μ * ENNReal.ofReal (P^2))) :
    ENNReal.ofReal (N * θ^2) * R * (ENNReal.ofReal (G^2) * u) ≤
      ENNReal.ofReal (N * θ^2) * (2 * d + 2 * (2 * e)) * (ENNReal.ofReal (G^2) * u) +
        (4 * μ) * (ENNReal.ofReal (N * G^2 * θ^2 * P^2) * u) := by
  by_cases ht : θ = 0
  · simp [ht]
  by_cases hg : G = 0
  · simp [hg]
  refine (mul_le_mul' (mul_le_mul' le_rfl (h ht hg)) le_rfl).trans_eq ?_
  simp only [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hn (sq_nonneg G)) (sq_nonneg θ)),
    ENNReal.ofReal_mul (mul_nonneg hn (sq_nonneg G)), ENNReal.ofReal_mul hn]
  ring

private theorem gated_density {S : Lattice} {n : ℕ} (χ : C(Cell,ℝ)) (j : ℕ)
    (u : FermionSpace S n) :
    ∀ᵐ q ∂fermionConfigMeasure S n, ‖(physicalShell S n χ j u).val q‖ₑ^2 =
      ENNReal.ofReal (shellGate j (∑ i, χ (q i).1)^2) * ‖u.val q‖ₑ^2 := by
  filter_upwards [countMultiplier_ae S χ ⟨shellGate j, (shellGate_smooth j).continuous⟩ u] with q hq
  change ‖(countMultiplier S n χ _ u).val q‖ₑ^2 = _
  rw [hq, eNorm_mul, mul_pow, enorm_complex_real, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rfl

private theorem add_old_price {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f old : α → ℝ≥0∞) (c H : ℝ≥0∞) (mo : Measurable old)
    (hardy : (∫⁻ q, old q ∂ν) ≤ H) :
    (∫⁻ q, f q + c * old q ∂ν) ≤ (∫⁻ q, f q ∂ν) + c * H := by
  rw [lintegral_add_right f (mo.const_mul c), lintegral_const_mul c mo]
  exact add_le_add le_rfl (mul_le_mul' le_rfl hardy)

private theorem signed_profile_integral {S : Lattice} {m : ℕ} (i : Fin m)
    (U : Set Cell) (hU : MeasurableSet U) (θ χ : C(Cell,ℝ)) (j : ℕ)
    (u : FermionSpace S m) (V : SectorConfig m → ℝ) (mV : Measurable V)
    (R D : SectorConfig m → ℝ≥0∞) (μ T H : ℝ≥0∞) :
    let G (q : SectorConfig m) := shellGate j (∑ t, χ (q t).1)
    let old (q : SectorConfig m) := ENNReal.ofReal ((1 + taggedCount U q) * G q^2 *
      (θ (q i).1)^2 * V q^2) * ‖u.val q‖ₑ^2
    let v := physicalShell S m χ j u
    let smooth (q : SectorConfig m) := ENNReal.ofReal ((1 + taggedCount U q) * (θ (q i).1)^2) *
      (2 * D q + 2 * (2 * T)) * ‖v.val q‖ₑ^2
    (∫⁻ q, old q ∂fermionConfigMeasure S m) ≤ H →
    (∀ᵐ q ∂fermionConfigMeasure S m, θ (q i).1 ≠ 0 → G q ≠ 0 →
      R q ≤ 2 * D q + 2 * (2 * T + 2 * μ * ENNReal.ofReal (V q^2))) →
    (∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q) * (θ (q i).1)^2) * R q *
      ‖v.val q‖ₑ^2 ∂fermionConfigMeasure S m) ≤
      (∫⁻ q, smooth q ∂fermionConfigMeasure S m) + (4 * μ) * H := by
  intro G old v smooth hardy price
  have mz : Measurable fun q : SectorConfig m => (q i).1 := measurable_fst.comp (measurable_pi_apply i)
  have mG : Measurable G := (shellGate_smooth j).continuous.measurable.comp
    (Finset.measurable_sum _ fun t _ => χ.continuous.measurable.comp
      (measurable_fst.comp (measurable_pi_apply t)))
  have mo : Measurable old :=
    (((((measurable_taggedCount (N := m) hU).const_add 1).mul (mG.pow_const 2)).mul
      ((θ.continuous.measurable.comp mz).pow_const 2)).mul (mV.pow_const 2)).ennreal_ofReal.mul
      ((Lp.stronglyMeasurable u.val).measurable.eNorm.pow_const 2)
  refine le_trans ?_ (add_old_price (fermionConfigMeasure S m) smooth old (4 * μ) H mo hardy)
  apply lintegral_mono_ae
  filter_upwards [price, gated_density χ j u] with q bound eq
  change ‖v.val q‖ₑ^2 = ENNReal.ofReal (G q^2) * ‖u.val q‖ₑ^2 at eq
  unfold smooth
  rw [eq]
  exact split_price μ (D q) T (R q) (‖u.val q‖ₑ^2) (1 + taggedCount U q)
    (θ (q i).1) (G q) (V q) (add_nonneg zero_le_one (taggedCount_le U q).1) bound

private theorem signed_slot_integral (L : Lattice) (m : ℕ) (u : FermionSpace L m)
    (i : Fin m) (hN : 1 ≤ m) (U : Set Cell) (hU : MeasurableSet U)
    (θ χ : C(Cell,ℝ)) (j : ℕ) (W : SectorConfig m → ℝ)
    (N : ℕ) (Y : SectorConfig m → SectorConfig N) (my : Measurable Y)
    (pole : SectorConfig N → Cell → ℝ)
    (mp : Measurable (fun x : SectorConfig N × Cell => pole x.1 x.2))
    (D : SectorConfig m → ℝ≥0∞) (μ T : ℝ≥0∞) (K B : ℝ) (y : Phys)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let V (q : SectorConfig m) := pole (Y q) (q i).1
    let R : SectorConfig m → ℝ≥0∞ := relocProfile (n := m) L hN W U
    let H : ℝ≥0∞ := 4 * ENNReal.ofReal (K * (K+B)^2) *
      ∫⁻ q : SectorConfig m, oneHoleNuclear_cut_energy (n := m) L i (centredChart L y)
        (fun z : Phys => s3aChartBump hr₀ (z-y)) u.val q ∂fermionConfigMeasure L m
    let G (q : SectorConfig m) := shellGate j (∑ t, χ (q t).1)
    let old (q : SectorConfig m) := ENNReal.ofReal ((1 + taggedCount U q) * G q^2 *
      (θ (q i).1)^2 * V q^2) * ‖u.val q‖ₑ^2
    let v := physicalShell L m χ j u
    let smooth (q : SectorConfig m) := ENNReal.ofReal ((1 + taggedCount U q) * (θ (q i).1)^2) *
      (2 * D q + 2 * (2 * T)) * ‖v.val q‖ₑ^2
    (∫⁻ q, old q ∂fermionConfigMeasure L m) ≤ H →
    (∀ᵐ q ∂fermionConfigMeasure L m, θ (q i).1 ≠ 0 → G q ≠ 0 →
      R q ≤ 2 * D q + 2 * (2 * T + 2 * μ * ENNReal.ofReal (V q^2))) →
    (∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q) * (θ (q i).1)^2) * R q *
      ‖v.val q‖ₑ^2 ∂fermionConfigMeasure L m) ≤
      (∫⁻ q, smooth q ∂fermionConfigMeasure L m) + (4 * μ) * H := by
  intro V R H G old v smooth hardy price
  have mz : Measurable (fun q : SectorConfig m => (q i).1) :=
    measurable_fst.comp (measurable_pi_apply i)
  have mV : Measurable V := mp.comp (my.prodMk mz)
  exact signed_profile_integral (S := L) (m := m) i U hU θ χ j u V mV R D μ T H hardy price

/-- The original smooth signed field, integrated anchor mass and
ungated cut energy pay the whole finite-mode signed commutator.
The bank is specified by its actual average density and support. -/
theorem oneHoleNuclear_signed_bank {Λ : Lattice} (M : NeutralMotif Λ)
    {a r₀ ρ : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) (wide : 2*r₀ ≤ a/2)
    {η : NeutralSmear} (hη : GreenSmear ρ η.profile) (hρ : 8 * ρ ≤ a) :
    ∃ A Z : ℝ, 0 ≤ A ∧ 0 ≤ Z ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l)
      (E : GroundCell M l hl) (c y : Phys) (σ : Fin 2) (hN : 1 ≤ spectators M l)
      (fit : ChartFits (Λ.supercell l hl) (2*r₀)) (j : ℕ) (s : Fin 2),
      let L := Λ.supercell l hl
      let m := spectators M l
      let i : Fin m := ⟨0,hN⟩
      let U := countWindow L y (a/2)
      let μ := spaceSpinMeasure L (Prod.fst ⁻¹' U)
      let θ := (oneHoleNuclear_original_profile L hr₀ y fit).val
      let χ := (physicalCountProfile L y (mul_pos two_pos ha)).val
      let K := weightedShellCap j
      let B := windowNuclearCharge M l hl (countWindow L y a)
      let X := fun q => tagJoin (particles_succ M hl) ((cellPoint L c,σ),q)
      let F := fun q => WardShell.fieldEnergy (closedBall (y-c) (2*a))
        (smearChart L E.cell.green η (chargeList M hl (X q)) (toCoord L c))
      let D := fun q => μ * ENNReal.ofReal (8*a^2*WardShell.smearMass η.profile * F q + 32*A^2*a^4)
      let T := ENNReal.ofReal (2 * (K+Z)^2) * (2 * poleMass a)
      ∀ (u : FermionSpace L m), sectorMemH1 L u.val →
      let v := physicalShell L m χ j u
      ∀ {J : ℕ}, 0 < J → ∀ (g : Fin J → Lp ℂ 2 (spaceSpinMeasure L)),
      (∀ k, ∀ᵐ t ∂spaceSpinMeasure L, t.1 ∉ U → g k t = 0) →
      ∀ {P : ℝ}, 0 ≤ P →
      (∀ᵐ t ∂spaceSpinMeasure L, (J : ℝ)⁻¹ * ∑ k, ‖g k t‖^2 ≤ P) →
      ∀ (C : Fin J → (Fin 3 → ℤ) → FermionSpace L m),
      (∀ k f (x : FermionSpace L m), sectorMemH2 L x.val → inner ℂ x (C k f) =
        replacementKernel L (cutoffPlaneWave L θ s f) (g k) (oneHoleNuclear_fibrePotential E c) x v) →
      ∀ I : Finset (Fin 3 → ℤ),
        ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ k, ∑ f ∈ I, ‖C k f‖^2) ≤
          (m : ℝ≥0∞) * ENNReal.ofReal P *
            ((∫⁻ q, ENNReal.ofReal ((1 + taggedCount U q) * (θ (q i).1)^2) *
              (2 * D q + 2 * (2 * T)) * ‖v.val q‖ₑ^2 ∂fermionConfigMeasure L m) +
             (4 * μ) * (4 * ENNReal.ofReal (K * (K+B)^2) *
              ∫⁻ q, oneHoleNuclear_cut_energy L i (centredChart L y)
                (fun z => s3aChartBump hr₀ (z-y)) u.val q ∂fermionConfigMeasure L m)) := by
  obtain ⟨A, Z, hA, hZ, prices⟩ := oneHoleNuclear_tagged_price M ha hη hρ
  refine ⟨A, Z, hA, hZ, ?_⟩
  filter_upwards [prices, eventually_windowFit Λ ha] with l price hw hl E c y σ hN fit j s
  intro L m i U μ θ χ K B X F D T u hu v J hJ g supp P hP avg C test I
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  refine (oneHoleNuclear_signed_profile_cost E c hN θ v s U hU hJ g supp hP avg C test I).trans
    (mul_le_mul' le_rfl ?_)
  let p := (cellPoint L c,σ)
  let Y := oneHoleNuclear_promote M hl hN p
  have hJoin : Measurable (fun q : SectorConfig m =>
      tagJoin (particles_succ M hl) (p,q)) :=
    (tagJoin (particles_succ M hl)).measurable.comp
      ((measurable_const (a := p)).prodMk measurable_id)
  have my : Measurable Y := by
    refine measurable_pi_iff.mpr fun t => ?_
    exact (measurable_pi_iff.mp hJoin) (oneHoleNuclear_swap M hl hN t)
  refine signed_slot_integral L m u i hN U hU θ χ j
    (oneHoleNuclear_fibrePotential (n := m) E c) (M.q*l^3) Y my
    (shortPole M l hl (positiveShort L η)) (shortPole_measurable_joint M hl η hη)
    D μ T K B y hr₀ ?_ ?_
  · have hcut : 2*r₀ ≤ a := by linarith only [wide, ha]
    have hshort : 2*ρ ≤ a := by linarith only [hρ, hη.radius_pos]
    exact oneHoleNuclear_tagged_hardy (M := M) (hl := hl) ha (hw hl) hr₀ fit hcut
      hη hshort y p hN u.val hu j
  filter_upwards [price hl E c y σ hN] with q bound
  intro ht hg
  have inside : (q i).1 ∈ countWindow L y (a/4) := by
    have hit : (q i).1 ∈ radialCoreBall L y (2*r₀) := Classical.byContradiction fun he =>
      ht (s3aNuclearCutoff_eq_zero_of_notMem L hr₀ y he)
    exact image_mono (closedBall_subset_closedBall (by linarith only [wide] : 2*r₀ ≤ 2*(a/4))) hit
  exact (bound j inside hg).2

end ThermalCrystals.Ground
