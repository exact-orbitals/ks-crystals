module

public import ThermalCrystals.GibbsNonvacuity.GibbsCellOfKato
public import ThermalCrystals.LocalSlaterPairEnergy
public import ThermalCrystals.CountCalibratedGradientCoeff
public import ThermalCrystals.Ground.SelectedDifferenceForm
public import ThermalCrystals.Ground.SelectedNuclearHardy
public import ThermalCrystals.L2Norm

/-! # The square of the kinetic operator of a selected spectator

The second derivatives of a confined spectator are bounded by the one-hole operator applied to
the vector and by the gradient of the spectator weighted with the count of the others. The
constant does not depend on the supercell, on the ground ensemble or on the place.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator Transport SmoothMultiplier ForceBalance LocalEnergy RadialCountCutoff
  FieldWeightedJets

variable {Λ : Lattice} {S : Lattice} {n : ℕ}

theorem mem_radialCoreBall_add {y : Phys} {r : ℝ} {θ : Cell} (h : Phys)
    (hθ : θ ∈ torusBall S y r) : reducePosition S h + θ ∈ torusBall S y (r + ‖h‖) := by
  obtain ⟨x, hx, rfl⟩ := hθ
  refine ⟨h + x, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hx ⊢
    calc _ = ‖(x - y) + h‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · exact greenProjection_add S h x

theorem electronCount_ne_zero_of_mem {B : Set Cell} {q : SectorConfig n} {j : Fin n}
    (h : (q j).1 ∈ B) : electronCount B q ≠ 0 := by
  rw [electronCount_eq_sum]
  refine (Finset.sum_pos' (fun k _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    ⟨j, Finset.mem_univ j, ?_⟩).ne'
  rw [indicator_of_mem h]
  exact zero_lt_one

/-- The potential energy with a hole depends only on the class of the Green function. -/
theorem jetHoleCoulomb_congr_ae (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G G' : Cell → ℝ}
    (hG : G' =ᵐ[μcell] G) (z : Cell) (i : Fin (spectators M l)) :
    ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      jetHoleCoulomb M l hl G' z q = jetHoleCoulomb M l hl G z q ∧
        nuclearPotential M l hl G' (q i).1 = nuclearPotential M l hl G (q i).1 := by
  let _ := M.fintypeSite
  have one (a : Cell) : ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      ∀ k, G' ((q k).1 - a) = G ((q k).1 - a) :=
    ae_all_iff.2 fun k => (qmp_eval_sub _ k a).ae hG
  have two : ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      ∀ k j, j ≠ k → G' ((q k).1 - (q j).1) = G ((q k).1 - (q j).1) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => by
      by_cases h : j = k
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [(quasiMeasurePreserving_pair_difference _ k j h).ae hG] with q hq _ using hq
  filter_upwards [two, one z, ae_all_iff.2 fun j => ae_all_iff.2 fun s =>
    one (nucleusCell M l hl j s)] with q h₁ h₂ h₃
  have nuc (k) : nuclearPotential M l hl G' (q k).1 = nuclearPotential M l hl G (q k).1 :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => by rw [h₃ j s k]
  refine ⟨?_, nuc i⟩
  change (∑ k, ∑ j ∈ Finset.Iio k, G' ((q k).1 - (q j).1)) -
      (∑ k, nuclearPotential M l hl G' (q k).1) + ∑ k, G' ((q k).1 - z) =
    (∑ k, ∑ j ∈ Finset.Iio k, G ((q k).1 - (q j).1)) -
      (∑ k, nuclearPotential M l hl G (q k).1) + ∑ k, G ((q k).1 - z)
  simp only [nuc, h₂]
  congr 2
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj =>
    h₁ k j (Finset.mem_Iio.1 hj).ne

theorem memLp_jetHoleCoulomb_mul (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) (z : Cell)
    (u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hu : sectorMemH2 (Λ.supercell l hl) u) :
    MemLp (fun q => (jetHoleCoulomb M l hl G z q : ℂ) * u q) 2
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) := by
  have e : (fun q => (jetHoleCoulomb M l hl G z q : ℂ) * u q) = fun q =>
      ((∑ k, ∑ j ∈ Finset.Iio k, (G ((q k).1 - (q j).1) : ℂ) * u q) -
        ∑ k, (nuclearPotential M l hl G (q k).1 : ℂ) * u q) +
          ∑ k, (G ((q k).1 - z) : ℂ) * u q := by
    funext q
    change (((∑ k, ∑ j ∈ Finset.Iio k, G ((q k).1 - (q j).1)) -
      (∑ k, nuclearPotential M l hl G (q k).1) + ∑ k, G ((q k).1 - z) : ℝ) : ℂ) * u q = _
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_mul]
  rw [e]
  exact ((memLp_finsetSum _ fun k _ => memLp_finsetSum _ fun j hj =>
    memLp_green_pair_mul hG k j (Finset.mem_Iio.1 hj).ne u hu).sub
      (memLp_finsetSum _ fun k _ => memLp_nuclearPotential_mul hG k u hu)).add
        (memLp_finsetSum _ fun k _ => memLp_green_sub_const_mul hG k z u hu)

/-- **The kinetic square of a selected spectator.** The vector vanishes when a spectator is in
the ball of radius `b` about `c` or when the first spectator is outside a fixed ball about
`y₀`, and it is antisymmetric in the other spectators. The sum of the squared second
derivatives in the first spectator is bounded by the squared norm of the operator applied to
the vector and by the squared gradient weighted with the squared count of the others. -/
theorem selected_kinetic_sq_le (M : NeutralMotif Λ) {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) :
    ∃ C ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (c y₀ : Phys) {m : ℕ} (hm : spectators M l = m + 1),
      let S := Λ.supercell l hl
      let μ := fermionConfigMeasure S (spectators M l)
      let s := tagIndex hm
      ∀ {P : WeightedDerivatives.Profile S} {A : ℝ}, ProfileBound P A →
        (∀ θ ∈ torusBall S y₀ R, P.val θ = 1) →
        ∀ (v F : SpaceSpinL2 S (spectators M l)) (hv : sectorMemH2 S v),
        (∀ τ : Equiv.Perm (Fin (spectators M l)), τ s = s →
          fermionPerm S τ v = ((Equiv.Perm.sign τ : ℤ) : ℂ) • v) →
        (∀ᵐ q ∂μ, electronCount (torusBall S c b) q ≠ 0 → v q = 0) →
        (∀ᵐ q ∂μ, (q s).1 ∉ torusBall S y₀ ρ → v q = 0) →
        (F =ᵐ[μ] fun q => sectorKinOp S v hv q +
          ((jetHoleCoulomb M l hl E.cell.green (reducePosition S c) q - E.groundEnergy : ℝ) : ℂ) *
            v q) →
        ∀ T : Finset (SectorSpin (spectators M l) × SectorFreq (spectators M l)),
          ∑ a ∈ T, (2 * S.kin 0 (a.2 s)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 ≤
            C * (‖F‖ ^ 2 +
              ∑ d, ‖mult S (otherCount P.val s) (hardySectorGradient S v s d)‖ ^ 2 +
                ‖v‖ ^ 2) := by
  obtain ⟨C₁, hC₁, R, hR, L₁, head⟩ :=
    selected_head_form_lower M (half_pos hb) (show 0 ≤ 2 * ρ by positivity)
  obtain ⟨C₂, hC₂, L₂, nuc⟩ := nuclearPotential_mul_sq_le M hρ
  obtain ⟨B, hB, floor⟩ := Crowding.green_trial_pair_floor Λ
  have hvol := vol_pos Λ
  let D := (M.q : ℝ) / Λ.vol
  have hD : 0 ≤ D := by positivity
  refine ⟨Real.pi ^ 2 * (24 * C₁ + 24 + 24 * C₂ + 4 * Real.pi * D), by positivity, R, hR,
    max L₁ L₂, ?_⟩
  intro l hl large E c y₀ m hm S μ s P A hP hPR v F hv anti hole conf hF T
  let z := reducePosition S c
  let G := E.cell.green
  have hG : IsPeriodicGreen S G := E.cell.green_eq
  let G' := evenGreen hG
  have eqG : G' =ᵐ[μcell] G := evenGreen_ae hG
  have hG' : IsPeriodicGreen S G' := GibbsNonvacuity.isPeriodicGreen_congr hG eqG.symm
  have hs (k : Fin (spectators M l)) : s ≤ k := by
    rw [Fin.le_def]
    exact Nat.zero_le _
  obtain ⟨Q, hQ, split⟩ := selected_potential_split M l hl G' z hs
  let Ω (q : SectorConfig (spectators M l)) : ℝ :=
    jetHoleCoulomb M l hl G' z q + nuclearPotential M l hl G' (q s).1 - E.groundEnergy
  have hΩ (q) : Ω q = selectedRepulsion G' z s q + (Q q - E.groundEnergy) := by
    have rep : selectedRepulsion G' z s q =
        G' ((q s).1 - z) + ∑ k ∈ Finset.univ.erase s, G' ((q k).1 - (q s).1) := by
      rw [selectedRepulsion, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      refine congrArg₂ _ (by simp [repeller]) (Finset.sum_congr rfl fun k hk => ?_)
      rw [repeller, ite_eq_right (Finset.ne_of_mem_erase hk), ← neg_sub]
      exact evenGreen_neg hG _
    simp only [Ω]
    rw [split, rep]
    ring
  have hQ' : IndependentOf S s fun q => Q q - E.groundEnergy := fun h q =>
    congrArg (· - E.groundEnergy) (hQ h q)
  have congrV := jetHoleCoulomb_congr_ae M l hl eqG z s
  let U := (memLp_nuclearPotential_mul (M := M) (hl := hl) hG s v hv).toLp _
  have hU : U =ᵐ[μ] fun q => (nuclearPotential M l hl G (q s).1 : ℂ) * v q :=
    MemLp.coeFn_toLp _
  let X := F - sectorKinOp S v hv + U
  have hX : X =ᵐ[μ] fun q => (Ω q : ℂ) * v q := by
    filter_upwards [Lp.coeFn_add (F - sectorKinOp S v hv) U, Lp.coeFn_sub F (sectorKinOp S v hv),
      hU, hF, congrV] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.add_apply, h₂, Pi.sub_apply, h₃, h₄]
    simp only [Ω, h₅.1, h₅.2]
    push_cast
    ring
  let g := otherCount P.val s
  let K := C₁ * (4 * ∑ d, ‖mult S g (hardySectorGradient S v s d)‖ ^ 2)
  have hK : 0 ≤ K := by positivity
  let r₀ := min (b / 2) ρ
  have hr₀ : 0 < r₀ := lt_min (half_pos hb) hρ
  have hBl : ∀ᵐ θ ∂μcell, -(B / l) ≤ G' θ := floor l hl hG'
  have low : ∀ h : Phys, ‖h‖ ≤ r₀ → ∀ hD : sectorMemH2 S (v - tagTranslate S s h v),
      (1 / 2 : ℝ) * ∑ d, ‖hardySectorGradient S (v - tagTranslate S s h v) s d‖ ^ 2 -
        K * ‖h‖ ^ 2 ≤ energyForm S Ω (v - tagTranslate S s h v) hD := by
    intro h hh hD
    let u := v - tagTranslate S s h v
    have hu : ∀ᵐ q ∂μ, u q = v q - v (sectorDisplace S (Pi.single s h) q) := by
      filter_upwards [Lp.coeFn_sub v (tagTranslate S s h v),
        sectorTranslate_apply_ae S (Pi.single s h) v] with q h₁ h₂
      rw [h₁, Pi.sub_apply]
      exact congrArg _ h₂
    have move := (sectorDisplace_preserving S (Pi.single s h)).quasiMeasurePreserving
    have moved (q : SectorConfig (spectators M l)) :
        (sectorDisplace S (Pi.single s h) q s).1 = reducePosition S h + (q s).1 := by
      simp only [sectorDisplace, Pi.single_eq_same]
    have hole' : ∀ᵐ q ∂μ, electronCount (torusBall S c (b / 2)) q ≠ 0 → u q = 0 := by
      filter_upwards [hu, hole, move.ae hole] with q h₁ h₂ h₃ hq
      obtain ⟨j, hj⟩ := exists_mem_of_electronCount_ne_zero hq
      have near : (q j).1 ∈ torusBall S c b :=
        torusBall_mono S (by rw [dist_self]; linarith) hj
      have near' : (sectorDisplace S (Pi.single s h) q j).1 ∈ torusBall S c b := by
        by_cases hjs : j = s
        · rw [hjs, moved, ← hjs]
          refine torusBall_mono S ?_ (mem_radialCoreBall_add h hj)
          have := hh.trans (min_le_left _ _)
          rw [dist_self]
          linarith
        · rwa [sectorDisplace_single_of_ne hjs]
      rw [h₁, h₂ (electronCount_ne_zero_of_mem near), h₃ (electronCount_ne_zero_of_mem near'),
        sub_zero]
    have conf' : ∀ᵐ q ∂μ, (q s).1 ∉ torusBall S y₀ (2 * ρ) → u q = 0 := by
      filter_upwards [hu, conf, move.ae conf] with q h₁ h₂ h₃ hq
      have far : (q s).1 ∉ torusBall S y₀ ρ := fun h' =>
        hq (torusBall_mono S (by rw [dist_self]; linarith) h')
      have far' : (sectorDisplace S (Pi.single s h) q s).1 ∉ torusBall S y₀ ρ := by
        intro h'
        rw [moved] at h'
        have back := mem_radialCoreBall_add (-h) h'
        have e : reducePosition S (-h) + (reducePosition S h + (q s).1) = (q s).1 := by
          have := greenProjection_add S (-h) h
          rw [neg_add_cancel, greenProjection_zero] at this
          rw [← add_assoc]
          exact (congrArg (· + (q s).1) this.symm).trans (zero_add _)
        rw [e, norm_neg] at back
        refine hq (torusBall_mono S ?_ back)
        have := hh.trans (min_le_right _ _)
        rw [dist_self]
        linarith
      rw [h₁, h₂ far, h₃ far', sub_zero]
    have anti' : ∀ᵐ p ∂spaceSpinMeasure S, tagSlice S hm u p ∈ FermionSpace S m :=
      ae_tagSlice_mem_fermionSpace_of_fixing hm fun τ hτ => by
        rw [map_sub, fermionPerm_tagTranslate hτ, anti τ hτ, map_smul, smul_sub]
    have form := head l hl ((le_max_left _ _).trans large) E c y₀ hm u hD anti' hole' conf'
    have count := integral_count_difference_le hP
      (measurableSet_radialCoreBall S y₀ R) hPR s h hv
    have i₁ := (re_inner_potential u _
      (memLp_jetHoleCoulomb_mul M l hl hG z u hD).coeFn_toLp).1
    have i₂ := (re_inner_potential (V := fun q => nuclearPotential M l hl G (q s).1) u _
      (memLp_nuclearPotential_mul (M := M) (hl := hl) hG s u hD).coeFn_toLp).1
    have i₃ := integrable_norm_sq_Lp u
    have pot : ∫ q, Ω q * ‖u q‖ ^ 2 ∂μ =
        (∫ q, jetHoleCoulomb M l hl G z q * ‖u q‖ ^ 2 ∂μ) +
          (∫ q, nuclearPotential M l hl G (q s).1 * ‖u q‖ ^ 2 ∂μ) - E.groundEnergy * ‖u‖ ^ 2 := by
      rw [← integral_norm_sq_Lp u, ← integral_const_mul, ← integral_add i₁ i₂]
      refine (integral_congr_ae ?_).trans (integral_sub (i₁.add i₂) (i₃.const_mul _))
      filter_upwards [congrV] with q hq
      simp only [Ω, hq.1, hq.2]
      ring
    have scaled := mul_le_mul_of_nonneg_left count hC₁
    have eK : K * ‖h‖ ^ 2 =
        C₁ * (‖h‖ ^ 2 * (4 * ∑ d, ‖mult S g (hardySectorGradient S v s d)‖ ^ 2)) := by
      simp only [K]
      ring
    rw [energyForm, pot, eK]
    linarith
  refine (sum_second_derivatives_le hG' (evenGreen_measurable hG) hBl hΩ hQ' hv hX hK hr₀ low
    T).trans ?_
  have nucU := nuc l hl ((le_max_right _ _).trans large) E y₀ s v U hv.memH1 conf hU
  have grad (d : Fin 3) : ‖hardySectorGradient S v s d‖ ^ 2 ≤
      ‖mult S g (hardySectorGradient S v s d)‖ ^ 2 := by
    rw [norm_sq_mult, ← integral_norm_sq_Lp]
    refine integral_mono (integrable_norm_sq_Lp _) (integrable_symbol_sq g _) fun q => ?_
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hP.otherCount_ge_one s q))
  have grads := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => grad d
  have sum_eq : sectorKinOp S v hv + X = F + U := by
    simp only [X]
    abel
  have tri : ‖F + U‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * ‖U‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le F U) 2
    nlinarith [sq_nonneg (‖F‖ - ‖U‖)]
  have density : (spectators M l : ℝ) / S.vol ≤ D := by
    have hl' : (0 : ℝ) < (l : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 hl) 3
    rw [supercell_volume, div_le_div_iff₀ (by positivity) hvol]
    have : (spectators M l : ℝ) ≤ M.q * (l : ℝ) ^ 3 := by
      have : spectators M l ≤ M.q * l ^ 3 := Nat.sub_le _ _
      exact_mod_cast this
    calc _ ≤ M.q * (l : ℝ) ^ 3 * Λ.vol := by gcongr
      _ = _ := by ring
  let Y := ∑ d, ‖mult S g (hardySectorGradient S v s d)‖ ^ 2
  have hY : 0 ≤ Y := by positivity
  have hYU : ‖U‖ ^ 2 ≤ C₂ * (Y + ‖v‖ ^ 2) :=
    nucU.trans (mul_le_mul_of_nonneg_left (add_le_add_left grads _) hC₂)
  have dens : 4 * Real.pi * (spectators M l / S.vol) * ‖v‖ ^ 2 ≤
      4 * Real.pi * D * ‖v‖ ^ 2 := by gcongr
  rw [sum_eq, mul_assoc (Real.pi ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h₁ : 0 ≤ C₁ * ‖F‖ ^ 2 := by positivity
  have h₂ : 0 ≤ C₁ * ‖v‖ ^ 2 := by positivity
  have h₃ : 0 ≤ C₂ * ‖F‖ ^ 2 := by positivity
  have h₄ : 0 ≤ Real.pi * D * ‖F‖ ^ 2 := by positivity
  have h₅ : 0 ≤ Real.pi * D * Y := by positivity
  have h₆ : 0 ≤ ‖v‖ ^ 2 := by positivity
  change 6 * (C₁ * (4 * Y)) + 12 * ‖F + U‖ ^ 2 + _ ≤ _ * (‖F‖ ^ 2 + Y + ‖v‖ ^ 2)
  nlinarith

end ThermalCrystals.Ground
