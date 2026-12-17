import ThermalCrystals.Ground.CrossRadiusPairing
import ThermalCrystals.Ground.CrossRadiusFormPair
import ThermalCrystals.Ground.SlotFormPair
import ThermalCrystals.Ground.SlotChartEquation

/-!
# The finite-volume two-radius stress pairing bound

`pairing_laplacian_bound_of_inputs` with a tag ball `B_{ρz}` and a smaller receiver ball
`B_{ρx}`, `ρx ≤ ρz`. The positive form bound `form_pair_bound` and the cross-radius
off-diagonal bound `crossRadius_offDiagonal` feed `crossRadius_pairing_core` with the
rescaled forms `t W_v`, `t⁻¹ W`; the scale `t` is then optimized, which is the source of the
geometric mean `√(I_z I_x)` and of the gain `ρx ρz²` over the equal-radius `ρ³`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

open private slotPairing_le_sqrt_of_forall slotPairing_volume_ball
  slotPairing_ae_translate slotPairing_shiftedForm_integrableOn slotPairing_hardy_integrableOn
  slotPairing_chartCount_integrableOn from ThermalCrystals.Ground.SlotPairingBound

open private slotMean_mass slotMean_mass_pos from ThermalCrystals.Ground.SlotSupermean

variable {Λ : Lattice}

/-- **Two-radius finite-volume stress pairing bound.** For tests `φ` supported in the receiver
ball `B_{ρx}` and `h` in the tag ball `B_{ρz}`, `ρx ≤ ρz`, the pairing
`⟪∫ h F, ∫ φ S⟫` of the chart column with the stress column is bounded by the geometric mean of
the shifted-stress integrals on the two balls (with the gain `ρx ρz²`), the count term and the
Hardy pole term. -/
theorem crossRadius_stress_pairing_bound :
    ∃ C₁ ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ L₀ : ℕ, ∃ ρ₀ > (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ K ≥ crossRadiusPropNConstant / a ^ 2, ∀ ρx ρz : ℝ, 0 < ρx → ρx ≤ ρz →
        16 * ρz ≤ a / 24 → ρz ≤ ρ₀ →
      ∀ φ h : Space → ℂ, IsTest φ → Continuous h →
        tsupport φ ⊆ closedBall 0 ρx → (∀ x ∉ ball (0 : Phys) ρx, φ x = 0) →
        (∀ x ∉ ball (0 : Phys) ρz, h x = 0) →
      ∀ Cφ Ch : ℝ, (∀ x, ‖φ x‖ ≤ Cφ) → (∀ x, ‖h x‖ ≤ Ch) →
        let n : Phys → ℝ := fun x => E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x))
        IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρz) ∧
        IntegrableOn (fun x => E.chartCount c a (c + x)) (ball (0 : Phys) ρz) ∧
        IntegrableOn (fun x => n x / ‖x‖ ^ 2) (ball (0 : Phys) ρx) ∧
        0 ≤ (∫ x in ball (0 : Phys) ρz, E.shiftedStress c a K (c + x)) ∧
        0 ≤ (∫ x in ball (0 : Phys) ρx, E.shiftedStress c a K (c + x)) ∧
        ‖⟪∫ x, h x • E.chartColumn c x,
            ∫ x, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x)⟫_ℂ‖ ≤
          C₁ * Cφ * Ch *
            (ρx * ρz ^ 2 * Real.sqrt ((∫ x in ball (0 : Phys) ρz, E.shiftedStress c a K (c + x)) *
                ∫ x in ball (0 : Phys) ρx, E.shiftedStress c a K (c + x)) +
              K * (Real.sqrt (ρz ^ 3 * ∫ x in ball (0 : Phys) ρz, E.chartCount c a (c + x)) *
                Real.sqrt (ρx ^ 3 * ∫ x in ball (0 : Phys) ρx, E.chartCount c a (c + x))) +
              centreCharge M c *
                (Real.sqrt (ρz ^ 3 * ∫ x in ball (0 : Phys) ρz, n x) *
                  Real.sqrt (ρx ^ 3 * ∫ x in ball (0 : Phys) ρx, n x / ‖x‖ ^ 2))) := by
  have hD₃ : 0 ≤ crossRadiusPropNConstant := (Classical.choose_spec nuclear_form_lower).1
  set κ := volume.real (ball (0 : Phys) 1) with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  have hm0 := slotMean_mass_pos.le
  refine ⟨Real.sqrt (128 * slotMean_mass * κ) + κ, by positivity, fun {Λ a} ha => ?_⟩
  obtain ⟨L₃, hL₃⟩ := crossRadius_form_pair_bound (Λ := Λ) ha
  obtain ⟨L₅, hL₅⟩ := crossRadius_propN_vector (Λ := Λ) ha
  obtain ⟨ρc, hρc, hchart⟩ := supercell_chart_radius Λ
  refine ⟨max L₃ L₅, ρc / 4, by positivity, fun l hl hle M E c hsep K hK ρx ρz hρx hxz h16 hρ0
    φ h hφ hh hsφ hφB hhB Cφ Ch hCφ hCh => ?_⟩
  intro n
  have hρz : 0 < ρz := hρx.trans_le hxz
  have ha2 : 0 < a ^ 2 := by positivity
  have hK3 := hK
  have hK5 := hK
  have hK0 : 0 ≤ K := le_trans (div_nonneg hD₃ ha2.le) hK3
  obtain ⟨b, hb⟩ := hchart l hl c
  have hball4 : ball c (4 * ρz) ⊆ hardyChartRegion (Λ.supercell l hl) b :=
    (ball_subset_ball (by linarith)).trans hb
  have hball4x : ball c (4 * ρx) ⊆ hardyChartRegion (Λ.supercell l hl) b :=
    (ball_subset_ball (by linarith)).trans hball4
  have hball1 : ball c (2 * ρx) ⊆ hardyChartRegion (Λ.supercell l hl) b :=
    (ball_subset_ball (by linarith)).trans hball4x
  have hsφ' : tsupport φ ⊆ ball 0 (2 * ρx) :=
    hsφ.trans (closedBall_subset_ball (by linarith))
  have haz : 0 < a := ha
  -- inputs
  obtain ⟨hφS, -⟩ := chart_weak_equation E c (2 * ρx) b hball1 φ hφ hsφ'
  obtain ⟨hW, hWv, hQ⟩ := E.crossRadius_offDiagonal (shiftedForm_column E)
    (hL₅ l hl (le_of_max_le_right hle) E) hsep hρx hxz h16 hK5
  have t3 := slotPairing_ae_translate c (hL₃ l hl (le_of_max_le_left hle) E)
  have trec : ∀ᵐ x : Phys, ∀ z' : Cell,
      SpectatorFormDomain E z' (E.column (greenProjection (Λ.supercell l hl) (c + x))) :=
    slotPairing_ae_translate c (ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl)
      E.column_mem_formDomain_receiver)
  have tB1 := slotPairing_ae_translate c (shiftedForm_column E)
  have tsm := slotPairing_shiftedForm_integrableOn E c
  have hlt : ∀ x ∈ ball (0 : Phys) ρx, ‖c + x - c‖ < a / 24 := fun x hx => by
    rw [add_sub_cancel_left]
    rw [mem_ball_zero_iff] at hx
    linarith
  have hsub : ball (0 : Phys) ρx ⊆ ball (0 : Phys) ρz := ball_subset_ball hxz
  have hn : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) ρz) := by
    have h1 := (ball_mass_le_gauss E c 1 ρz hρz).1
    rw [one_mul] at h1
    exact h1
  have hn2 := slotPairing_hardy_integrableOn E c hρx b hball4x
  have hCz := slotPairing_chartCount_integrableOn E c a (ρ := ρz) hρz
  have hCx : IntegrableOn (fun x => E.chartCount c a (c + x)) (ball (0 : Phys) ρx) :=
    hCz.mono_set hsub
  have hWx : IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) ρx) :=
    hW.mono_set hsub
  have hW0 : ∀ᵐ x, x ∈ ball (0 : Phys) ρx → 0 ≤ E.shiftedStress c a K (c + x) := by
    filter_upwards [t3, trec, tB1] with x h3x hrx hB1x hxB
    obtain ⟨h0, -⟩ := h3x c hsep (hlt x hxB) K hK3 _ (hrx _)
    rwa [hB1x] at h0
  have hgood : ∀ᵐ z, z ∈ ball (0 : Phys) ρz →
      IntegrableOn (fun x => E.shiftedForm c a K (c + x) (E.chartColumn c z))
        (ball (0 : Phys) ρx) ∧
      ∀ᵐ x, x ∈ ball (0 : Phys) ρx → 0 ≤ E.shiftedForm c a K (c + x) (E.chartColumn c z) ∧
        ‖⟪E.chartColumn c z, (Λ.supercell l hl).lift E.stressColumn (c + x) +
            ((centreCharge M c / ‖x‖ : ℝ) : ℂ) • E.chartColumn c x⟫_ℂ‖ ≤
          Real.sqrt (E.shiftedForm c a K (c + x) (E.chartColumn c z)) *
              Real.sqrt (E.shiftedStress c a K (c + x)) +
            K * Real.sqrt (E.chartCount c a (c + z)) * Real.sqrt (E.chartCount c a (c + x)) := by
    filter_upwards [trec, tsm] with z hrz hsz hzB
    refine ⟨(hsz a K ρz hsep hρz (by linarith) (mem_ball_zero_iff.1 hzB) _ (hrz _)).mono_set
      hsub, ?_⟩
    filter_upwards [t3] with x h3x hxB
    obtain ⟨h0, h1⟩ := h3x c hsep (hlt x hxB) K hK3 (E.chartColumn c z) (hrz _)
    rw [add_sub_cancel_left] at h1
    exact ⟨h0, h1⟩
  -- the scale optimization
  set Z := centreCharge M c with hZ
  have hZ0 : 0 ≤ Z := centreCharge_nonneg M c
  set Iz := ∫ x in ball (0 : Phys) ρz, E.shiftedStress c a K (c + x) with hIz
  set Ix := ∫ x in ball (0 : Phys) ρx, E.shiftedStress c a K (c + x) with hIx
  have hIx0 : 0 ≤ Ix :=
    integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_ball).2 hW0)
  have hW0z : ∀ᵐ x, x ∈ ball (0 : Phys) ρz → 0 ≤ E.shiftedStress c a K (c + x) := by
    filter_upwards [t3, trec, tB1] with x h3x hrx hB1x hxB
    have hlt' : ‖c + x - c‖ < a / 24 := by
      rw [add_sub_cancel_left]
      rw [mem_ball_zero_iff] at hxB
      linarith
    obtain ⟨h0, -⟩ := h3x c hsep hlt' K hK3 _ (hrx _)
    rwa [hB1x] at h0
  have hIz0 : 0 ≤ Iz :=
    integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_ball).2 hW0z)
  refine ⟨hW, hCz, hn2, hIz0, hIx0, ?_⟩
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0)
  set Q := 128 * slotMean_mass * ρx ^ 2 * ρz * Iz with hQdef
  set R := Ch * Cφ * (K * ((∫ z in ball (0 : Phys) ρz, Real.sqrt (E.chartCount c a (c + z))) *
        ∫ x in ball (0 : Phys) ρx, Real.sqrt (E.chartCount c a (c + x)))) +
      Ch * Cφ * Z * (Real.sqrt (volume.real (ball (0 : Phys) ρz) *
          ∫ x in ball (0 : Phys) ρz, ‖E.chartColumn c x‖ ^ 2) *
        Real.sqrt (volume.real (ball (0 : Phys) ρx) *
          ∫ x in ball (0 : Phys) ρx, ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2)) with hR
  have hVz : volume.real (ball (0 : Phys) ρz) = κ * ρz ^ 3 := slotPairing_volume_ball hρz.le
  have hVx : volume.real (ball (0 : Phys) ρx) = κ * ρx ^ 3 := slotPairing_volume_ball hρx.le
  have hscale : ∀ t > (0 : ℝ),
      ‖⟪∫ x, h x • E.chartColumn c x,
          ∫ x, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x)⟫_ℂ‖ - R ≤
        (t * (Ch * Cφ * Q) + t⁻¹ * (Ch * Cφ * (volume.real (ball (0 : Phys) ρz) * Ix))) / 2 := by
    intro t ht
    have hti : 0 < t⁻¹ := inv_pos.2 ht
    have hq : ∫ z in ball (0 : Phys) ρz, ∫ x in ball (0 : Phys) ρx,
        t * E.shiftedForm c a K (c + x) (E.chartColumn c z) ≤ t * Q := by
      simp_rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hQ ht.le
    have key := crossRadius_pairing_core (ρz := ρz) (ρx := ρx) (E.chartColumn c)
      (fun x => (Λ.supercell l hl).lift E.stressColumn (c + x))
      (E.chartColumn_stronglyMeasurable c).aestronglyMeasurable φ h hφ.1.continuous
      hh hφB hhB hCφ hCh hZ0 hK0
      (fun x => t⁻¹ * E.shiftedStress c a K (c + x)) (fun x => E.chartCount c a (c + x))
      (fun z x => t * E.shiftedForm c a K (c + x) (E.chartColumn c z)) hφS hn hn2
      (hWx.const_mul t⁻¹)
      (by
        filter_upwards [hW0] with x hx hxB
        exact mul_nonneg hti.le (hx hxB))
      hCz hCx (fun x => countForm_nonneg _ _)
      (by
        simp_rw [integral_const_mul]
        exact hWv.const_mul t)
      hq
      (by
        filter_upwards [hgood] with z hz hzB
        obtain ⟨hz1, hz2⟩ := hz hzB
        refine ⟨hz1.const_mul t, ?_⟩
        filter_upwards [hz2] with x hx hxB
        obtain ⟨h0, h1⟩ := hx hxB
        refine ⟨mul_nonneg ht.le h0, h1.trans (le_of_eq ?_)⟩
        rw [Real.sqrt_mul ht.le, Real.sqrt_mul hti.le]
        have : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
          rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
        have e : Real.sqrt t * Real.sqrt (E.shiftedForm c a K (c + x) (E.chartColumn c z)) *
            (Real.sqrt t⁻¹ * Real.sqrt (E.shiftedStress c a K (c + x))) =
            (Real.sqrt t * Real.sqrt t⁻¹) *
              (Real.sqrt (E.shiftedForm c a K (c + x) (E.chartColumn c z)) *
                Real.sqrt (E.shiftedStress c a K (c + x))) := by ring
        rw [e, this, one_mul])
    rw [integral_const_mul, ← hIx] at key
    rw [hR]
    have e2 : Ch * Cφ * ((t * Q + volume.real (ball (0 : Phys) ρz) * (t⁻¹ * Ix)) / 2) =
        (t * (Ch * Cφ * Q) + t⁻¹ * (Ch * Cφ * (volume.real (ball (0 : Phys) ρz) * Ix))) / 2 := by
      ring
    have e3 : Ch * Cφ * ((t * Q + volume.real (ball (0 : Phys) ρz) * (t⁻¹ * Ix)) / 2 +
        K * ((∫ z in ball (0 : Phys) ρz, Real.sqrt (E.chartCount c a (c + z))) *
          ∫ x in ball (0 : Phys) ρx, Real.sqrt (E.chartCount c a (c + x)))) =
        (t * (Ch * Cφ * Q) + t⁻¹ * (Ch * Cφ * (volume.real (ball (0 : Phys) ρz) * Ix))) / 2 +
        Ch * Cφ * (K * ((∫ z in ball (0 : Phys) ρz, Real.sqrt (E.chartCount c a (c + z))) *
          ∫ x in ball (0 : Phys) ρx, Real.sqrt (E.chartCount c a (c + x)))) := by
      rw [mul_add, e2]
    rw [e3] at key
    have key' : ‖⟪∫ x : Space, h x • E.chartColumn c x,
        ∫ x : Space, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x)⟫_ℂ‖ ≤ _ := key
    linarith
  -- optimize the scale
  have hQ0 : 0 ≤ Q := by positivity
  have hVz0 : 0 ≤ volume.real (ball (0 : Phys) ρz) := measureReal_nonneg
  have hP : 0 ≤ Ch * Cφ := mul_nonneg hCh0 hCφ0
  have hopt := slotPairing_le_sqrt_of_forall (X := ‖⟪∫ x, h x • E.chartColumn c x,
      ∫ x, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x)⟫_ℂ‖ - R)
    (I := Ch * Cφ * Q) (m := Ch * Cφ * (volume.real (ball (0 : Phys) ρz) * Ix))
    (mul_nonneg hP hQ0) (mul_nonneg hP (mul_nonneg hVz0 hIx0)) hscale
  set s0 := Real.sqrt (128 * slotMean_mass * κ) with hs0
  have hs00 : 0 ≤ s0 := Real.sqrt_nonneg _
  have hsq : Real.sqrt (Ch * Cφ * (volume.real (ball (0 : Phys) ρz) * Ix) * (Ch * Cφ * Q)) =
      Ch * Cφ * ρx * ρz ^ 2 * s0 * Real.sqrt (Iz * Ix) := by
    have e : Ch * Cφ * (volume.real (ball (0 : Phys) ρz) * Ix) * (Ch * Cφ * Q) =
        (Ch * Cφ * ρx * ρz ^ 2 * s0) ^ 2 * (Iz * Ix) := by
      rw [mul_pow, hs0, Real.sq_sqrt (by positivity), hVz, hQdef]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsq] at hopt
  -- the count and pole parts
  have hBzm : MeasurableSet (ball (0 : Phys) ρz) := measurableSet_ball
  have hBxm : MeasurableSet (ball (0 : Phys) ρx) := measurableSet_ball
  obtain ⟨-, hsCz⟩ := slotPairing_integral_sqrt_le hBzm measure_ball_lt_top hCz
    (fun x _ => countForm_nonneg _ _)
  obtain ⟨-, hsCx⟩ := slotPairing_integral_sqrt_le hBxm measure_ball_lt_top hCx
    (fun x _ => countForm_nonneg _ _)
  have hsCz0 : 0 ≤ ∫ z in ball (0 : Phys) ρz, Real.sqrt (E.chartCount c a (c + z)) :=
    setIntegral_nonneg hBzm fun x _ => Real.sqrt_nonneg _
  have hsCx0 : 0 ≤ ∫ z in ball (0 : Phys) ρx, Real.sqrt (E.chartCount c a (c + z)) :=
    setIntegral_nonneg hBxm fun x _ => Real.sqrt_nonneg _
  have hIC0z : 0 ≤ ∫ x in ball (0 : Phys) ρz, E.chartCount c a (c + x) :=
    setIntegral_nonneg hBzm fun x _ => countForm_nonneg _ _
  have hIC0x : 0 ≤ ∫ x in ball (0 : Phys) ρx, E.chartCount c a (c + x) :=
    setIntegral_nonneg hBxm fun x _ => countForm_nonneg _ _
  have hn0z : 0 ≤ ∫ x in ball (0 : Phys) ρz, n x :=
    setIntegral_nonneg hBzm fun x _ => E.rellichDensity_nonneg _
  have hn20x : 0 ≤ ∫ x in ball (0 : Phys) ρx, n x / ‖x‖ ^ 2 :=
    setIntegral_nonneg hBxm fun x _ => div_nonneg (E.rellichDensity_nonneg _) (sq_nonneg _)
  have hsκ : ∀ u : ℝ, 0 ≤ u → ∀ ρ : ℝ, 0 ≤ ρ → Real.sqrt (κ * ρ ^ 3 * u) =
      Real.sqrt κ * Real.sqrt (ρ ^ 3 * u) := fun u hu ρ hρ => by
    rw [mul_assoc, Real.sqrt_mul hκ0]
  have hκκ : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ0
  set T1 := ρx * ρz ^ 2 * Real.sqrt (Iz * Ix) with hT1
  set T2 := Real.sqrt (ρz ^ 3 * ∫ x in ball (0 : Phys) ρz, E.chartCount c a (c + x)) *
    Real.sqrt (ρx ^ 3 * ∫ x in ball (0 : Phys) ρx, E.chartCount c a (c + x)) with hT2
  set T3 := Real.sqrt (ρz ^ 3 * ∫ x in ball (0 : Phys) ρz, n x) *
    Real.sqrt (ρx ^ 3 * ∫ x in ball (0 : Phys) ρx, n x / ‖x‖ ^ 2) with hT3
  have hT10 : 0 ≤ T1 := by positivity
  have hT20 : 0 ≤ T2 := by positivity
  have hT30 : 0 ≤ T3 := by positivity
  have hRc : Ch * Cφ * (K * ((∫ z in ball (0 : Phys) ρz, Real.sqrt (E.chartCount c a (c + z))) *
        ∫ x in ball (0 : Phys) ρx, Real.sqrt (E.chartCount c a (c + x)))) ≤
      Ch * Cφ * (K * (κ * T2)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) hP
    calc (∫ z in ball (0 : Phys) ρz, Real.sqrt (E.chartCount c a (c + z))) *
          ∫ x in ball (0 : Phys) ρx, Real.sqrt (E.chartCount c a (c + x))
        ≤ Real.sqrt (volume.real (ball (0 : Phys) ρz) *
              ∫ x in ball (0 : Phys) ρz, E.chartCount c a (c + x)) *
            Real.sqrt (volume.real (ball (0 : Phys) ρx) *
              ∫ x in ball (0 : Phys) ρx, E.chartCount c a (c + x)) :=
          mul_le_mul hsCz hsCx hsCx0 (Real.sqrt_nonneg _)
      _ = κ * T2 := by
          rw [hVz, hVx, hsκ _ hIC0z ρz hρz.le, hsκ _ hIC0x ρx hρx.le, hT2]
          linear_combination
            (Real.sqrt (ρz ^ 3 * ∫ x in ball (0 : Phys) ρz, E.chartCount c a (c + x)) *
              Real.sqrt (ρx ^ 3 * ∫ x in ball (0 : Phys) ρx, E.chartCount c a (c + x))) * hκκ
  have hRp : Ch * Cφ * Z * (Real.sqrt (volume.real (ball (0 : Phys) ρz) *
          ∫ x in ball (0 : Phys) ρz, ‖E.chartColumn c x‖ ^ 2) *
        Real.sqrt (volume.real (ball (0 : Phys) ρx) *
          ∫ x in ball (0 : Phys) ρx, ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2)) =
      Ch * Cφ * Z * (κ * T3) := by
    rw [hVz, hVx]
    have e1 : (∫ x in ball (0 : Phys) ρz, ‖E.chartColumn c x‖ ^ 2) =
        ∫ x in ball (0 : Phys) ρz, n x := rfl
    have e2 : (∫ x in ball (0 : Phys) ρx, ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2) =
        ∫ x in ball (0 : Phys) ρx, n x / ‖x‖ ^ 2 := rfl
    rw [e1, e2, hsκ _ hn0z ρz hρz.le, hsκ _ hn20x ρx hρx.le, hT3]
    linear_combination
      (Ch * Cφ * Z * (Real.sqrt (ρz ^ 3 * ∫ x in ball (0 : Phys) ρz, n x) *
        Real.sqrt (ρx ^ 3 * ∫ x in ball (0 : Phys) ρx, n x / ‖x‖ ^ 2))) * hκκ
  have hfin : ‖⟪∫ x, h x • E.chartColumn c x,
      ∫ x, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x)⟫_ℂ‖ ≤
      R + Ch * Cφ * ρx * ρz ^ 2 * s0 * Real.sqrt (Iz * Ix) := by linarith
  rw [hR] at hfin
  have hZT : 0 ≤ Z * T3 := mul_nonneg hZ0 hT30
  have hKT : 0 ≤ K * T2 := mul_nonneg hK0 hT20
  have hκT : 0 ≤ κ * T1 := mul_nonneg hκ0 hT10
  have hfin2 : R ≤ Ch * Cφ * (K * (κ * T2)) + Ch * Cφ * Z * (κ * T3) := by
    rw [hR]
    exact add_le_add hRc (le_of_eq hRp)
  have hgoal : (Real.sqrt (128 * slotMean_mass * κ) + κ) * Cφ * Ch *
      (T1 + K * T2 + Z * T3) ≥ R + Ch * Cφ * ρx * ρz ^ 2 * s0 * Real.sqrt (Iz * Ix) := by
    have e : Ch * Cφ * ρx * ρz ^ 2 * s0 * Real.sqrt (Iz * Ix) = Ch * Cφ * (s0 * T1) := by
      rw [hT1]; ring
    rw [e]
    have : (s0 + κ) * Cφ * Ch * (T1 + K * T2 + Z * T3) =
        Ch * Cφ * (s0 * T1) + Ch * Cφ * (K * (κ * T2)) + Ch * Cφ * Z * (κ * T3) +
          Ch * Cφ * (κ * T1 + s0 * (K * T2) + s0 * (Z * T3)) := by ring
    rw [hs0] at this
    rw [this]
    have h1 : 0 ≤ Ch * Cφ * (κ * T1 + s0 * (K * T2) + s0 * (Z * T3)) :=
      mul_nonneg hP (by positivity)
    linarith
  linarith

end ThermalCrystals.Ground
