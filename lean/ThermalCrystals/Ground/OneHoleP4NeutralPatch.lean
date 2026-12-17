import Mathlib.Analysis.Convex.Integral
import ThermalCrystals.Ground.OneHoleP4GaussPhysical
import ThermalCrystals.Ground.OneHoleGroundPatchMoment

/-! # Local neutral-field fourth moment from the normalized spatial moment -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground

open PhysicalBoundary Transport
open private descend_period from ThermalCrystals.Ground.GroundFieldBudget
open private continuous_electron_field from ThermalCrystals.GibbsFieldProfile

private theorem field_power_triangle (n : ℕ) (u v : Phys) :
    ‖u+v‖^n ≤ (2:ℝ)^(n-1) * (‖u‖^n + ‖v‖^n) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) n).trans
    (add_pow_le (norm_nonneg u) (norm_nonneg v) n)

/-- The primitive-periodic quartic expectation, folded with the physical
volume factor. A normalized supercell Haar average costs exactly one
primitive volume per covering cell, not the supercell volume. -/
private theorem p4_collar_of_primitive {Λ : Lattice} {O : Set Phys} (hO : IsCompact O) :
    ∃ K : ℕ, ∀ l (hl : 1 ≤ l) (f : Cell → ℝ), Continuous f → (∀ θ, 0 ≤ f θ) →
      (∀ t : Cell, l • t = 0 → ∀ θ, f (θ+t) = f θ) →
      ∀ p : Fin 3 → ℝ,
        (∫ v in O, f (toCell (p + toCoord (Λ.supercell l hl) v))) ≤
          (K : ℝ) * Λ.vol * ∫ θ, f θ ∂μcell := by
  obtain ⟨K, hK⟩ := primitive_field_collar Λ hO
  refine ⟨K, ?_⟩
  intro l hl f hcont hf hper p
  let S := Λ.supercell l hl
  obtain ⟨F, hF⟩ := descend_period l hl hcont hper
  have hpos (θ : Cell) : 0 ≤ F θ := by
    obtain ⟨r, hr⟩ := DivisibleBy.surjective_smul Cell ℤ (show (l : ℤ) ≠ 0 by omega) θ
    have hk : l • r = θ := by simpa only [natCast_zsmul] using hr
    rw [← hk, hF]
    exact hf r
  let b := l • toCell p
  have fold (v : Phys) : l • toCell (p + toCoord S v) = Λ.lift id v + b := by
    have eqn := congrFun (primitive_lift_fold Λ l hl (id : Cell → Cell)) v
    change l • toCell (toCoord S v) = Λ.lift id v at eqn
    change l • (toCell p + toCell (toCoord S v)) = _
    rw [nsmul_add, eqn, add_comm]
  have hIF := F.continuous.integrable_of_hasCompactSupport (μ := μcell) (.of_compactSpace _)
  have cover := hK l hl F F.continuous.measurable hIF hpos b
  rw [primitive_cover_integral Λ l hl hIF] at cover
  have mass : (∫ θ, F θ ∂μcell) = ∫ θ, f θ ∂μcell := by
    rw [← integral_fold l hl F.continuous]
    simp only [hF]
  have point (v : Phys) : f (toCell (p + toCoord S v)) = F (Λ.lift id v + b) := by
    rw [← fold, hF]
  change (∫ v in O, f (toCell (p + toCoord S v))) ≤ _
  simp_rw [point]
  rw [mass] at cover
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  convert cover using 1
  field_simp

private theorem field_power_expectation_primitive (n : ℕ) {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear)
    (t : Cell) (ht : l • t = 0) (θ : Cell) :
    let S := Λ.supercell l hl
    let Q := fun p X => ‖neutralField S E.cell.green η (chargeList M hl X) p‖^n
    (∫ X, Q (θ+t) X ∂E.configurationLaw) = ∫ X, Q θ X ∂E.configurationLaw := by
  intro S Q
  let μ := E.configurationLaw
  have hc (p : Cell) : Continuous (Q p) :=
    (((E.cell.continuous_configurationField η).comp (continuous_const.prodMk continuous_id)).norm.pow n)
  have hT := translateConfig_preserving (N := M.q * l ^ 3) S t
  calc
    _ = ∫ X, Q (θ+t) X ∂Measure.map (translateConfig t) μ := by rw [E.configurationLaw_primitive t ht]
    _ = ∫ X, Q (θ+t) (translateConfig t X) ∂μ :=
      integral_map hT.measurable.aemeasurable (hc _).aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ fun X => congrArg (fun h : Phys => ‖h‖^n)
      (E.cell.configurationField_translate η t ht X θ))

private theorem field_power_neutral_mean_of_electron (n : ℕ) {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (η : NeutralSmear) (C B : ℝ) :
    let S := Λ.supercell l hl
    let Q := fun p X => ‖neutralField S E.cell.green η (chargeList M hl X) p‖^n
    let g := fun p X => ‖neutralField S E.cell.green η (electronCharges X) p‖^n
    (∀ θ, ‖neutralField S E.cell.green η (clampedCharges M l hl) θ‖ ≤ B) →
    (∫ θ, ∫ X, g θ X ∂E.configurationLaw ∂μcell) ≤ C →
    (∫ θ, ∫ X, Q θ X ∂E.configurationLaw ∂μcell) ≤ (2:ℝ)^(n-1) * (C+B^n) := by
  intro S Q g hnuc hC
  let Ω := SectorConfig (M.q*l^3)
  let μ := E.configurationLaw
  have hQc : Continuous (Function.uncurry Q) := (E.cell.continuous_configurationField η).norm.pow n
  have hgc : Continuous (Function.uncurry g) := by
    have hc : Continuous (fun t : Cell × Ω =>
        neutralField S E.cell.green η (electronCharges t.2) t.1) := by
      simpa only [electronCharges, List.map_ofFn, Function.comp_def, id_eq] using
        continuous_electron_field S E.cell.green_eq η (List.ofFn (id : Fin (M.q*l^3) → _))
    exact hc.norm.pow n
  have hf : Continuous (fun θ => ∫ X, Q θ X ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hQc isCompact_univ
  have hg : Continuous (fun θ => ∫ X, g θ X ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hgc isCompact_univ
  have hcomparison (θ : Cell) (X : Ω) : Q θ X ≤ (2:ℝ)^(n-1) * (g θ X + B^n) := by
    change ‖neutralField S E.cell.green η (clampedCharges M l hl ++ electronCharges X) θ‖^n ≤ _
    rw [neutralField_superpose S E.cell.green_eq, Pi.add_apply]
    refine (field_power_triangle n _ _).trans ?_
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hnuc θ) n
    dsimp only [g]
    exact mul_le_mul_of_nonneg_left
      ((add_comm _ _).le.trans (add_le_add le_rfl hn)) (by positivity)
  have hpt (θ : Cell) : (∫ X, Q θ X ∂μ) ≤ (2:ℝ)^(n-1) * ((∫ X, g θ X ∂μ) + B^n) := by
    have hqi : Integrable (Q θ) μ :=
      (hQc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hgi : Integrable (g θ) μ :=
      (hgc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have he : (∫ X, (2:ℝ)^(n-1) * (g θ X + B^n) ∂μ) = (2:ℝ)^(n-1) * ((∫ X, g θ X ∂μ) + B^n) := by
      rw [integral_const_mul, integral_add hgi (integrable_const (B^n)), integral_const]
      simp [Measure.real]
    exact (integral_mono hqi ((hgi.add (integrable_const (B^n))).const_mul ((2:ℝ)^(n-1))) (hcomparison θ)).trans_eq he
  have hfi := hf.integrable_of_hasCompactSupport (μ := μcell) (.of_compactSpace _)
  have hgi := hg.integrable_of_hasCompactSupport (μ := μcell) (.of_compactSpace _)
  have hi := integral_mono hfi ((hgi.add (integrable_const (B^n))).const_mul ((2:ℝ)^(n-1))) hpt
  let rhs : Cell → ℝ := (fun θ => ∫ X, g θ X ∂μ) + fun _ => B^n
  change (∫ θ, ∫ X, Q θ X ∂μ ∂μcell) ≤ ∫ θ, (2:ℝ)^(n-1) * rhs θ ∂μcell at hi
  have hr : (∫ θ, rhs θ ∂μcell) = (∫ θ, ∫ X, g θ X ∂μ ∂μcell) + ∫ _ : Cell, B^n ∂μcell :=
    integral_add hgi (integrable_const (B^n))
  rw [integral_const_mul, hr, integral_const] at hi
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add hC le_rfl) (by positivity))

private theorem field_power_patch_of_local (pwr : ℕ) {N : ℕ}
    (μ : Measure (SectorConfig N)) [IsProbabilityMeasure μ]
    (b D : ℝ) (u : Phys → SectorConfig N → ℝ)
    (h₂ : Continuous (Function.uncurry u)) (h0 : ∀ v X, 0 ≤ u v X)
    (hcollar : (∫ v in closedBall (0:Phys) b, ∫ X, (u v X)^(pwr+2) ∂μ) ≤ D) :
    (∫⁻ X, ENNReal.ofReal ((1 + ∫ v in closedBall (0:Phys) b, u v X)^(pwr+2)) ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^(pwr+1) *
        (1 + ((volume : Measure Phys).real (closedBall 0 b))^(pwr+1) * D)) := by
  let V := (volume : Measure Phys).real (closedBall (0:Phys) b)
  let ν := (volume : Measure Phys).restrict (closedBall (0:Phys) b)
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using
    (measure_closedBall_lt_top (μ := (volume : Measure Phys)) (x := (0:Phys)) (r := b))⟩
  have hV : 0 ≤ V := measureReal_nonneg
  let w (X : SectorConfig N) := ∫ v, u v X ∂ν
  let q₄ (v : Phys) (X : SectorConfig N) := (u v X)^(pwr+2)
  have h₄ : Continuous (Function.uncurry q₄) := h₂.pow (pwr+2)
  have hs₄ : Integrable (Function.uncurry q₄) (ν.prod μ) := by
    rw [show ν = (volume : Measure Phys).restrict (closedBall (0:Phys) b) from rfl,
      Measure.restrict_prod_eq_prod_univ]
    exact h₄.continuousOn.integrableOn_compact ((isCompact_closedBall (0:Phys) b).prod isCompact_univ)
  have hJ (X : SectorConfig N) : w X ^ (pwr+2) ≤ V^(pwr+1) * ∫ v, q₄ v X ∂ν := by
    by_cases hz : ν = 0
    · simp [w, hz]
    haveI : NeZero ν := ⟨hz⟩
    have hc : Continuous (fun v => u v X) := h₂.comp (continuous_id.prodMk continuous_const)
    have hi : Integrable (fun v => u v X) ν :=
      hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Phys) b)
    have hp : Integrable (fun v => (u v X)^(pwr+2)) ν :=
      (hc.pow _).continuousOn.integrableOn_compact (isCompact_closedBall (0:Phys) b)
    have h := (convexOn_pow (𝕜 := ℝ) (pwr+2)).map_average_le
      ((continuous_id.pow _).continuousOn) isClosed_Ici
      (ae_of_all _ fun v => h0 v X) hi hp
    have hν : ν.real univ = V := by simp [ν, V, Measure.real]
    have hpV : 0 < V := hν ▸ measureReal_univ_pos (μ := ν)
    simp only [average_eq, hν, smul_eq_mul] at h
    change (V⁻¹ * w X)^(pwr+2) ≤ V⁻¹ * ∫ v, q₄ v X ∂ν at h
    have H := mul_le_mul_of_nonneg_left h (pow_nonneg hV (pwr+2))
    rw [← mul_pow, show V * (V⁻¹ * w X) = w X by field_simp,
      pow_succ V (pwr+1)] at H
    rw [mul_assoc (V^(pwr+1)) V, ← mul_assoc V V⁻¹, mul_inv_cancel₀ hpV.ne', one_mul] at H
    exact H
  have hswap : Continuous (Function.uncurry fun X v => u v X) := h₂.comp continuous_swap
  have hwcont : Continuous w :=
    continuous_parametric_integral_of_continuous (μ := volume) hswap (isCompact_closedBall (0:Phys) b)
  have hwi : Integrable (fun X => (1+w X)^(pwr+2)) μ :=
    ((continuous_const.add hwcont).pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw0 (X) : 0 ≤ w X := integral_nonneg fun v => h0 v X
  let A : ℝ := 2^(pwr+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hwupper (X) : (1+w X)^(pwr+2) ≤ A*(1 + V^(pwr+1)*(∫ v, q₄ v X ∂ν)) := by
    simpa only [A, show pwr+2-1 = pwr+1 by omega, one_pow] using
      (add_pow_le zero_le_one (hw0 X) (pwr+2)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hJ X)) (by positivity))
  have hi : Integrable (fun X => ∫ v, q₄ v X ∂ν) μ := hs₄.swap.integral_prod_left
  let rhs : SectorConfig N → ℝ := (fun _ => 1) + (fun X => V^(pwr+1)*(∫ v, q₄ v X ∂ν))
  have hri : Integrable rhs μ := (integrable_const 1).add (hi.const_mul _)
  have hh := integral_mono hwi (hri.const_mul A) hwupper
  rw [integral_const_mul, show (∫ X, rhs X ∂μ) =
      (∫ _ : SectorConfig N, (1:ℝ) ∂μ) + ∫ X, V^(pwr+1)*(∫ v, q₄ v X ∂ν) ∂μ from
    integral_add (integrable_const 1) (hi.const_mul _), integral_const, integral_const_mul,
    ← integral_integral_swap hs₄] at hh
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hh
  have hU := hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcollar (pow_nonneg hV _))) hA)
  rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ fun X =>
    pow_nonneg (add_nonneg zero_le_one (hw0 X)) _)]
  exact ENNReal.ofReal_le_ofReal hU

/-- Uniform fixed power of one plus the physical patch energy of the full
neutral field. The smear is fixed before the cell size, ensemble and
observation centre are chosen. -/
theorem oneHole_even_ground_neutral_patch (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ rη : ℝ} (hη : GreenSmear rη η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hrδ : 2*rη ≤ δ) (b : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (y : Phys),
        (∫⁻ X, ENNReal.ofReal ((1 + WardShell.fieldEnergy (closedBall 0 b)
          (fullSmearChart E.cell η X (toCoord (Λ.supercell l hl) y))) ^ (pwr+2))
          ∂E.configurationLaw) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, L, hCint⟩ := oneHole_even_electron_integrated pwr M η hη hδ hsep hrδ
  obtain ⟨B, hB, hNuc⟩ := ground_nuclear_field_bound M η
  obtain ⟨K, hK⟩ := p4_collar_of_primitive (Λ := Λ) (isCompact_closedBall (0:Phys) b)
  let V := (volume : Measure Phys).real (closedBall (0:Phys) b)
  let W : ℝ := (2:ℝ)^(2*pwr+4-1)
  let D := (K : ℝ) * Λ.vol * (W * (C + B^(2*pwr+4)))
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (vol_pos Λ).le) (by dsimp [W]; positivity)
  refine ⟨(2:ℝ)^(pwr+1)*(1+V^(pwr+1)*D),
    by have hV : 0 ≤ V := measureReal_nonneg; positivity, L, ?_⟩
  intro l hl hL E y
  let S := Λ.supercell l hl
  let Ω := SectorConfig (M.q*l^3)
  let μ := E.configurationLaw
  let Y (θ : Cell) (X : Ω) := neutralField S E.cell.green η (chargeList M hl X) θ
  let Q (θ : Cell) (X : Ω) := ‖Y θ X‖^(2*pwr+4)
  let f (θ : Cell) := ∫ X, Q θ X ∂μ
  have hQc : Continuous (Function.uncurry Q) := (E.cell.continuous_configurationField η).norm.pow (2*pwr+4)
  have hf : Continuous f := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hQc isCompact_univ
  have hf0 (θ) : 0 ≤ f θ := integral_nonneg fun _ => by dsimp [Q]; positivity
  have hper (t : Cell) (ht : l • t = 0) (θ : Cell) : f (θ+t) = f θ :=
    field_power_expectation_primitive (2*pwr+4) E η t ht θ
  have hmean : (∫ θ, f θ ∂μcell) ≤ W * (C+B^(2*pwr+4)) :=
    field_power_neutral_mean_of_electron (2*pwr+4) E η C B (hNuc l hl E.cell.green E.cell.green_eq) (hCint l hl hL E)
  let z (v : Phys) := toCell (toCoord S y + toCoord S v)
  have hz : Continuous z :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add (toCoordCLM S).continuous)
  let u (v : Phys) (X : Ω) := ‖Y (z v) X‖^2
  have h₂ : Continuous (Function.uncurry u) :=
    ((E.cell.continuous_configurationField η).comp ((hz.comp continuous_fst).prodMk continuous_snd)).norm.pow 2
  have h₄eq (v : Phys) (X : Ω) : u v X ^ (pwr+2) = Q (z v) X := by
    dsimp [u, Q]
    rw [← pow_mul, show 2*(pwr+2) = 2*pwr+4 by omega]
  have hcollar : (∫ v in closedBall (0:Phys) b, ∫ X, u v X ^ (pwr+2) ∂μ) ≤ D := by
    simp_rw [h₄eq]
    have hh := hK l hl f hf hf0 hper (toCoord S y)
    exact hh.trans (mul_le_mul_of_nonneg_left hmean (mul_nonneg (Nat.cast_nonneg K) (vol_pos Λ).le))
  have hw (X : Ω) : WardShell.fieldEnergy (closedBall 0 b)
      (fullSmearChart E.cell η X (toCoord S y)) = ∫ v in closedBall (0:Phys) b, u v X :=
    fullSmearChart_energy E.cell η X (toCoord S y) (closedBall 0 b)
  calc
    _ = ∫⁻ X, ENNReal.ofReal ((1 + ∫ v in closedBall (0:Phys) b, u v X)^(pwr+2)) ∂μ := by
      apply lintegral_congr
      intro X
      change ENNReal.ofReal ((1 + WardShell.fieldEnergy (closedBall 0 b)
        (fullSmearChart E.cell η X (toCoord S y))) ^ (pwr+2)) = _
      rw [hw]
    _ ≤ _ := field_power_patch_of_local pwr μ b D u h₂ (fun _ _ => sq_nonneg _) hcollar

end ThermalCrystals.Ground
