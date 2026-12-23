module

public import ThermalCrystals.Ground.CrowdingCutoff
public import ThermalCrystals.CountCoreGain
public import ThermalCrystals.CountCalibratedTrialEnergy
public import ThermalCrystals.L2Norm

/-!
# Spreading the electrons of a ground state

The state with spread electrons is constructed for the canonical mixture of the eigenfunctions of a
piece, and it can be read off for each eigenfunction. Here it is used with the cutoff that is chosen
for a ground state. If the cut off function `f ψ_n` is not zero, then the canonical expectation of
`f²` is positive, because all canonical weights are positive. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical
namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff Crowding SmoothMultiplier

namespace CrowdingCutoff
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable {z : Phys} {W A r K : ℝ}

variable (G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K (A*K)) (Γ : GroundCell M l hl)
  (hA : 0 < A) (hK : 4 ≤ K)

/-- The ball, the crowded number and the cutoff of the ground state, used for the canonical mixture.
-/
def countWindow : CountWindow M 1 W :=
  ⟨A, r, l, hl, Γ.cell, z, K, G.t, hA, G.hr, hK, G.ha, G.tI, G.ht, G.fit, G.f, G.hf⟩

/-- The cut off eigenfunction is `f ψ_n`. -/
theorem countWindow_level (n : ℕ) :
    (G.countWindow Γ hA hK).level n = mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) := by
  change Γ.cell.radialTruncatedEigenfunction G.f G.f.continuous.measurable G.hf n = _
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (mult_ae _ G.f _).symm

/-- If `f ψ_n` is not zero for one `n`, then the canonical expectation of `f²` is positive. -/
theorem spread_mass_ne_zero (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0) :
    (Γ.cell.truncatedLaw G.f) univ ≠ 0 := by
  let w := Γ.cell.ψ
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  have eq (k : ℕ) : (∫ x, ‖w k x‖^2 * (G.f x)^2 ∂μ) = ‖mult (Λ.supercell l hl) G.f (w k)‖^2 := by
    rw [← integral_norm_sq_Lp]
    apply integral_congr_ae
    filter_upwards [mult_ae (Λ.supercell l hl) G.f (w k)] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  obtain ⟨sm, hs⟩ := Γ.cell.weight_probability G.f G.f.continuous.measurable G.hf
  let term (k : ℕ) := canonicalGibbs Γ.cell.levels k * (∫ x, ‖w k x‖^2 * (G.f x)^2 ∂μ)
  have pos : 0 < term n := by
    dsimp only [term]
    rw [eq]
    exact mul_pos (canonicalGibbs_pos _ _) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have nonneg (k : ℕ) : 0 ≤ term k := by
    dsimp only [term]
    rw [eq]
    exact mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)
  have bound : term n ≤ ∑' k, term k := sm.le_tsum n (fun k _ => nonneg k)
  have mass : 0 < ((Γ.cell.truncatedLaw G.f) univ).toReal := (pos.trans_le bound).trans_eq hs
  intro h
  simp [h] at mass

/-- The data for spreading the electrons with this cutoff: the clouds and their orbitals, and the
repulsion that is saved in the ball of radius `2 r`. It is nonnegative, and it is at least
`K² / (256 r)` if this ball holds more than `K / 2` electrons. -/
structure Calibration (d : CalibratedData W) : Prop where
  banks : CountChartTrials Γ.cell G.L z G.t W r (G.countWindow Γ hA hK).ℓ d.C
  shape : ∀ y, ‖y-z‖ ≤ 2*r → ∀ q,
    (bumpRoot d.u (clippedRadius z G.t W r y) y q)^2 = (d.ζ r G.hr).profile (q-y)
  core_volume : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
    let U := torusBall (Λ.supercell l hl) z (2*r)
    let Δ := innerPairGain (Λ.supercell l hl) Γ.cell.green (d.ζ r G.hr) ((G.countWindow Γ hA hK).core x) x
    0 ≤ Δ ∧ (K/2 < electronCount U x → K^2/(256*r) ≤ Δ)

/-- The repulsion saved in the ball of radius `2 r` is at least `K² / (256 r)` times the mass of the
cutoff, up to the small mass where this ball holds few electrons. This holds for every law with a
density. -/
theorem Calibration.core_gain_of_ac {d : CalibratedData W} (cal : G.Calibration Γ hA hK d)
    (ν : Measure (SectorConfig (M.q*l^3))) [IsProbabilityMeasure ν]
    (hν : ν ≪ fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) :
    ENNReal.ofReal ((K^2/(256*r))*((∫ x, (G.f x)^2 ∂ν) - (G.countWindow Γ hA hK).lowInnerCountBound)) ≤
      ∫⁻ x, ENNReal.ofReal ((G.f x)^2 * innerPairGain (Λ.supercell l hl) Γ.cell.green
        (d.ζ r G.hr) ((G.countWindow Γ hA hK).core x) x) ∂ν := by
  have hr := G.hr
  refine ofReal_mul_mass_sub_le_lintegral
    (E := {x | electronCount (torusBall (Λ.supercell l hl) z (2*r)) x ≤ K/2})
    (measurableSet_le (measurable_electronCount (measurableSet_radialCoreBall _ z (2*r))) measurable_const)
    ((G.f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => sq_nonneg _) (by positivity) (G.low_count_mass ν hK) ?_
  filter_upwards [hν.ae_le cal.core_volume] with x hx
  exact ⟨hx.1, fun h => hx.2 (lt_of_not_ge h)⟩

/-- The state with spread electrons for the cutoff of the ground state. -/
def calibratedWindow (d : CalibratedData W) (cal : G.Calibration Γ hA hK d)
    (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0) : CalibratedWindow d M 1 := by
  have hp := G.spread_mass_ne_zero Γ n hn
  have cover (x : SectorConfig (M.q*l^3)) (hit : G.f x ≠ 0) : 2 ≤ electronCount (torusBall (Λ.supercell l hl) z G.t) x ∧
      ∀ {j : ℕ} (e : Fin j ↪ Fin (M.q*l^3)), (∀ i, (x (e i)).1 ∈ torusBall (Λ.supercell l hl) z G.t) →
        (fun i => x (e i)) ∈ directInsideLists (Λ.supercell l hl) G.L z G.t W r (G.countWindow Γ hA hK).ℓ j := by
    refine ⟨?_, fun e he => ((G.lists x hit e he).2.2)⟩
    by_contra h
    exact hit (by simp [G.val x, h])
  have trace := (CountChartTrials.assemble (B := Γ.cell) (L := G.L) (z := z) (t := G.t) (W := W) (r := r) (ℓ := (G.countWindow Γ hA hK).ℓ) (C := d.C) cal.banks G.mL d.hu d.ub G.f G.J G.hf G.symm hp cover).1
  exact
    { D := G.countWindow Γ hA hK
      L := G.L
      mL := G.mL
      left := G.left
      banks := cal.banks
      val := G.val
      J := G.J
      sym := G.symm
      lists := G.lists
      hp := hp
      trace := trace
      shape := cal.shape
      coreNonneg := by
        filter_upwards [Γ.cell.configurationLaw_ac.ae_le cal.core_volume] with x hx
        exact hx.1
      coreGain := cal.core_gain_of_ac G Γ hA hK Γ.cell.configurationLaw Γ.cell.configurationLaw_ac }

/-- If `f ψ_n = 0`, then every gain that is not positive is allowed. -/
theorem countGainInequality_of_zero (n : ℕ) (hz : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) = 0)
    {gain : ℝ} (hg : gain ≤ 0) : Γ.CountGainInequality G.f n gain := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  have domain := (G.truncatedEigenfunction_domain Γ n).memH1
  rw [hz] at domain
  have integrable_zero_ket : Integrable (fun x => |coulomb M l hl Γ.cell.green x| *
      ‖(0 : SpaceSpinL2 S N) x‖^2) (fermionConfigMeasure S N) := by
    apply (integrable_zero _ _ _).congr
    filter_upwards [Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with x hx
    change (0 : SpaceSpinL2 S N) x = (0 : ℂ) at hx
    change (0 : ℝ) = |coulomb M l hl Γ.cell.green x| * ‖(0 : SpaceSpinL2 S N) x‖^2
    rw [hx, norm_zero]
    ring
  refine ⟨Unit, inferInstance, Measure.dirac (), fun _ => (0 : SpaceSpinL2 S N), ?_, ?_, ?_, ?_, ?_⟩
  · exact ae_of_all _ fun _ => ⟨Submodule.zero_mem _, domain, integrable_zero_ket⟩
  · exact integrable_const _
  · exact integrable_const _
  · simp [hz]
  · simpa [hz] using add_le_add_left hg (Γ.countFormEnergy 0)

end CrowdingCutoff

/-- One shape of the clouds, one factor `W` and one constant serve for every radius `r`, every
center and every cutoff, in all supercells that are large depending on `r`. -/
theorem exists_groundCountCalibration (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W, ∀ r > (0:ℝ), ∀ᶠ l : ℕ in atTop,
      ∀ (hl : 1 ≤ l) (M : NeutralMotif Λ) (Γ : GroundCell M l hl) (z : Phys) (K A : ℝ)
        (hA : 0 < A) (hK : 4 ≤ K) (G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K (A*K)),
        G.Calibration Γ hA hK d := by
  obtain ⟨u, U, W, hu, ub, hsm, hW, calibrated⟩ := exists_calibrated_inner_ball_gain
  choose ζ hζ shape ev using calibrated
  obtain ⟨C, _, banks⟩ := crowdingCutoff_chartTrials Λ
  let d : CalibratedData W := ⟨u, U, C, ζ, hu, ub, hsm, hζ, hW⟩
  refine ⟨W, hW, d, ?_⟩
  intro r hr
  filter_upwards [ev r hr Λ] with l hcore
  intro hl M Γ z K A hA hK G
  exact ⟨banks Γ G, fun y hy => shape r hr z y G.t hy G.tI.1, hcore hl M 1 Γ.cell z K hK⟩

end ThermalCrystals.Ground
