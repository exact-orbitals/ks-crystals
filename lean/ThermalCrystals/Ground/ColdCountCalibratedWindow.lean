import ThermalCrystals.Ground.ColdCountGate
import ThermalCrystals.Ground.ColdCountCoreShape
import ThermalCrystals.SharedCountCalibratedReadout

/-!
# Physical calibrated windows at a ground-selected collar

Construct the calibrated window at the prescribed radius and gate of a ground
configuration law. The auxiliary canonical trace is positive whenever one
gated level is nonzero, since every canonical spectral weight is positive.
The ground and canonical ensembles use the same gated level vectors.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate BlobBudget GateKinetic

namespace GroundCountGate
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable {z : Phys} {W A r K : ℝ}

variable (G : GroundCountGate (Λ.supercell l hl) (M.q*l^3) z W r K (A*K)) (Γ : GroundCell M l hl)
  (hA : 0 < A) (hK : 4 ≤ K)

/-- The underlying cell's window, with the ground-selected physical data. -/
def countWindow : CountWindow M 1 W :=
  ⟨A, r, l, hl, Γ.cell, z, K, G.t, hA, G.hr, hK, G.ha, G.tI, G.ht, G.fit, G.f, G.hf⟩

/-- The gated canonical level is the physical multiplier applied to the same eigenket. -/
theorem countWindow_level (n : ℕ) :
    (G.countWindow Γ hA hK).level n = mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) := by
  change Γ.cell.radialGatedKet G.f G.f.continuous.measurable G.hf n = _
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (mult_ae _ G.f _).symm

/-- The positive canonical weight of a single nonzero gated ket gives
positive canonical gate probability. -/
theorem canonical_mass_ne_zero (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0) :
    (Γ.cell.radialGateLaw G.f) univ ≠ 0 := by
  let w := Γ.cell.ψ
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  have eq (k : ℕ) : (∫ x, ‖w k x‖^2 * (G.f x)^2 ∂μ) = ‖mult (Λ.supercell l hl) G.f (w k)‖^2 := by
    rw [← L2_integral_norm_sq]
    apply integral_congr_ae
    filter_upwards [mult_ae (Λ.supercell l hl) G.f (w k)] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  obtain ⟨sm, hs⟩ := Γ.cell.radialGateSuccess G.f G.f.continuous.measurable G.hf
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
  have mass : 0 < ((Γ.cell.radialGateLaw G.f) univ).toReal := (pos.trans_le bound).trans_eq hs
  intro h
  simp [h] at mass

/-- The physical chart and Green estimates for this choice of blob and gate. -/
structure Calibration (d : CalibratedData W) : Prop where
  banks : PhysicalCountChartTrials Γ.cell G.L z G.t W r (G.countWindow Γ hA hK).ℓ d.C
  shape : ∀ y, ‖y-z‖ ≤ 2*r → ∀ q,
    (blobRoot d.u (clippedRadius z G.t W r y) y q)^2 = (d.ζ r G.hr).profile (q-y)
  core_volume : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
    let U := radialCoreBall (Λ.supercell l hl) z (2*r)
    let Δ := corePairReadout (Λ.supercell l hl) Γ.cell.green (d.ζ r G.hr) ((G.countWindow Γ hA hK).core x) x
    0 ≤ Δ ∧ (K/2 < taggedCount U x → K^2/(256*r) ≤ Δ)

/-- Restrict the volume-a.e. core bound to the canonical law when certifying the calibrated window. -/
theorem Calibration.core_gain {d : CalibratedData W} (cal : G.Calibration Γ hA hK d) :
    ENNReal.ofReal ((K^2/(256*r))*((G.countWindow Γ hA hK).p - (G.countWindow Γ hA hK).leak)) ≤
      ∫⁻ x, ENNReal.ofReal ((G.f x)^2 * corePairReadout (Λ.supercell l hl) Γ.cell.green
        (d.ζ r G.hr) ((G.countWindow Γ hA hK).core x) x) ∂Γ.cell.configurationLaw := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let ν := Γ.cell.configurationLaw
  let a := K^2/(256*r)
  let E := {x : SectorConfig N | taggedCount (radialCoreBall S z (2*r)) x ≤ K/2}
  let w := fun x => (G.f x)^2
  have hr := G.hr
  have apos : 0 ≤ a := by dsimp only [a]; positivity
  have mE : MeasurableSet E := measurableSet_le
    (measurable_taggedCount (measurableSet_radialCoreBall S z (2*r))) measurable_const
  have iw : Integrable w ν := (G.f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have low : (∫ x in E, w x ∂ν) ≤ Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ)) :=
    G.low_count_mass ν hK
  have split := integral_add_compl mE iw
  let h := Eᶜ.indicator (fun x => a*w x)
  have ih : Integrable h ν := (iw.const_mul a).indicator mE.compl
  have hm : a*((∫ x,w x ∂ν)-Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))) ≤ ∫ x,h x ∂ν := by
    rw [show (∫ x,h x ∂ν)=a*∫ x in Eᶜ,w x ∂ν by
      dsimp only [h]; rw [integral_indicator mE.compl,integral_const_mul]]
    apply mul_le_mul_of_nonneg_left _ apos
    linarith
  calc
    _ ≤ ENNReal.ofReal (∫ x,h x ∂ν) := ENNReal.ofReal_le_ofReal hm
    _ = ∫⁻ x, ENNReal.ofReal (h x) ∂ν := ofReal_integral_eq_lintegral_ofReal ih (ae_of_all _ fun x =>
      indicator_nonneg (fun y _ => mul_nonneg apos (sq_nonneg _)) x)
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [Γ.cell.configurationLaw_ac.ae_le cal.core_volume] with x hx
      apply ENNReal.ofReal_le_ofReal
      by_cases low : x ∈ E
      · rw [show h x=0 from indicator_of_notMem (by simpa using low) _]
        exact mul_nonneg (sq_nonneg _) hx.1
      · rw [show h x=a*w x from indicator_of_mem low _]
        exact (mul_le_mul_of_nonneg_right (hx.2 (lt_of_not_ge low)) (sq_nonneg (G.f x))).trans_eq (mul_comm _ _)

/-- Assemble the canonical comparison window at the very same ground-selected gate. -/
def calibratedWindow (d : CalibratedData W) (cal : G.Calibration Γ hA hK d)
    (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0) : CalibratedWindow d M 1 := by
  have hp := G.canonical_mass_ne_zero Γ n hn
  have cover (x : SectorConfig (M.q*l^3)) (hit : G.f x ≠ 0) : 2 ≤ taggedCount (radialCoreBall (Λ.supercell l hl) z G.t) x ∧
      ∀ {j : ℕ} (e : Fin j ↪ Fin (M.q*l^3)), (∀ i, (x (e i)).1 ∈ radialCoreBall (Λ.supercell l hl) z G.t) →
        (fun i => x (e i)) ∈ directInsideLists (Λ.supercell l hl) G.L z G.t W r (G.countWindow Γ hA hK).ℓ j := by
    refine ⟨?_, fun e he => ((G.lists x hit e he).2.2)⟩
    by_contra h
    exact hit (by simp [G.val x, h])
  have trace := (PhysicalCountChartTrials.assemble (B := Γ.cell) (L := G.L) (z := z) (t := G.t) (W := W) (r := r) (ℓ := (G.countWindow Γ hA hK).ℓ) (C := d.C) cal.banks G.mL d.hu d.ub G.f G.J G.hf G.symm hp cover).1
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
      coreGain := cal.core_gain G Γ hA hK }

/-- A zero gated level has a zero replacement for every nonpositive requested gain. -/
theorem levelCountReplacement_of_zero (n : ℕ) (hz : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) = 0)
    {gain : ℝ} (hg : gain ≤ 0) : Γ.LevelCountReplacement G.f n gain := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  have domain := (G.gatedKet_domain Γ n).2.memH1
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

end GroundCountGate

/-- One fixed blob, width factor, and chart constant work at every positive
radius. Past a radius-dependent cell size the calibrated data apply to every
ground-selected gate and centre in that cell. -/
theorem exists_groundCountCalibration (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W, ∀ r > (0:ℝ), ∀ᶠ l : ℕ in atTop,
      ∀ (hl : 1 ≤ l) (M : NeutralMotif Λ) (Γ : GroundCell M l hl) (z : Phys) (K A : ℝ)
        (hA : 0 < A) (hK : 4 ≤ K) (G : GroundCountGate (Λ.supercell l hl) (M.q*l^3) z W r K (A*K)),
        G.Calibration Γ hA hK d := by
  obtain ⟨u, U, W, hu, ub, hsm, hW, calibrated⟩ := ground_calibrated_core_shapes
  choose ζ hζ shape ev using calibrated
  obtain ⟨C, _, banks⟩ := groundCountGate_chartTrials Λ
  let d : CalibratedData W := ⟨u, U, C, ζ, hu, ub, hsm, hζ, hW⟩
  refine ⟨W, hW, d, ?_⟩
  intro r hr
  filter_upwards [ev r hr Λ] with l hcore
  intro hl M Γ z K A hA hK G
  exact ⟨banks Γ G, fun y hy => shape r hr z y G.t hy G.tI.1, hcore hl M 1 Γ.cell z K hK⟩

end ThermalCrystals.Ground
