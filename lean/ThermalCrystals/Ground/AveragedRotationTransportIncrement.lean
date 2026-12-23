module

public import ThermalCrystals.Ground.ColumnTransportEnergy

/-! # Kinetic and pair increments of a local rotation -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Spectator SmoothMultiplier Transport


set_option maxHeartbeats 900000 in
/-- The column transported by the inverse flow stays in the form domain, and its kinetic plus pair
energy increases by at most the distortion of the flow times the local kinetic energy and the local
pair energy. -/
theorem compact_twist_kinetic_pair_increment {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) (a : ℝ) (hη : GreenSmear a η.profile) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) {R K K₂ : ℝ}
        {fv : Phys → Phys} {φ : ℝ → Phys → Phys}, LocalFlow c R K K₂ fv φ →
        0 ≤ R → ChartFits (Λ.supercell l hl) (R + 5 * a) →
        ∀ (t : ℝ), 0 ≤ distortion K t → distortion K t ≤ 1 →
        ∀ (h : MeasurePreserving (columnPush (Λ.supercell l hl) c (φ (-t)) (n := spectators M l))
          (columnMeasure (Λ.supercell l hl) (spectators M l))
          (columnMeasure (Λ.supercell l hl) (spectators M l)))
          (v : ColumnSpace (Λ.supercell l hl) (spectators M l)),
          SpectatorFormDomain E (reducePosition (Λ.supercell l hl) c) v →
          ∀ {TB LB : ℝ}, 0 ≤ TB → 0 ≤ LB →
          columnKinetic (Λ.supercell l hl) (torusBall (Λ.supercell l hl) c R) v ≤
            ENNReal.ofReal TB →
          (∫⁻ q, ENNReal.ofReal (localEnergy (Λ.supercell l hl) E.cell.green η c R a q)
            ∂columnLaw (Λ.supercell l hl) v) ≤ ENNReal.ofReal LB →
          let S := Λ.supercell l hl
          let w := columnPull S c (φ (-t)) h v
          SpectatorFormDomain E (reducePosition S c) w ∧
          Integrable (fun p => pairEnergy E.cell.green p.2.2 * ‖w p‖ ^ 2)
            (columnMeasure S (spectators M l)) ∧
          (columnKinForm w +
            ∫ p, pairEnergy E.cell.green p.2.2 * ‖w p‖ ^ 2 ∂columnMeasure S (spectators M l)) -
            (columnKinForm v +
            ∫ p, pairEnergy E.cell.green p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S (spectators M l)) ≤
              (distortion K t + distortion K t ^ 2 / 2) * TB + Cp * distortion K t * LB := by
  obtain ⟨Cp, hCp, hpair⟩ := pairEnergy_transport_of_greenSmear a η hη
  refine ⟨Cp, hCp, ?_⟩
  intro l hl E c R K K₂ fv φ hFlow hR hfit t hDist₀ hDist₁ h v hv TB LB hTB hLB hTBv hLBv S w
  have hRfit : R < R + 5 * a := by linarith [hη.radius_pos]
  have hpt := hpair S E.cell.green E.cell.green_eq c R K K₂ fv φ hFlow
    hR hfit t hDist₁ (spectators M l)
  obtain ⟨hw1, hwK, hwPair, hBound⟩ :=
    column_transport_localFlow E.cell.green_eq hη hFlow hRfit hfit
      t h v hv.memH1 hv.kin_summable hTB hLB (mul_nonneg hCp hDist₀) hTBv hLBv hpt w rfl
  have hmt := configPush_flow_measurePreserving S c R K K₂ fv φ hFlow
    (chartFits_mono hfit hRfit.le) (-t) (n := spectators M l)
  have hwF (k : ℕ) (σ : Fin 2) : columnSlice w k σ ∈ FermionSpace S (spectators M l) := by
    change columnSlice (columnPull S c (φ (-t)) h v) k σ ∈ _
    rw [columnSlice_columnPull hmt h v k σ]
    exact configPull_mem_fermionSpace hmt (hv.fermion k σ)
  obtain ⟨ac, bc, -, -, hab⟩ := E.taggedCoulomb_form_bound (reducePosition S c)
  have habs := (column_absWeight_form_bound
    (E.taggedCoulomb_aestronglyMeasurable (reducePosition S c)) hab hw1 hwK).1
  have hwC : Integrable (fun p : ColumnIndex (spectators M l) =>
      coulomb M l hl E.cell.green (tagJoin (particles_succ M hl)
        ((reducePosition S c, p.2.1), p.2.2)) * ‖w p‖ ^ 2)
      (columnMeasure S (spectators M l)) :=
    habs.mono' ((E.columnCoulomb_aestronglyMeasurable (reducePosition S c)).mul
        ((Lp.aestronglyMeasurable w).norm.pow 2))
      (ae_of_all _ fun p => le_of_eq (by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w p‖),
          coulomb_tagJoin_spin]))
  exact ⟨⟨hwF, hw1, hwK, hwC⟩, hwPair, hBound⟩

end ThermalCrystals.Ground.AveragedRotation
