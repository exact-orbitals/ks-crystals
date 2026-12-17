import ThermalCrystals.SharedCountCalibratedKets
import ThermalCrystals.PhysicalSpectatorCoulombAssembly

/-!
# The placement identity for a general weight

For every measurable weight `F` on configurations, the exterior columns of a
gated Gibbs level, weighted by `F` at the joined configuration and summed over
the crowded placements and their accepted old inside lists, give back the
`F`-weighted mass of the gated level:

`Σ_I ∫_{z ∈ E_I} ∫ F(join_I(z, b)) |col_I(z, b)|² = ∫ F |g ψ_k|²`

(`CalibratedWindow.placement_lintegral`, in `[0, ∞]`). The trace version
(`F = 1`) is `GibbsCell.window_chamber_trace_mass` with
`window_placement_mass_two`. This is the identity that compares the
placement-summed ket readouts with the old gated Coulomb and kinetic energies.

`CalibratedWindow.ketTrace_coulomb_parts` gives the multiplication readout of
the positive and negative parts of the Coulomb energy. `ketTrace_mult` needs a
weight that is symmetric under relabelling at every configuration; the
physical Green function is even only almost everywhere, so the readout uses
the exactly even representative `evenGreen`, which gives the same ket traces.
-/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

/-- **Weighted accepted column mass, in `[0, ∞]`.** -/
theorem acceptedColumn_lintegral {N n m : ℕ} (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    {U : Set Cell} (hU : MeasurableSet U) {E : Set (SectorConfig n)} (hE : MeasurableSet E)
    (v : SpaceSpinL2 S N) (F : SectorConfig N → ℝ) (hF : Measurable F) :
    (∫⁻ y in E, ∫⁻ b, ENNReal.ofReal (F (chamberJoin e (y, b)) * ‖chamberColumn S e U v y b‖^2)
      ∂fermionConfigMeasure S m ∂fermionConfigMeasure S n) =
      ∫⁻ x in acceptedChamber e U E, ENNReal.ofReal (F x * ‖v x‖^2) ∂fermionConfigMeasure S N := by
  classical
  let J := chamberJoin e
  let A := acceptedChamber e U E
  let f := fun x => ENNReal.ofReal (F x * ‖v x‖^2)
  have mA := measurableSet_acceptedChamber e hU hE
  have mf : AEMeasurable f (fermionConfigMeasure S N) :=
    (hF.aemeasurable.mul ((Lp.aestronglyMeasurable v).aemeasurable.norm.pow_const 2)).ennreal_ofReal
  have hJ := chamberJoin_preserving S e
  have h1 : (∫⁻ x, A.indicator f x ∂fermionConfigMeasure S N) =
      ∫⁻ q, A.indicator f (J q) ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m) :=
    (hJ.lintegral_comp_emb J.measurableEmbedding _).symm
  have h2 : (∫⁻ q, A.indicator f (J q) ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m)) =
      ∫⁻ y, ∫⁻ b, A.indicator f (J (y, b)) ∂fermionConfigMeasure S m ∂fermionConfigMeasure S n :=
    lintegral_prod _ ((mf.indicator mA).comp_quasiMeasurePreserving hJ.quasiMeasurePreserving)
  rw [← lintegral_indicator hE, ← lintegral_indicator mA, h1, h2]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    refine lintegral_congr fun b => ?_
    by_cases hi : y ∈ chamberPositions U <;> by_cases ho : b ∈ chamberPositions Uᶜ <;>
      simp [f, A, J, acceptedChamber, chamberColumn, hy, hi, ho]
  · rw [indicator_of_notMem hy]
    symm
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    · exact ae_of_all _ fun b => by simp [f, A, J, acceptedChamber, hy]

end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.BlobBudget
open PhysicalBoundary

/-- **Placement sum of a weighted mass.** If the weight `f` vanishes off the
cover `H`, its integral is the sum over the crowded placements of its
integrals on the placement events. -/
theorem placement_lintegral_sum {N : ℕ} (gate : Set Cell) (mg : MeasurableSet gate)
    (E : ∀ n, Set (SectorConfig n)) (mE : ∀ n, MeasurableSet (E n)) (μ : Measure (SectorConfig N))
    {H : Set (SectorConfig N)}
    (cover : ∀ x ∈ H, (2:ℝ) ≤ taggedCount gate x ∧ ∀ {n : ℕ} (e : Fin n ↪ Fin N),
      (∀ i, (x (e i)).1 ∈ gate) → (fun i => x (e i)) ∈ E n)
    (f : SectorConfig N → ℝ≥0∞) (hf : ∀ x, x ∉ H → f x = 0) :
    (∑' I : CrowdedPlacement N 2, ∫⁻ x in placementEvent gate E I, f x ∂μ) = ∫⁻ x, f x ∂μ := by
  obtain ⟨mΩ, sub, eq⟩ := window_placement_mass_two (le_refl (2:ℝ)) gate mg E mE (μ.withDensity f) cover
  have mI (I : CrowdedPlacement N 2) : MeasurableSet (placementEvent gate E I) :=
    measurableSet_acceptedChamber _ mg (mE _)
  simp only [withDensity_apply _ mΩ, withDensity_apply _ (mI _)] at eq
  rw [← eq]
  refine setLIntegral_eq_of_support_subset fun x hx => sub ?_
  by_contra hH
  exact hx (hf x hH)

/-- **The placement identity for a general weight.** For every measurable
weight `F` and every Gibbs level `k`, the `F`-weighted exterior columns of the
gated level, summed over the crowded placements and integrated over their
accepted old inside lists, give the `F`-weighted mass of the gated level. -/
theorem CalibratedWindow.placement_lintegral {Λ : Lattice} {W : ℝ} {d : CalibratedData W}
    {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)
    (F : SectorConfig w.D.N → ℝ) (hF : Measurable F) (k : ℕ) :
    (∑' I : CrowdedPlacement (M.q*w.D.l^3) 2,
      ∫⁻ z in directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2),
        ∫⁻ b, ENNReal.ofReal (F (chamberJoin (placementChart I) (z, b)) *
          ‖chamberColumn w.D.S (placementChart I) (radialCoreBall w.D.S w.D.z w.D.t) (w.D.level k) z b‖^2)
          ∂fermionConfigMeasure w.D.S _ ∂fermionConfigMeasure w.D.S _) =
      ∫⁻ x, ENNReal.ofReal (F x * ‖w.D.level k x‖^2) ∂fermionConfigMeasure w.D.S w.D.N := by
  classical
  let S := w.D.S
  let O := radialCoreBall S w.D.z w.D.t
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ
  have mO : MeasurableSet O := measurableSet_radialCoreBall S w.D.z w.D.t
  have mE : ∀ n, MeasurableSet (E n) := measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ
  let H := {x : SectorConfig w.D.N | w.D.gate x ≠ 0}
  have cover : ∀ x ∈ H, (2:ℝ) ≤ taggedCount O x ∧ ∀ {n : ℕ} (e : Fin n ↪ Fin w.D.N),
      (∀ i, (x (e i)).1 ∈ O) → (fun i => x (e i)) ∈ E n := by
    intro x hx
    refine ⟨?_, fun e he => (w.lists x hx e he).2.2⟩
    by_contra h
    apply hx
    rw [w.val x, if_neg]
    exact_mod_cast h
  have rep : ⇑(w.D.level k) =ᵐ[fermionConfigMeasure S w.D.N] fun x => (w.D.gate x : ℂ) * w.D.B.ψ k x := by
    unfold CountWindow.level GibbsCell.radialGatedKet
    exact MemLp.coeFn_toLp _
  -- replace the level by a representative vanishing off the gate support
  let f := fun x => ENNReal.ofReal (F x * ‖(w.D.gate x : ℂ) * w.D.B.ψ k x‖^2)
  have hf : ∀ x, x ∉ H → f x = 0 := by
    intro x hx
    simp only [H, mem_setOf_eq, not_not] at hx
    simp [f, hx]
  have total := placement_lintegral_sum O mO E mE (fermionConfigMeasure S w.D.N) cover f hf
  have same : (∫⁻ x, ENNReal.ofReal (F x * ‖w.D.level k x‖^2) ∂fermionConfigMeasure S w.D.N) =
      ∫⁻ x, f x ∂fermionConfigMeasure S w.D.N :=
    lintegral_congr_ae (rep.mono fun x hx => by simp only [f, hx])
  have sameI (I : CrowdedPlacement (M.q*w.D.l^3) 2) :
      (∫⁻ x in placementEvent O E I, ENNReal.ofReal (F x * ‖w.D.level k x‖^2) ∂fermionConfigMeasure S w.D.N) =
      ∫⁻ x in placementEvent O E I, f x ∂fermionConfigMeasure S w.D.N :=
    setLIntegral_congr_fun_ae (measurableSet_acceptedChamber _ mO (mE _))
      (rep.mono fun x hx _ => by simp only [f, hx])
  rw [same, ← total]
  refine tsum_congr fun I => ?_
  rw [← sameI I]
  exact acceptedColumn_lintegral S (placementChart I) mO (mE _) (w.D.level k) F hF

end ThermalCrystals.BlobBudget

namespace ThermalCrystals.PhysicalBoundary
open BlobBudget

/-- **Multiplication readout of the two parts of the Coulomb energy.** The
ket traces of `∫ max(±V, 0) |·|²` for the Ewald energy `V` of the window are
the chart readouts of `max(±Ve, 0)`, with `Ve` the Ewald energy of the exactly
even representative of the Green function. -/
theorem CalibratedWindow.ketTrace_coulomb_parts {Λ : Lattice} {W : ℝ} {d : CalibratedData W}
    {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β) (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1) :
    let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
    w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (max (sgn * coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
        ∂fermionConfigMeasure w.D.S w.D.N) =
      ∑' I : CrowdedPlacement (M.q*w.D.l^3) 2, ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        ∑' level, ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
          ∑' j, ∫⁻ z, ENNReal.ofReal (Classical.choose (w.banks (placementChart I) d.hu d.ub) j z) *
            (w.banks (placementChart I) d.hu d.ub).multDensity w.D.gate w.D.gate_le
              (fun x => max (sgn * Ve x) 0) level j z
            ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  intro Ve
  have ae : coulomb M w.D.l w.D.hl w.D.B.green =ᵐ[fermionConfigMeasure w.D.S w.D.N] Ve :=
    coulomb_congr_ae M w.D.l w.D.hl (evenGreen_ae w.D.B.green_eq).symm
  have same : (fun f : SpaceSpinL2 w.D.S w.D.N => ∫⁻ x, ENNReal.ofReal
      (max (sgn * coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) =
      fun f => ∫⁻ x, ENNReal.ofReal (max (sgn * Ve x) 0 * ‖f x‖^2) ∂fermionConfigMeasure w.D.S w.D.N := by
    funext f
    exact lintegral_congr_ae (ae.mono fun x hx => by simp only [hx])
  rw [same]
  have mVe : Measurable Ve := coulomb_measurable_of M w.D.l w.D.hl (evenGreen_measurable w.D.B.green_eq)
  exact w.ketTrace_mult (fun x => max (sgn * Ve x) 0) ((mVe.const_mul sgn).max measurable_const)
    (fun x => le_max_right _ _) (fun x σ => by
      simp only [Ve, coulomb_perm_of_even M w.D.l w.D.hl (evenGreen_neg w.D.B.green_eq) σ x])

end ThermalCrystals.PhysicalBoundary
