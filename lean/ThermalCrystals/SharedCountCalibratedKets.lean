import ThermalCrystals.SharedCountCalibratedTrace
import ThermalCrystals.SharedWedgeWeighted

/-!
# Multiplication readout of the prepared kets

For a measurable nonnegative weight `V` that is symmetric under relabelling
the electrons (the positive and negative parts of the Ewald energy, `V²`, …),
the ket-weighted multiplication form of a chart trial is an explicit
integral over the old interior list `z`, the new interior positions `y` and the
exterior `b`:

`Σ_n c_n Σ_j ∫ dz p_j(z) (N!/|H|) ∫∫ V(join(y,b)) |φ_{j,z}(y)|² |col_{n,z}(b)|²`

(`GibbsIntegratedWindowTrial.ketTrace_mult`), with `φ_{j,z}` the fixed-spin
Slater determinant of the rows of outcome `j` and `col_{n,z}` the exterior
column of the gated level `n` (`chamberColumn`). Summed over the crowded
placements this is the multiplication readout of the calibrated trial
(`CalibratedWindow.ketTrace_mult`).
-/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.BlobBudget
open PhysicalBoundary PhysicalBoundary.TraceForm

section Chart
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
  {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
  {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
  {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}

/-- The integrand of the multiplication readout of a chart trial at a Gibbs
level `level`, an outcome `j` and an old interior list `z`:
`(N!/|H|) ∫∫ V(join(y,b)) |φ_{j,z}(y)|² |col_{level,z}(b)|²`. -/
def GibbsIntegratedWindowTrial.multDensity (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (g : GateKinetic.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1) (V : SectorConfig (M.q*l^3) → ℝ)
    (level : ℕ) (j : WindowOutcome (n+2)) (z : SectorConfig (n+2)) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let F := Classical.choose (Classical.choose_spec h)
  ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin (M.q*l^3))):ℝ) / (chamberStabilizer (insideLabels e)).card) *
    ∫⁻ y', ∫⁻ b, ENNReal.ofReal (V (chamberJoin e (y',b)) *
      (‖(fixedSpinTrial (fun i => (z i).2) (boxSlater (fun i => maskRows j.2 (fun i => F j.1 i z) i)) y' : ℂ)‖^2 *
        ‖chamberColumn S e (greenProjection S '' O) (B.radialGatedKet g g.continuous.measurable hg level) z b‖^2))
      ∂fermionConfigMeasure S m ∂fermionConfigMeasure S (n+2)

/-- **Multiplication readout of a chart trial.** -/
theorem GibbsIntegratedWindowTrial.ketTrace_mult (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBlob u) (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (blobRoot u (a z i) (y z i)) ⊆ O)
    (hO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O))
    (g : GateKinetic.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x)
    (V : SectorConfig (M.q*l^3) → ℝ) (mV : Measurable V) (V0 : ∀ x, 0 ≤ V x)
    (Vsym : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), V (x ∘ σ) = V x) :
    h.ketTrace g hg (fun f => ∫⁻ x, ENNReal.ofReal (V x * ‖f x‖^2) ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) =
      ∑' level, ENNReal.ofReal (canonicalGibbs B.levels level) *
        ∑' j, ∫⁻ z, ENNReal.ofReal (Classical.choose h j z) * h.multDensity g hg V level j z
          ∂fermionConfigMeasure (Λ.supercell l hl) (n+2) := by
  classical
  let S := Λ.supercell l hl
  obtain ⟨mp,mF,range,prob,_,_⟩ := Classical.choose_spec (Classical.choose_spec h)
  have ctl := h.row_controls hu apos fit support
  let F := Classical.choose (Classical.choose_spec h)
  let f := fun (j : WindowOutcome (n+2)) z => maskRows j.2 (fun i => F j.1 i z)
  have mf (j : WindowOutcome (n+2)) (i : Fin (n+2)) :
      Measurable (fun z : SectorConfig (n+2) × Cell => f j z.1 i z.2) := by
    by_cases card : j.2.card=n+2
    · let enum := (Fintype.equivFinOfCardEq (show Fintype.card (↥j.2)=n+2 from (Fintype.card_coe _).trans card)).symm
      have eqn (z) : f j z i=F j.1 (enum i).val z := by simp only [f,maskRows,dif_pos card]; rfl
      simp_rw [eqn]
      exact mF j.1 (enum i).val
    · simpa only [f,maskRows,dif_neg card,ContinuousMap.zero_apply] using (measurable_const (a:=(0:ℝ)))
  unfold GibbsIntegratedWindowTrial.ketTrace
  refine tsum_congr fun level => ?_
  congr 1
  refine tsum_congr fun j => ?_
  have hV := B.trace.isPreparationSector S
  have hv := B.radialGatedKet_member g g.continuous.measurable hg symm level
  have fermion : B.radialGatedKet g g.continuous.measurable hg level ∈ FermionSpace S (M.q*l^3) := by
    cases ht : B.trace with
    | full => rw [ht] at hv; exact hv
    | fixed k => rw [ht] at hv; exact ((mem_spinSector _ _).mp hv).1
  obtain ⟨_, _, rep⟩ := weightedWindowKet_data_in S e _ hO hV _ hv _ (mp j) (range j) (f j) (mf j)
    (fun b hb => (ctl j b hb).1) (fun b hb => (ctl j b hb).2)
  have wt := weightedWindow_weighted S e _ hO _ fermion _ (fun z => (range j z).1) (f j)
    (fun b hb => (ctl j b hb).2)
  refine lintegral_congr_ae ?_
  filter_upwards [rep, wt] with z hz hw
  refine Eq.trans ?_ ((hw V mV V0 Vsym).trans rfl)
  refine lintegral_congr_ae ?_
  filter_upwards [hz.2.1] with x hx
  unfold GibbsIntegratedWindowTrial.ket
  rw [hx]

end Chart
end ThermalCrystals.BlobBudget

namespace ThermalCrystals.PhysicalBoundary
open BlobBudget RadialCountGate TraceForm

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

/-- **Multiplication readout of the calibrated trial.** For every measurable
nonnegative weight `V` symmetric under relabelling, the ket-weighted form
`∫ V |w|²` of the calibrated trial is the placement sum of the chart readouts
`Σ_n c_n Σ_j ∫ dz p_j(z) (N!/|H|) ∫∫ V(join(y,b)) |φ_{j,z}(y)|² |col_{n,z}(b)|²`. -/
theorem ketTrace_mult (V : SectorConfig w.D.N → ℝ) (mV : Measurable V) (V0 : ∀ x, 0 ≤ V x)
    (Vsym : ∀ x (σ : Equiv.Perm (Fin w.D.N)), V (x ∘ σ) = V x) :
    w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (V x * ‖f x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) =
      ∑' I : CrowdedPlacement (M.q*w.D.l^3) 2, ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        ∑' level, ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
          ∑' j, ∫⁻ z, ENNReal.ofReal (Classical.choose (w.banks (placementChart I) d.hu d.ub) j z) *
            (w.banks (placementChart I) d.hu d.ub).multDensity w.D.gate w.D.gate_le V level j z
            ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  have lh : 0 < w.D.ℓ := (physical_collar_width w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
  unfold ketTrace
  refine tsum_congr fun I => ?_
  congr 1
  let n := innerCount I.val - 2
  let S := w.D.S
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n+2)
  let y := fun (v : E) (i : Fin (n+2)) => w.L (v.val i).1
  let aᵢ := fun (v : E) i => clippedRadius w.D.z w.D.t W w.D.r (y v i)
  have pos (v : E) i : 0 < aᵢ v i := (half_pos lh).trans_le (v.property.2.1 i)
  have small (v : E) i : aᵢ v i ≤ greenInjectivityRadius S := by
    have bound : aᵢ v i ≤ (w.D.t-‖y v i-w.D.z‖)/2 := min_le_left _ _
    have hfit : 2*((2*W+2)*w.D.r+3*w.D.r) < greenInjectivityRadius S := w.D.fit
    have ht2 : w.D.t ≤ (2*W+2)*w.D.r + w.D.r := w.D.ht.2
    have ha : 0 < (2*W+2)*w.D.r+3*w.D.r := w.D.ha
    linarith [w.D.hr, norm_nonneg (y v i-w.D.z)]
  have supp (v : E) i : tsupport (blobRoot d.u (aᵢ v i) (y v i)) ⊆ Metric.closedBall w.D.z w.D.t :=
    (clippedRoot_support d.hu (pos v i)).trans
      (Metric.closedBall_subset_closedBall (sub_le_self _ (pos v i).le))
  have mo := measurableSet_radialCoreBall S w.D.z w.D.t
  exact (w.banks (placementChart I) d.hu d.ub).ketTrace_mult d.hu pos small supp mo
    w.D.gate w.D.gate_le w.sym V mV V0 Vsym

end CalibratedWindow
end ThermalCrystals.PhysicalBoundary
