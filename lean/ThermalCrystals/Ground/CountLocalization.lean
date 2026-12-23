module

public import ThermalCrystals.Ground.GroundColumn
public import ThermalCrystals.CountCalibratedKinetic
public import ThermalCrystals.CountCoulombFormBound
public import ThermalCrystals.CountCalibratedBlockTransport
public import ThermalCrystals.L2Norm

/-! # The ground energy and the state with spread electrons

Let `f` be the cutoff for crowded configurations and `ψ` an eigenfunction of the lowest energy. If
the electrons of `f ψ` in a ball are spread over a larger ball, the result is a mixture of vectors
with the same spins and the same total mass. Each of them has at least the ground energy, so the
energy saved by spreading the electrons is at most the kinetic energy of the cutoff
(`GroundCell.count_gain_le_localization`). -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.Crowding
open Interacting

section Chart
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBump u) (apos : ∀ z i, 0 < a z i)
    (fit : ∀ z i, a z i ≤ greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (bumpRoot u (a z i) (y z i)) ⊆ O)
    (hO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O))
    (g : SmoothMultiplier.Rep (M.q*l^3)) (hg : ∀ x, |g x| ≤ 1)
    (symm : ∀ x (π : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ π) = g x)

include hu apos fit support hO symm

/-- A vector with spread electrons has the numbers of up and down spins of the eigenfunction. Its
mass is the probability of its outcome times the mass of the eigenfunction for the given positions
in the ball. -/
theorem GibbsIntegratedWindowTrial.truncatedEigenfunction_sector_mass
    (level : ℕ) (j : WindowOutcome (n+2)) :
    let S := Λ.supercell l hl
    ∀ᵐ z ∂fermionConfigMeasure S (n+2),
      h.ket g hg level j z ∈ B.trace.space S ∧
      ‖h.ket g hg level j z‖^2 = Classical.choose h j z * (windowMultiplicity e *
        ∫ b, ‖chamberColumn S e (greenProjection S '' O)
          (B.radialTruncatedEigenfunction g g.continuous.measurable hg level) z b‖^2 ∂fermionConfigMeasure S m) := by
  classical
  intro S
  obtain ⟨mp, mF, range, _, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  let F := Classical.choose (Classical.choose_spec h)
  let f := fun z => maskRows j.2 (fun i => F j.1 i z)
  have mf (i : Fin (n+2)) : Measurable (fun z : SectorConfig (n+2) × Cell => f z.1 i z.2) := by
    by_cases card : j.2.card = n+2
    · simpa only [f, maskRows, dite_eq_left card] using mF j.1 (maskEnum j.2 card i).val
    · simpa only [f, maskRows, dite_eq_right card, ContinuousMap.zero_apply] using (measurable_const (a := (0 : ℝ)))
  have ctl := h.row_controls hu apos fit support
  have hv := B.radialTruncatedEigenfunction_member g g.continuous.measurable hg symm level
  obtain ⟨_, _, rep⟩ := weightedWindowKet_data_in S e _ hO (B.trace.isPreparationSector S) _ hv
    _ (mp j) (range j) f mf (fun z hz => (ctl j z hz).1) (fun z hz => (ctl j z hz).2)
  exact rep.mono fun _ hz => ⟨hz.1, hz.2.2⟩

/-- For a fixed set of electrons in the ball, the masses of the vectors with spread electrons add up
to the mass of the cut off eigenfunction, times the multiplicity of the antisymmetrization. -/
theorem GibbsIntegratedWindowTrial.truncatedEigenfunction_chart_mass (hE : MeasurableSet E) (level : ℕ) :
    let S := Λ.supercell l hl
    let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg level
    HasSum (fun j => ∫ z, ‖h.ket g hg level j z‖^2 ∂fermionConfigMeasure S (n+2))
      (windowMultiplicity e * ∫ x in acceptedChamber e (greenProjection S '' O) E,
        ‖v x‖^2 ∂fermionConfigMeasure S (M.q*l^3)) := by
  classical
  intro S v
  let μ := fermionConfigMeasure S (n+2)
  let ν := fermionConfigMeasure S m
  let p := Classical.choose h
  let b z := windowMultiplicity e * ∫ x, ‖chamberColumn S e (greenProjection S '' O) v z x‖^2 ∂ν
  have ib : Integrable b μ := ((memLp_two_iff_integrable_sq_norm
    (measurable_chamberColumn S e _ hO v).aestronglyMeasurable).1
    (chamberColumn_memLp S e _ hO v)).integral_prod_left.const_mul _
  have nb z : 0 ≤ b z := mul_nonneg (windowMultiplicity_pos e).le (integral_nonneg fun x => sq_nonneg _)
  obtain ⟨mp, _, range, mass, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  have row z : HasSum (fun j => p j z * b z) (E.indicator b z) := by
    convert (mass z).mul_right (b z) using 1
    by_cases mem : z ∈ E <;> simp [mem]
  have totals := hasSum_integral_of_dominated_convergence (fun j z => p j z * b z)
    (fun j => (mp j).aestronglyMeasurable.mul ib.aestronglyMeasurable)
    (fun j => ae_of_all μ fun z => le_of_eq (Real.norm_of_nonneg (mul_nonneg (range j z).1 (nb z))))
    (ae_of_all μ fun z => (row z).summable)
    ((ib.indicator hE).congr (ae_of_all μ fun z => (row z).tsum_eq.symm))
    (ae_of_all μ row)
  rw [integral_indicator hE] at totals
  change HasSum _ (∫ z in E, windowMultiplicity e *
    (∫ x, ‖chamberColumn S e (greenProjection S '' O) v z x‖^2 ∂ν) ∂μ) at totals
  rw [integral_const_mul, acceptedColumn_mass S e hO hE v] at totals
  apply totals.congr_fun
  intro j
  exact integral_congr_ae ((h.truncatedEigenfunction_sector_mass hu apos fit support hO g hg symm level j).mono
    fun _ hz => hz.2)

end Chart

/-- The mass of a cut off function is the sum, over the sets of electrons in the ball, of its masses
where exactly these electrons are in the ball. -/
theorem truncatedEigenfunction_placement_mass {S : Lattice} {N : ℕ} (g : SmoothMultiplier.Rep N)
    (ψ : SpaceSpinL2 S N) (U : Set Cell) (hU : MeasurableSet U)
    (E : ∀ n, Set (SectorConfig n)) (hE : ∀ n, MeasurableSet (E n))
    (cover : ∀ x, g x ≠ 0 → (2 : ℝ) ≤ electronCount U x ∧
      ∀ {n : ℕ} (e : Fin n ↪ Fin N), (∀ i, (x (e i)).1 ∈ U) → (fun i => x (e i)) ∈ E n) :
    let v := SmoothMultiplier.mult S g ψ
    (∑' I : CrowdedLabels N 2,
      ∫ x in placementEvent U E I, ‖v x‖^2 ∂fermionConfigMeasure S N) = ‖v‖^2 := by
  classical
  intro v
  let μ := fermionConfigMeasure S N
  let f x := ENNReal.ofReal (‖(g x : ℂ) * ψ x‖^2)
  have total := placement_lintegral_sum U hU E hE μ (H := {x | g x ≠ 0}) cover f
    (fun x hx => by
      have h : g x = 0 := by simpa using hx
      simp [f, h])
  have rep : ∀ᵐ x ∂μ, v x = (g x : ℂ) * ψ x := SmoothMultiplier.mult_ae S g ψ
  have changeM (ν : Measure (SectorConfig N)) (hμ : ν ≤ μ) :
      ENNReal.ofReal (∫ x, ‖v x‖^2 ∂ν) = ∫⁻ x, f x ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal ((integrable_norm_sq_Lp v).mono_measure hμ)
      (ae_of_all _ fun x => sq_nonneg _)]
    have repν := rep.filter_mono (ae_mono hμ)
    exact lintegral_congr_ae (repν.mono fun _ hx => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) hx)
  let := Fintype.ofFinite (CrowdedLabels N 2)
  rw [← integral_norm_sq_Lp, tsum_fintype]
  apply (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg fun x => sq_nonneg _), changeM μ le_rfl]
  rw [tsum_fintype] at total
  exact (Finset.sum_congr rfl (fun I _ => changeM (μ.restrict (placementEvent U E I)) Measure.restrict_le_self)).trans total

end ThermalCrystals.Crowding

namespace ThermalCrystals.Interacting
open Crowding
/-- The vectors with spread electrons are in `H¹`, and their Coulomb energy is absolutely
convergent. -/
theorem CalibratedWindow.truncatedEigenfunction_form_domain {Λ : Lattice} {M : NeutralMotif Λ}
    {β W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)
    (I : CrowdedLabels (M.q*w.D.l^3) 2) (level : ℕ) (j : WindowOutcome (innerCount I.val - 2 + 2)) :
    let e := placementChart I
    let ket := (w.banks e d.hu d.ub).ket w.D.cutoff w.D.cutoff_le level j
    ∀ᵐ z ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2),
      sectorMemH1 w.D.S (ket z) ∧
      Integrable (fun x => |coulomb M w.D.l w.D.hl w.D.B.green x| * ‖ket z x‖^2)
        (fermionConfigMeasure w.D.S w.D.N) := by
  intro e ket
  let F (j' : WindowOutcome (innerCount I.val - 2 + 2)) z :=
    TraceForm.sectorKinENN w.D.S ((w.banks e d.hu d.ub).ket w.D.cutoff w.D.cutoff_le level j' z)
  let μ := fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)
  have bound := w.chart_level_ketKin_le I level
  have hsum : (∑' j', ∫⁻ z, F j' z ∂μ) ≠ ⊤ := by
    intro inf
    have pos : ENNReal.ofReal (windowMultiplicity e)⁻¹ ≠ 0 := by
      simpa using inv_pos.mpr (windowMultiplicity_pos e)
    have finite := (bound.trans_lt ENNReal.ofReal_lt_top).ne
    change ENNReal.ofReal (windowMultiplicity e)⁻¹ * (∑' j', ∫⁻ z, F j' z ∂μ) ≠ ⊤ at finite
    simp [inf, pos] at finite
  have fint : (∫⁻ z, F j z ∂μ) ≠ ⊤ := ne_top_of_le_ne_top hsum (le_tsum (fun j' => ∫⁻ z, F j' z ∂μ) j)
  have hae := ae_lt_top' (w.aemeasurable_sectorKinENN_ket e level j) fint
  obtain ⟨a, b, _, _, hardy⟩ := w.D.B.coulombFormBound
  filter_upwards [hae] with z hz
  refine ⟨sectorMemH1_of_kinENN (ket z) hz.ne, ?_⟩
  apply (lintegral_ofReal_ne_top_iff_integrable ((continuous_abs.comp_aestronglyMeasurable w.coulomb_aesm).mul ((Lp.aestronglyMeasurable (ket z)).norm.pow 2))
    (ae_of_all _ fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))).1
  exact ((hardy (ket z)).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz, ENNReal.ofReal_lt_top⟩)).ne

namespace CalibratedWindow
variable {Λ : Lattice} {M : NeutralMotif Λ} {β W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)

/-- An outcome: the set of electrons in the ball and the orbitals that they occupy after they are
spread. -/
abbrev spreadOutcome := (I : CrowdedLabels (M.q*w.D.l^3) 2) × WindowOutcome (innerCount I.val - 2 + 2)

/-- The measure of the old positions of the electrons in the ball, divided by the multiplicity of
the antisymmetrization. -/
abbrev spreadOutcomeMeasure (p : w.spreadOutcome) : Measure (SectorConfig (innerCount p.1.val - 2 + 2)) :=
  ENNReal.ofReal (windowMultiplicity (placementChart p.1))⁻¹ •
    fermionConfigMeasure w.D.S (innerCount p.1.val - 2 + 2)

/-- The vector with spread electrons made from the `n`-th eigenfunction, for one outcome. -/
abbrev spreadOutcomeState (n : ℕ) (p : w.spreadOutcome) :=
  (w.banks (placementChart p.1) d.hu d.ub).ket w.D.cutoff w.D.cutoff_le n p.2

/-- The expectation of a nonnegative observable in the unnormalized state made from the `n`-th
eigenfunction. -/
def countLevelTrace (n : ℕ) (Q : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : w.spreadOutcome, ∫⁻ z, Q (w.spreadOutcomeState n p z) ∂w.spreadOutcomeMeasure p

theorem countLevelTrace_eq (n : ℕ) (Q : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞) :
    w.countLevelTrace n Q = ∑' I : CrowdedLabels (M.q*w.D.l^3) 2,
      ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        ∑' j, ∫⁻ z, Q ((w.banks (placementChart I) d.hu d.ub).ket w.D.cutoff w.D.cutoff_le n j z)
          ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  unfold countLevelTrace
  rw [tsum_sigma']
  refine tsum_congr fun I => ?_
  simp only [spreadOutcomeMeasure, lintegral_smul_measure, smul_eq_mul, ENNReal.tsum_mul_left, spreadOutcomeState]

/-- If the expectation in the state made from the canonical mixture is finite, then so is the one
for each eigenfunction, because the canonical weights are positive. -/
theorem countLevelTrace_ne_top (n : ℕ) (Q : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞)
    (finite : w.ketTrace Q ≠ ⊤) : w.countLevelTrace n Q ≠ ⊤ := by
  let c := ENNReal.ofReal (canonicalGibbs w.D.B.levels n)
  have cp : c ≠ 0 := by simpa only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le] using canonicalGibbs_pos w.D.B.levels n
  have h : c * w.countLevelTrace n Q ≤ w.ketTrace Q := by
    rw [w.countLevelTrace_eq, ← ENNReal.tsum_mul_left]
    unfold ketTrace GibbsIntegratedWindowTrial.ketTrace
    apply tsum_le_tsum
    intro I
    dsimp only
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (le_tsum (fun m => ENNReal.ofReal (canonicalGibbs w.D.B.levels m) *
      ∑' j, ∫⁻ z, Q ((w.banks (placementChart I) d.hu d.ub).ket w.D.cutoff w.D.cutoff_le m j z)
        ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) n)
  intro inf
  simp [inf, cp] at h
  exact finite h

private theorem spreadOutcome_chart (n : ℕ) (I : CrowdedLabels (M.q*w.D.l^3) 2) :
    (∀ j, (∀ᵐ z ∂w.spreadOutcomeMeasure ⟨I,j⟩, w.spreadOutcomeState n ⟨I,j⟩ z ∈ w.D.B.trace.space w.D.S) ∧
      Integrable (fun z => ‖w.spreadOutcomeState n ⟨I,j⟩ z‖^2) (w.spreadOutcomeMeasure ⟨I,j⟩) ∧
      AEStronglyMeasurable (w.spreadOutcomeState n ⟨I,j⟩) (w.spreadOutcomeMeasure ⟨I,j⟩)) ∧
    HasSum (fun j => ∫ z, ‖w.spreadOutcomeState n ⟨I,j⟩ z‖^2 ∂w.spreadOutcomeMeasure ⟨I,j⟩)
      (∫ x in placementEvent (torusBall w.D.S w.D.z w.D.t)
        (directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ) I, ‖w.D.level n x‖^2
        ∂fermionConfigMeasure w.D.S w.D.N) := by
  let t := innerCount I.val - 2 + 2
  let e := placementChart I
  let E := directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ t
  let y (z : E) (i : Fin t) := w.L (z.val i).1
  let a (z : E) i := clippedRadius w.D.z w.D.t W w.D.r (y z i)
  let tr := w.banks e d.hu d.ub
  have hp (z : E) i : 0 < a z i := (half_pos w.ell_pos).trans_le (z.property.2.1 i)
  have hfit (z : E) i : a z i ≤ greenInjectivityRadius w.D.S := by
    have b : a z i ≤ (w.D.t - ‖y z i - w.D.z‖)/2 := min_le_left _ _
    have fit : 2*((2*W+2)*w.D.r+3*w.D.r) < greenInjectivityRadius w.D.S := w.D.fit
    have ht : w.D.t ≤ (2*W+2)*w.D.r+w.D.r := w.D.ht.2
    linarith only [b, fit, ht, w.D.ha, w.D.hr, norm_nonneg (y z i - w.D.z)]
  have supp (z : E) i : tsupport (bumpRoot d.u (a z i) (y z i)) ⊆ Metric.closedBall w.D.z w.D.t :=
    (clippedRoot_support d.hu (hp z i)).trans (Metric.closedBall_subset_closedBall (sub_le_self _ (hp z i).le))
  have hO := measurableSet_radialCoreBall w.D.S w.D.z w.D.t
  have hE := measurableSet_directInsideLists w.D.S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ t
  have mult := windowMultiplicity_pos e
  constructor
  · intro j
    have h := tr.truncatedEigenfunction_sector_mass d.hu hp hfit supp hO w.D.cutoff w.D.cutoff_le w.sym n j
    have dat := tr.ket_data d.hu hp hfit supp hO hE w.D.cutoff w.D.cutoff_le w.sym n
    exact ⟨Measure.ae_smul_measure (h.mono fun _ hx => hx.1) _,
      (dat.1 j).2.1.smul_measure ENNReal.ofReal_ne_top,
      (dat.1 j).1.mono_ac Measure.smul_absolutelyContinuous⟩
  · have sum := (tr.truncatedEigenfunction_chart_mass d.hu hp hfit supp hO w.D.cutoff w.D.cutoff_le w.sym hE n).mul_left
      (windowMultiplicity e)⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ mult.ne', one_mul] at sum
    apply sum.congr_fun
    intro j
    rw [spreadOutcomeMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr mult.le)]
    rfl

/-- The state made from the `n`-th eigenfunction has the mass of the cut off eigenfunction. -/
theorem spreadOutcome_mass (n : ℕ) :
    HasSum (fun p : w.spreadOutcome => ∫ z, ‖w.spreadOutcomeState n p z‖^2 ∂w.spreadOutcomeMeasure p)
      (‖SmoothMultiplier.mult w.D.S w.D.cutoff (w.D.B.ψ n)‖^2) := by
  classical
  let O := torusBall w.D.S w.D.z w.D.t
  let E := directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ
  let f (p : w.spreadOutcome) := ∫ z, ‖w.spreadOutcomeState n p z‖^2 ∂w.spreadOutcomeMeasure p
  have cover (x : SectorConfig w.D.N) (hx : w.D.cutoff x ≠ 0) :
      (2:ℝ) ≤ electronCount O x ∧ ∀ {m} (e : Fin m ↪ Fin w.D.N),
        (∀ i, (x (e i)).1 ∈ O) → (fun i => x (e i)) ∈ E m := by
    refine ⟨?_, fun e he => (w.lists x hx e he).2.2⟩
    by_contra h
    apply hx
    rw [w.val x, ite_eq_right]
    exact_mod_cast h
  have total := truncatedEigenfunction_placement_mass w.D.cutoff (w.D.B.ψ n) O
    (measurableSet_radialCoreBall _ _ _) E (measurableSet_directInsideLists _ _ w.mL _ _ _ _ _) cover
  have eqv : w.D.level n = SmoothMultiplier.mult w.D.S w.D.cutoff (w.D.B.ψ n) := by
    apply Lp.ext
    unfold CountWindow.level GibbsCell.radialTruncatedEigenfunction
    exact (MemLp.coeFn_toLp _).trans (SmoothMultiplier.mult_ae _ _ _).symm
  let := Fintype.ofFinite (CrowdedLabels (M.q*w.D.l^3) 2)
  have hs : Summable f := (summable_sigma_of_nonneg (fun p => integral_nonneg fun z => sq_nonneg _)).mpr
    ⟨fun I => (w.spreadOutcome_chart n I).2.summable, (hasSum_fintype _).summable⟩
  have all := hs.tsum_sigma' (fun I => (w.spreadOutcome_chart n I).2.summable)
  have totalf : (∑' p, f p) = ‖SmoothMultiplier.mult w.D.S w.D.cutoff (w.D.B.ψ n)‖^2 := calc
    _ = ∑' I, ∑' j, f ⟨I,j⟩ := all
    _ = ∑' I : CrowdedLabels w.D.N 2, ∫ x in placementEvent O E I,
        ‖SmoothMultiplier.mult w.D.S w.D.cutoff (w.D.B.ψ n) x‖^2 ∂fermionConfigMeasure w.D.S w.D.N :=
      tsum_congr fun I => (w.spreadOutcome_chart n I).2.tsum_eq.trans (by rw [eqv])
    _ = _ := total
  rw [← totalf]
  exact hs.hasSum

/-- The expectation of the positive part (`sgn = 1`) or the negative part (`sgn = -1`) of the
Coulomb energy. -/
def countCoulombPart (sgn : ℝ) (u : SpaceSpinL2 w.D.S w.D.N) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (max (sgn * coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖u x‖^2)
    ∂fermionConfigMeasure w.D.S w.D.N

private theorem countCoulombPart_measurable (sgn : ℝ) (n : ℕ) (p : w.spreadOutcome) :
    AEMeasurable (fun z => w.countCoulombPart sgn (w.spreadOutcomeState n p z)) (w.spreadOutcomeMeasure p) := by
  let V x := max (sgn * coulomb M w.D.l w.D.hl w.D.B.green x) 0
  have hV : AEStronglyMeasurable V (fermionConfigMeasure w.D.S w.D.N) :=
    (aestronglyMeasurable_const.mul w.coulomb_aesm).sup aestronglyMeasurable_const
  obtain ⟨φ, hφ⟩ := TraceForm.mult_overlap_ae
    (fun a : SectorSpin w.D.N × SectorFreq w.D.N => sectorMode w.D.S a.1 a.2)
    (TraceForm.sector_parseval_norm w.D.S) V hV (fun x => le_max_right _ _)
  have hk := ((w.spreadOutcome_chart n p.1).1 p.2).2.2
  have eq : w.countCoulombPart sgn = TraceForm.overlapForm φ := funext hφ
  rw [eq]
  exact AEMeasurable.tsum fun i => ((aestronglyMeasurable_const.inner hk).norm.pow 2).aemeasurable.ennreal_ofReal

private theorem countTrace_integral (n : ℕ) (Q : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞)
    (meas : ∀ p, AEMeasurable (fun z => Q (w.spreadOutcomeState n p z)) (w.spreadOutcomeMeasure p))
    (fin : w.ketTrace Q ≠ ⊤) :
    let σ := BlockTransport.sigmaSum w.spreadOutcomeMeasure
    let f := fun z : (p : w.spreadOutcome) × SectorConfig (innerCount p.1.val - 2 + 2) =>
      Q (w.spreadOutcomeState n z.1 z.2)
    Integrable (fun z => (f z).toReal) σ ∧
      (∫ z, (f z).toReal ∂σ) = (w.countLevelTrace n Q).toReal ∧ ∀ᵐ z ∂σ, f z < ⊤ := by
  intro σ f
  have fm : AEMeasurable f σ := (BlockTransport.aestronglyMeasurable_sigmaSum w.spreadOutcomeMeasure
    (f := f) (fun p => (meas p).aestronglyMeasurable)).aemeasurable
  have eq : (∫⁻ z, f z ∂σ) = w.countLevelTrace n Q := BlockTransport.lintegral_sigmaSum _ _
  have flt : (∫⁻ z, f z ∂σ) ≠ ⊤ := eq ▸ w.countLevelTrace_ne_top n Q fin
  have ae := ae_lt_top' fm flt
  exact ⟨integrable_toReal_of_lintegral_ne_top fm flt, (integral_toReal fm ae).trans (congrArg ENNReal.toReal eq), ae⟩

end CalibratedWindow
end ThermalCrystals.Interacting

namespace ThermalCrystals.Ground
open Interacting Crowding

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- The kinetic energy plus the Coulomb energy of a function of all electrons. -/
def countFormEnergy (Γ : GroundCell M l hl) (u : SpaceSpinL2 S N) : ℝ :=
  (sectorKin S u u).re + ∫ x, coulomb M l hl Γ.cell.green x * ‖u x‖^2 ∂fermionConfigMeasure S N

/-- The lowest eigenvalue times the squared norm bounds the energy of every function from below. -/
theorem countFormEnergy_ge_minimum (Γ : GroundCell M l hl) (n : ℕ)
    (hmin : ∀ m, Γ.cell.levels.energy n ≤ Γ.cell.levels.energy m)
    (u : SpaceSpinL2 S N) (hsector : u ∈ Γ.cell.trace.space S) (h1 : sectorMemH1 S u)
    (hV : Integrable (fun x => |coulomb M l hl Γ.cell.green x| * ‖u x‖^2) (fermionConfigMeasure S N)) :
    Γ.cell.levels.energy n * ‖u‖^2 ≤ Γ.countFormEnergy u := by
  have h := (Γ.cell.form_energy_le u hsector h1 hV _ hmin).2
  apply sub_nonneg.mp
  exact (tsum_nonneg (fun j => mul_nonneg (sub_nonneg.mpr (hmin j))
    (sq_nonneg ‖inner ℂ (Γ.cell.ψ j) u‖))).trans h

/-- There is a mixture of functions with the same spins and the same mass as the cut off
eigenfunction `g ψ_n`, and with an energy lower by at least `gain`. -/
def CountGainInequality (Γ : GroundCell M l hl) (g : SmoothMultiplier.Rep N) (n : ℕ) (gain : ℝ) : Prop :=
  ∃ (α : Type) (m : MeasurableSpace α), letI := m
    ∃ (σ : Measure α) (u : α → SpaceSpinL2 S N),
      (∀ᵐ a ∂σ, u a ∈ Γ.cell.trace.space S ∧ sectorMemH1 S (u a) ∧
        Integrable (fun x => |coulomb M l hl Γ.cell.green x| * ‖u a x‖^2) (fermionConfigMeasure S N)) ∧
      Integrable (fun a => ‖u a‖^2) σ ∧ Integrable (fun a => Γ.countFormEnergy (u a)) σ ∧
      (∫ a, ‖u a‖^2 ∂σ) = ‖SmoothMultiplier.mult S g (Γ.cell.ψ n)‖^2 ∧
      (∫ a, Γ.countFormEnergy (u a) ∂σ) + gain ≤ Γ.countFormEnergy (SmoothMultiplier.mult S g (Γ.cell.ψ n))

private theorem integrable_sum_outcomes {ι : Type} [Countable ι] {X : ι → Type}
    [∀ i, MeasurableSpace (X i)] (σ : ∀ i, Measure (X i)) (f : (i : ι) → X i → ℝ)
    (int : ∀ i, Integrable (f i) (σ i)) (total : Summable (fun i => ∫ x, ‖f i x‖ ∂σ i)) :
    Integrable (fun z : Σ i, X i => f z.1 z.2) (BlockTransport.sigmaSum σ) ∧
      (∫ z : Σ i, X i, f z.1 z.2 ∂BlockTransport.sigmaSum σ) = ∑' i, ∫ x, f i x ∂σ i := by
  let F := fun z : Σ i, X i => f z.1 z.2
  have hi : Integrable F (BlockTransport.sigmaSum σ) := by
    unfold BlockTransport.sigmaSum
    apply integrable_sum_measure
    · exact fun i => ((BlockTransport.measurableEmbedding_sigmaMk i).integrable_map_iff (g := F)).mpr (int i)
    · convert total using 1
      funext i
      exact (BlockTransport.measurableEmbedding_sigmaMk i).integral_map (fun z => ‖F z‖)
  refine ⟨hi, (integral_sum_measure hi).trans ?_⟩
  exact tsum_congr fun i => (BlockTransport.measurableEmbedding_sigmaMk i).integral_map F

/-- The state with spread electrons lowers the energy by `gain` if its kinetic energy plus the
positive part minus the negative part of its Coulomb energy does so. -/
theorem countGainInequality_of_trial_traces {W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M 1)
    (Γ : GroundCell M w.D.l w.D.hl) (hB : Γ.cell = w.D.B) (n : ℕ) (gain : ℝ)
    (budget : (w.countLevelTrace n (TraceForm.sectorKinENN w.D.S)).toReal +
      ((w.countLevelTrace n (w.countCoulombPart 1)).toReal - (w.countLevelTrace n (w.countCoulombPart (-1))).toReal) +
      gain ≤ Γ.countFormEnergy (SmoothMultiplier.mult w.D.S w.D.cutoff (Γ.cell.ψ n))) :
    Γ.CountGainInequality w.D.cutoff n gain := by
  let Z := (p : w.spreadOutcome) × SectorConfig (innerCount p.1.val - 2 + 2)
  let σ := BlockTransport.sigmaSum w.spreadOutcomeMeasure
  let u (z : Z) := w.spreadOutcomeState n z.1 z.2
  let K : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞ := TraceForm.sectorKinENN w.D.S
  let P := w.countCoulombPart 1
  let Np := w.countCoulombPart (-1)
  let V := coulomb M w.D.l w.D.hl w.D.B.green
  have kfin : w.ketTrace K ≠ ⊤ := (calibrated_ket_kinetic d M 1 w).1
  obtain ⟨fp, fn⟩ := w.ketTrace_coulomb_parts_ne_top w.D.B.coulombFormBound kfin
  have pEq : P = (fun v : SpaceSpinL2 w.D.S w.D.N => ∫⁻ x, ENNReal.ofReal (max (V x) 0 * ‖v x‖^2)
      ∂fermionConfigMeasure w.D.S w.D.N) := funext fun v => by simp only [P, V, CalibratedWindow.countCoulombPart, one_mul]
  have nEq : Np = (fun v : SpaceSpinL2 w.D.S w.D.N => ∫⁻ x, ENNReal.ofReal (max (-V x) 0 * ‖v x‖^2)
      ∂fermionConfigMeasure w.D.S w.D.N) := funext fun v => by simp only [Np, V, CalibratedWindow.countCoulombPart, neg_one_mul]
  have pfin : w.ketTrace P ≠ ⊤ := pEq ▸ fp
  have nfin : w.ketTrace Np ≠ ⊤ := nEq ▸ fn
  obtain ⟨ik, ek, ak⟩ := w.countTrace_integral n K (fun p =>
    (w.aemeasurable_sectorKinENN_ket (placementChart p.1) n p.2).mono_ac Measure.smul_absolutelyContinuous) kfin
  obtain ⟨ip, ep, ap⟩ := w.countTrace_integral n P (w.countCoulombPart_measurable 1 n) pfin
  obtain ⟨in', en, an⟩ := w.countTrace_integral n Np (w.countCoulombPart_measurable (-1) n) nfin
  have split : (fun z => Γ.countFormEnergy (u z)) =ᵐ[σ] fun z =>
      (K (u z)).toReal + ((P (u z)).toReal - (Np (u z)).toReal) := by
    filter_upwards [ak, ap, an] with z hz hp hn
    rw [countFormEnergy, hB, TraceForm.sectorKin_re_eq _ _ hz.ne]
    congr 1
    have pos : (∫⁻ x, ENNReal.ofReal (max (V x) 0 * ‖u z x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ := by
      simpa only [P, CalibratedWindow.countCoulombPart, one_mul, V, u] using hp.ne
    have neg : (∫⁻ x, ENNReal.ofReal (max (-V x) 0 * ‖u z x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ := by
      simpa only [Np, CalibratedWindow.countCoulombPart, neg_one_mul, V, u] using hn.ne
    simpa only [P, Np, CalibratedWindow.countCoulombPart, one_mul, neg_one_mul] using
      (TraceForm.integral_mul_of_parts V w.coulomb_aesm (u z) pos neg).2
  have mass := w.spreadOutcome_mass n
  obtain ⟨mi, mt⟩ := integrable_sum_outcomes w.spreadOutcomeMeasure (fun p z => ‖w.spreadOutcomeState n p z‖^2)
    (fun p => ((w.spreadOutcome_chart n p.1).1 p.2).2.1)
    (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using mass.summable)
  refine ⟨Z, inferInstance, σ, u, ?_, mi, (ik.add (ip.sub in')).congr split.symm, ?_, ?_⟩
  · apply Measure.ae_sum_iff.mpr
    intro p
    apply (BlockTransport.measurableEmbedding_sigmaMk p).ae_map_iff.mpr
    rw [hB]
    exact (((w.spreadOutcome_chart n p.1).1 p.2).1).and (Measure.ae_smul_measure (w.truncatedEigenfunction_form_domain p.1 n p.2) _)
  · rw [hB]
    exact mt.trans mass.tsum_eq
  · have subInt : Integrable (fun z : Z => (P (u z)).toReal - (Np (u z)).toReal) σ := ip.sub in'
    have ki : Integrable (fun z : Z => (K (u z)).toReal) σ := ik
    have pi' : Integrable (fun z : Z => (P (u z)).toReal) σ := ip
    have ni : Integrable (fun z : Z => (Np (u z)).toReal) σ := in'
    rw [integral_congr_ae split, integral_add ki subInt, integral_sub pi' ni]
    calc
      _ = (w.countLevelTrace n K).toReal + ((w.countLevelTrace n P).toReal - (w.countLevelTrace n Np).toReal) + gain :=
        congrArg₂ (· + ·) (congrArg₂ (· + ·) ek (congrArg₂ (· - ·) ep en)) rfl
      _ ≤ _ := budget

/-- **Localization.** For an eigenfunction `ψ_n` of the lowest energy, the energy that can be gained
from the cut off function `g ψ_n` is at most `½ ‖∇g ψ_n‖²`. -/
theorem count_gain_le_localization (Γ : GroundCell M l hl) (g : SmoothMultiplier.Rep N)
    (J : SmoothMultiplier.Derivatives S g) (hg : ∀ x, |g x| ≤ 1) (n : ℕ)
    (hmin : ∀ m, Γ.cell.levels.energy n ≤ Γ.cell.levels.energy m) {gain : ℝ}
    (trial : Γ.CountGainInequality g n gain) :
    gain ≤ (1/2:ℝ) * ∑ i, ∑ j, ‖SmoothMultiplier.mult S (J.d i j) (Γ.cell.ψ n)‖^2 := by
  obtain ⟨α, m, σ, u, domain, massInt, energyInt, mass, budget⟩ := trial
  let := m
  have lower := integral_mono_ae (massInt.const_mul (Γ.cell.levels.energy n)) energyInt
    (domain.mono fun a h => Γ.countFormEnergy_ge_minimum n hmin _ h.1 h.2.1 h.2.2)
  rw [integral_const_mul, mass] at lower
  have eqGate : Γ.cell.radialTruncatedEigenfunction g g.continuous.measurable hg n = SmoothMultiplier.mult S g (Γ.cell.ψ n) := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (SmoothMultiplier.mult_ae _ g _).symm
  have ims := (Γ.cell.level_truncated_form g J hg n).2
  rw [eqGate] at ims
  change Γ.countFormEnergy _ = _ at ims
  linarith only [lower, budget, ims]

/-- The expectation of `g²` in the ground state is the weighted sum of `‖g ψ_n‖²`. -/
theorem count_multiplier_hasSum (Γ : GroundCell M l hl) (g : SmoothMultiplier.Rep N) :
    HasSum (fun n => Γ.weight n * ‖SmoothMultiplier.mult S g (Γ.cell.ψ n)‖^2)
      (∫ x, (g x)^2 ∂Γ.configurationLaw) := by
  obtain ⟨hs, hv⟩ := Γ.bounded_observable (fun x => (g x)^2) (g.continuous.pow 2).measurable
    (C := ‖g‖^2) (fun x => ⟨sq_nonneg _, by
      simpa using pow_le_pow_left₀ (norm_nonneg (g x)) (g.norm_coe_le_norm x) 2⟩)
  rw [← hv]
  apply hs.hasSum.congr_fun
  intro n
  congr 1
  rw [← integral_norm_sq_Lp]
  apply integral_congr_ae
  filter_upwards [SmoothMultiplier.mult_ae S g (Γ.cell.ψ n)] with x hx
  simp [hx, mul_pow, mul_comm]

/-- The localization inequality averaged over the mixture: if each `g ψ_n` allows the gain
`rate ‖g ψ_n‖² - lowInnerCountBound`, then `rate ⟨g²⟩ - lowInnerCountBound ≤ ½ ⟨|∇g|²⟩`. -/
theorem count_gain_sum (Γ : GroundCell M l hl) (g : SmoothMultiplier.Rep N)
    (J : SmoothMultiplier.Derivatives S g) (hg : ∀ x, |g x| ≤ 1) (rate leak : ℝ)
    (trials : ∀ n, Γ.weight n ≠ 0 →
      Γ.CountGainInequality g n (rate * ‖SmoothMultiplier.mult S g (Γ.cell.ψ n)‖^2 - leak)) :
    rate * (∫ x, (g x)^2 ∂Γ.configurationLaw) - leak ≤
      (1/2:ℝ) * ∑ i, ∑ j, ∫ x, (J.d i j x)^2 ∂Γ.configurationLaw := by
  have lower := ((Γ.count_multiplier_hasSum g).mul_left rate).sub (Γ.weight_sum.mul_right leak)
  have upper := (hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ => Γ.count_multiplier_hasSum (J.d i j)).mul_left (1/2:ℝ)
  rw [one_mul] at lower
  apply hasSum_le _ lower upper
  intro n
  by_cases hn : Γ.weight n = 0
  · simp [hn]
  · have bound := Γ.count_gain_le_localization g J hg n (Γ.ground n hn) (trials n hn)
    have scaled := mul_le_mul_of_nonneg_left bound (Γ.weight_nonneg n)
    change rate * (Γ.weight n * _) - Γ.weight n * leak ≤
      (1/2:ℝ) * ∑ i, ∑ j, Γ.weight n * ‖SmoothMultiplier.mult S (J.d i j) (Γ.cell.ψ n)‖^2
    calc
      _ = Γ.weight n * (rate * ‖SmoothMultiplier.mult S g (Γ.cell.ψ n)‖^2 - leak) := by ring
      _ ≤ Γ.weight n * ((1/2:ℝ) * ∑ i, ∑ j, ‖SmoothMultiplier.mult S (J.d i j) (Γ.cell.ψ n)‖^2) := scaled
      _ = _ := by rw [mul_left_comm (Γ.weight n) (1/2:ℝ)]; simp only [Finset.mul_sum]

end GroundCell
end ThermalCrystals.Ground
