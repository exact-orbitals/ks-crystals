module

public import ThermalCrystals.CountCalibratedTrace
public import ThermalCrystals.WedgeWeighted

/-! # Expectation of a multiplication operator in the trial state

Let `V ≥ 0` be a measurable function of the configuration that is invariant under permutations of
the electrons. In one chart its expectation in the trial state is an explicit integral over the
old inside positions `z`, the new inside positions `y` and the outside positions `b`:

`∑_k c_k ∑_j ∫ dz p_j(z) (N!/|H|) ∫∫ V(y, b) |φ_{j,z}(y)|² |col_{k,z}(b)|²`.

Here `φ_{j,z}` is a Slater determinant of fixed spins, `col_{k,z}` is the outside part of the
truncated eigenfunction of level `k`, and `H` is the stabilizer of the set of inside labels. For the
whole trial state the expectation is the sum over the sets of inside labels. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Crowding
open Interacting Interacting.TraceForm

section Chart
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
  {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
  {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
  {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}

/-- The density in the old inside positions `z` of the expectation of `V`, for the Gibbs level
`level` and the outcome `j`: `(N!/|H|) ∫∫ V(y, b) |φ_{j,z}(y)|² |col_{level,z}(b)|²`. -/
def GibbsIntegratedWindowTrial.multDensity (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (g : SmoothMultiplier.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1) (V : SectorConfig (M.q*l^3) → ℝ)
    (level : ℕ) (j : WindowOutcome (n+2)) (z : SectorConfig (n+2)) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let F := Classical.choose (Classical.choose_spec h)
  ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin (M.q*l^3))):ℝ) / (chamberStabilizer (insideLabels e)).card) *
    ∫⁻ y', ∫⁻ b, ENNReal.ofReal (V (chamberJoin e (y',b)) *
      (‖(fixedSpinTrial (fun i => (z i).2) (boxSlater (fun i => maskRows j.2 (fun i => F j.1 i z) i)) y' : ℂ)‖^2 *
        ‖chamberColumn S e (greenProjection S '' O) (B.radialTruncatedEigenfunction g g.continuous.measurable hg level) z b‖^2))
      ∂fermionConfigMeasure S m ∂fermionConfigMeasure S (n+2)

/-- The expectation of `V` in the trial state of one chart. -/
theorem GibbsIntegratedWindowTrial.ketTrace_mult (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBump u) (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (bumpRoot u (a z i) (y z i)) ⊆ O)
    (hO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O))
    (g : SmoothMultiplier.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1)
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
      have eqn (z) : f j z i=F j.1 (enum i).val z := by simp only [f,maskRows,dite_eq_left card]; rfl
      simp_rw [eqn]
      exact mF j.1 (enum i).val
    · simpa only [f,maskRows,dite_eq_right card,ContinuousMap.zero_apply] using (measurable_const (a:=(0:ℝ)))
  unfold GibbsIntegratedWindowTrial.ketTrace
  refine tsum_congr fun level => ?_
  congr 1
  refine tsum_congr fun j => ?_
  have hV := B.trace.isPreparationSector S
  have hv := B.radialTruncatedEigenfunction_member g g.continuous.measurable hg symm level
  have fermion : B.radialTruncatedEigenfunction g g.continuous.measurable hg level ∈ FermionSpace S (M.q*l^3) := by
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
end ThermalCrystals.Crowding

namespace ThermalCrystals.Interacting
open Crowding RadialCountCutoff TraceForm

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

/-- The expectation of `V` in the calibrated trial state, as a sum over the sets of inside
labels. -/
theorem ketTrace_mult (V : SectorConfig w.D.N → ℝ) (mV : Measurable V) (V0 : ∀ x, 0 ≤ V x)
    (Vsym : ∀ x (σ : Equiv.Perm (Fin w.D.N)), V (x ∘ σ) = V x) :
    w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (V x * ‖f x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) =
      ∑' I : CrowdedLabels (M.q*w.D.l^3) 2, ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        ∑' level, ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
          ∑' j, ∫⁻ z, ENNReal.ofReal (Classical.choose (w.banks (placementChart I) d.hu d.ub) j z) *
            (w.banks (placementChart I) d.hu d.ub).multDensity w.D.cutoff w.D.cutoff_le V level j z
            ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  have lh : 0 < w.D.ℓ := (collar_width_bounds w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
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
  have supp (v : E) i : tsupport (bumpRoot d.u (aᵢ v i) (y v i)) ⊆ Metric.closedBall w.D.z w.D.t :=
    (clippedRoot_support d.hu (pos v i)).trans
      (Metric.closedBall_subset_closedBall (sub_le_self _ (pos v i).le))
  have mo := measurableSet_radialCoreBall S w.D.z w.D.t
  exact (w.banks (placementChart I) d.hu d.ub).ketTrace_mult d.hu pos small supp mo
    w.D.cutoff w.D.cutoff_le w.sym V mV V0 Vsym

end CalibratedWindow
end ThermalCrystals.Interacting
