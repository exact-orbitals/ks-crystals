module

public import ThermalCrystals.Ground.CountLocalization
public import ThermalCrystals.CountCalibratedCoulomb
public import ThermalCrystals.GibbsNonvacuity.CoulombKato

/-! # The Coulomb energy of the state with spread electrons

The state made from one eigenfunction is a mixture over the sets of electrons in the ball, their old
positions and the orbitals that they occupy afterwards. The expectation of a symmetric function of
the positions in it is computed from the density of the new positions for given old ones. -/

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

/-- The expectation of a nonnegative symmetric function of the positions, for a fixed set of
electrons in the ball. -/
theorem GibbsIntegratedWindowTrial.trial_level_mult (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBump u) (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (bumpRoot u (a z i) (y z i)) ⊆ O)
    (hO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O))
    (g : SmoothMultiplier.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x)
    (V : SectorConfig (M.q*l^3) → ℝ) (mV : Measurable V) (V0 : ∀ x, 0 ≤ V x)
    (Vsym : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), V (x ∘ σ) = V x) (level : ℕ) :
    (∑' j, ∫⁻ z, ∫⁻ x, ENNReal.ofReal (V x * ‖h.ket g hg level j z x‖^2)
      ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
      ∂fermionConfigMeasure (Λ.supercell l hl) (n+2)) =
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
    · let enum := maskEnum j.2 card
      have eqn (z) : f j z i=F j.1 (enum i).val z := by simp only [f,maskRows,dite_eq_left card]; rfl
      simp_rw [eqn]
      exact mF j.1 (enum i).val
    · simpa only [f,maskRows,dite_eq_right card,ContinuousMap.zero_apply] using (measurable_const (a:=(0:ℝ)))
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

namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff Crowding TraceForm
variable {Λ : Lattice} {M : NeutralMotif Λ} {β W : ℝ} {d : CalibratedData W}

/-- The expectations of the positive and the negative part of the Coulomb energy in the state with
spread electrons made from the `k`-th eigenfunction, in terms of the old positions. -/
theorem countLevelTrace_coulombPart (w : CalibratedWindow d M β) (k : ℕ) (sgn : ℝ) :
    w.countLevelTrace k (w.countCoulombPart sgn) = w.levelKetCoulombPart sgn k := by
  let S := w.D.S
  let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
  let V_s : SectorConfig w.D.N → ℝ := fun x => max (sgn * Ve x) 0
  have mV_s : Measurable V_s :=
    ((GibbsNonvacuity.coulomb_measurable M w.D.l w.D.hl (evenGreen_measurable w.D.B.green_eq)).const_mul sgn).max
      measurable_const
  have same : coulomb M w.D.l w.D.hl w.D.B.green =ᵐ[fermionConfigMeasure S w.D.N] Ve :=
    coulomb_congr_ae M w.D.l w.D.hl (evenGreen_ae w.D.B.green_eq).symm
  rw [w.countLevelTrace_eq]
  unfold CalibratedWindow.levelKetCoulombPart
  refine tsum_congr fun I => ?_
  let n := innerCount I.val - 2
  let e := placementChart I
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  let tr := w.banks e d.hu d.ub
  let μ_in := fermionConfigMeasure S (n + 2)
  have lh : 0 < w.D.ℓ := (collar_width_bounds w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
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
  have changeGreen (f : SpaceSpinL2 S w.D.N) :
      (∫⁻ x, ENNReal.ofReal (max (sgn*coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
        ∂fermionConfigMeasure S w.D.N) =
        ∫⁻ x, ENNReal.ofReal (V_s x * ‖f x‖^2) ∂fermionConfigMeasure S w.D.N :=
    lintegral_congr_ae (same.mono fun x hx => by simp only [hx]; rfl)
  change ENNReal.ofReal (windowMultiplicity e)⁻¹ * (∑' j, ∫⁻ z, ∫⁻ x, ENNReal.ofReal
    (max (sgn*coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖tr.ket w.D.cutoff w.D.cutoff_le k j z x‖^2)
    ∂fermionConfigMeasure S w.D.N ∂μ_in) = _
  simp_rw [changeGreen]
  have symm (x : SectorConfig w.D.N) (σ : Equiv.Perm (Fin w.D.N)) : V_s (x ∘ σ) = V_s x := by
    simp only [V_s, Ve, GibbsNonvacuity.coulomb_perm M w.D.l w.D.hl (evenGreen_neg w.D.B.green_eq) σ x]
  rw [tr.trial_level_mult d.hu pos small supp mo w.D.cutoff w.D.cutoff_le w.sym V_s mV_s
    (fun _ => le_max_right _ _) symm k]
  exact w.multDensity_coulomb_part_eq I sgn k

end ThermalCrystals.Ground
