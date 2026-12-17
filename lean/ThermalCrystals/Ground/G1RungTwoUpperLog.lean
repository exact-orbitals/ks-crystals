import ThermalCrystals.Ground.TheoremJBSourceColumn
import ThermalCrystals.Ground.G1LogLift
import ThermalCrystals.Ground.TwoHoleShellRatesLowerModeExp
import ThermalCrystals.Ground.G2TopWeakLogRows
import ThermalCrystals.Ground.G2TopReceiverAngular

/-! # Both marginal laws from the physical upper shell witness -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open ColumnEngine
open private ShellRates.locInt_sum from ThermalCrystals.Ground.TwoHoleShellRatesLowerModeExp
open private g1_T2_slice_memLp_local from ThermalCrystals.Ground.G1MixedShellSuccessor
open private g1_locallyIntegrableOn_cover g1_dilation_of_open_cover
  from ThermalCrystals.Ground.G1RungTwoDyadicWeakGlue
open private g2_top_ang_loc g2_top_legal_scale from ThermalCrystals.Ground.G2TopWeakLogRows
open private G2Top.receiver_test_sphere G2Top.scale_receiver_jet
  from ThermalCrystals.Ground.G2TopReceiverAngular

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The open annuli cover every positive radius. One full-measure
set works for all three receiver levels, including repeated letters. -/
theorem g1_rungTwo_upper_bottom (k : ℕ) {r s : ℝ} (hr : 0 < r)
    (a : Fin (2*k+1)) (κ : ℝ) (H : ℕ → List (Fin 3) → Phys × Phys → K)
    (base : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      (∀ᵐ x ∂(volume : Measure Phys).restrict (g1RungTwoAnnulus t),
        IsHilbertSobolevJetOn (ball 0 s) 2 (fun v y => H 0 v (x,y))) ∧
      ∀ v : List (Fin 3), v.length ≤ 2 → MemLp (H 0 v) 2
        (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s))) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 (r/4)),
      IsHilbertSobolevJetOn (ball 0 s) 2 (fun v y =>
        g1LogLiftTower k a κ (fun _ => 1) 1 (fun i x => H i v (x,y)) 0 (Real.log ‖X‖)) := by
  let P (u : ℝ) := IsHilbertSobolevJetOn (ball 0 s) 2 (fun v y =>
    g1LogLiftTower k a κ (fun _ => 1) 1 (fun i x => H i v (x,y)) 0 (Real.log u))
  have shell (t : ℝ) (ht : 0 < t) (htr : t ≤ r/2) :
      ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0), t/2 < u → u < 2*t → P u := by
    obtain ⟨hy,hm⟩ := base t ht htr
    have hO : IsOpen (g1RungTwoAnnulus t) :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have polar := ae_sphere_of_ae ((ae_restrict_iff' hO.measurableSet).mp hy)
    have mass (v : {v : List (Fin 3) // v.length ≤ 2}) :=
      (ae_restrict_iff' measurableSet_Ioo).mp
        (g1_ae_polar_prod_memLp_shell measurableSet_ball ht (hm v.val v.property))
    filter_upwards [polar,ae_restrict_of_ae (ae_all_iff.mpr mass),ae_restrict_mem measurableSet_Ioi]
      with u hu hmu hu0 hlo hhi
    have jet := G2Top.receiver_test_sphere (s := s) ⟨k,a⟩
      (fun v z => H 0 v (u • (z.1 : Phys),z.2)) (fun v hv => hmu ⟨v,hv⟩ ⟨hlo,hhi⟩)
      (hu.mono fun θ hθ => hθ (by
        change t/2 < ‖u • (θ : Phys)‖ ∧ ‖u • (θ : Phys)‖ < 2*t
        rw [norm_smul,Real.norm_of_nonneg (le_of_lt (show 0 < u from hu0)),
          norm_eq_of_mem_sphere θ,mul_one]
        exact ⟨hlo,hhi⟩))
    simpa [P,g1LogLiftTower,Real.exp_log (show 0 < u from hu0),angCoeff] using
      G2Top.scale_receiver_jet jet (g1LogScalar k κ (fun _ => 1) 1 (Real.log u))
  have hall : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0), u < r → P u := by
    have hmesh := ae_all_iff.mpr fun m =>
      shell _ (g2_top_legal_scale hr m).1 (g2_top_legal_scale hr m).2
    filter_upwards [hmesh,ae_restrict_mem measurableSet_Ioi] with u hu hu0 hur
    obtain ⟨m,_,_,hlo,hhi,_⟩ := g2_top_shell_selector (show 0 < u from hu0) hur
    exact hu m hlo hhi
  filter_upwards [ae_restrict_of_ae (ae_norm_of_ae (volume : Measure (PartialWaveSpace k))
    (P := fun u => u < r → P u) hall),ae_restrict_mem measurableSet_ball] with X hx hX
  exact hx (by linarith only [mem_ball_zero_iff.mp hX,hr])

/-- Compact containment gives every required shell from one countable
family of L² slices. No intersection over arbitrary real scales is used. -/
private theorem g1_inner_mem {r : ℝ} (hr : 0 < r) {f : Phys → K}
    (hm : ∀ m, MemLp f 2 (volume.restrict (g1RungTwoAnnulus (dyadicShellRadius (r/2) m))))
    (t : ℝ) (ht : 0 < t) (htr : t ≤ (2*(r/4))/2) :
    MemLp f 2 (volume.restrict (g1RungTwoAnnulus t)) := by
  let O := fun m => g1RungTwoAnnulus (dyadicShellRadius (r/2) m)
  let D := ball (0 : Phys) r \ {0}
  have ho (m) : IsOpen (O m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have cover : D ⊆ ⋃ m, O m := by
    intro x hx
    have hn : x ≠ 0 := fun e => hx.2 (by simp [e])
    obtain ⟨m,_,_,lo,hi,_⟩ := g2_top_shell_selector (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hx.1)
    exact mem_iUnion.mpr ⟨m,lo,hi⟩
  have hloc : LocallyIntegrableOn (fun x => ‖f x‖^2) D volume :=
    g1_locallyIntegrableOn_cover ho cover fun m =>
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hm m).integrable_norm_pow two_ne_zero).locallyIntegrable
  have compact : IsCompact (g1ClosedShell t : Set Phys) := by
    have hc : IsClosed (g1ClosedShell t : Set Phys) :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : Phys) (2*t)).of_isClosed_subset hc
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have sub : (g1ClosedShell t : Set Phys) ⊆ D := by
    intro x hx
    have hx0 := (half_pos ht).trans_le hx.1
    exact ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt (by linarith only [hr,htr])),
      fun he => (norm_pos_iff.mp hx0) he⟩
  have inside : g1RungTwoAnnulus t ⊆ g1ClosedShell t := fun _ h => ⟨h.1.le,h.2.le⟩
  have hf : AEStronglyMeasurable f (volume.restrict (g1RungTwoAnnulus t)) :=
    (aestronglyMeasurable_iUnion_iff.mpr (fun m => (hm m).aestronglyMeasurable)).mono_measure
      (Measure.restrict_mono_set _ (inside.trans (sub.trans cover)))
  exact (memLp_two_iff_integrable_sq_norm hf).mpr
    ((hloc.integrableOn_compact_subset sub compact).mono_set inside)

/-- These are precisely the two marginal inputs to signed assembly on
the upper side. The physical hypotheses are the last conjunct returned
by g1_rungTwo_upper_of_2B. The output still uses its literal H. -/
theorem g1_rungTwo_upper_log [TopologicalSpace.SeparableSpace K]
    (k : ℕ) {r s : ℝ} (hr : 0 < r) (a : Fin (2*k+1)) (κ : ℝ)
    (H : ℕ → List (Fin 3) → Phys × Phys → K)
    (physical : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      let O := g1RungTwoAnnulus t
      let Y := ball (0 : Phys) s
      let μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y)
      (∀ᵐ x ∂(volume : Measure Phys).restrict O,
        IsHilbertSobolevJetOn Y 2 (fun v y => H 0 v (x,y))) ∧
      ∀ v : List (Fin 3), v.length ≤ 2 → ∀ i < k+1,
        MemLp (H i v) 2 μ ∧ MemLp (H (i+1) v) 2 μ ∧
        ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
          ConormalGenerator.dilation.WeakDerivativeOn O
            (fun x => H i v (x,y)) (fun x => H (i+1) v (x,y))) :
    let V := fun i v x y => g1LogLiftTower k a κ (fun _ => 1) 1 (fun q z => H q v (z,y)) i x
    let I := Iio (Real.log (2*(r/4)))
    (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 (r/4)),
      IsHilbertSobolevJetOn (ball 0 s) 2 (fun v => V 0 v (Real.log ‖X‖))) ∧
    ∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
      (∀ i ≤ k+1, LocallyIntegrableOn (fun x => V i v x y) I) ∧
      ∀ i < k+1, HasLogShellDerivativeOn I (fun x => V i v x y) (fun x => V (i+1) v x y) := by
  intro V I
  refine ⟨g1_rungTwo_upper_bottom k hr a κ H ?_,?_⟩
  · intro t ht htr
    have p := physical t ht htr
    exact ⟨p.1,fun v hv => (p.2 v hv 0 (Nat.succ_pos _)).1⟩
  intro v hv
  let R := 2*(r/4)
  have hR : 0 < R := by unfold R; positivity
  let O := fun m => g1RungTwoAnnulus (dyadicShellRadius (r/2) m)
  let D := ball (0 : Phys) R \ {0}
  have ho (m) : IsOpen (O m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have cover : D ⊆ ⋃ m, O m := by
    intro x hx
    have hn : x ≠ 0 := fun e => hx.2 (by simp [e])
    have hxr : ‖x‖ < r := (mem_ball_zero_iff.mp hx.1).trans
      (show R < r by unfold R; linarith only [hr])
    obtain ⟨m,_,_,lo,hi,_⟩ := g2_top_shell_selector (norm_pos_iff.mpr hn) hxr
    exact mem_iUnion.mpr ⟨m,lo,hi⟩
  have steps (m : ℕ) (i : ℕ) (hi : i < k+1) :=
    (physical _ (g2_top_legal_scale hr m).1 (g2_top_legal_scale hr m).2).2 v hv i hi
  have pairs (m : ℕ) (i : Fin (k+1)) :
      ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
        MemLp (fun x => H i.val v (x,y)) 2 (volume.restrict (O m)) ∧
        MemLp (fun x => H (i.val+1) v (x,y)) 2 (volume.restrict (O m)) ∧
        ConormalGenerator.dilation.WeakDerivativeOn (O m)
          (fun x => H i.val v (x,y)) (fun x => H (i.val+1) v (x,y)) := by
    obtain ⟨hm,hn,hw⟩ := steps m i.val i.isLt
    exact (g1_T2_slice_memLp_local _ _ _ hm).and ((g1_T2_slice_memLp_local _ _ _ hn).and hw)
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (pairs m)] with y hy
  let u := fun i x => H i v (x,y)
  have mem (i : ℕ) (hi : i ≤ k+1) (m : ℕ) : MemLp (u i) 2 (volume.restrict (O m)) := by
    cases i with
    | zero => exact (hy m ⟨0,Nat.succ_pos _⟩).1
    | succ i => exact (hy m ⟨i,hi⟩).2.1
  have loc (i : ℕ) (hi : i ≤ k+1) (m : ℕ) : LocallyIntegrableOn (u i) (O m) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((mem i hi m).locallyIntegrable (by norm_num))
  have proj (i : ℕ) (hi : i ≤ k+1) :
      LocallyIntegrableOn (fun x => angCoeff ⟨k,a⟩ (u i) (Real.exp x)) I :=
    g2_top_ang_loc hR ⟨k,a⟩ (u i) (g1_inner_mem hr (mem i hi))
  constructor
  · intro j hj
    have smooth : ContDiff ℝ ∞ (g1LogScalar k κ (fun _ => 1) 1) :=
      (((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul Real.contDiff_exp))).neg.mul
        contDiff_const).mul ((Real.contDiff_exp.inv (fun x => Real.exp_ne_zero x)).pow k))
    have hd (d : ℕ) : ContDiff ℝ ∞ (iteratedDeriv d (g1LogScalar k κ (fun _ => 1) 1)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv _ smooth
    exact ShellRates.locInt_sum isOpen_Iio (Finset.range (j+1))
      (fun i x => (j.choose i : ℝ) * iteratedDeriv (j-i) (g1LogScalar k κ (fun _ => 1) 1) x)
      (fun i x => angCoeff ⟨k,a⟩ (u i) (Real.exp x))
      (fun i _ => continuous_const.mul (hd _).continuous)
      (fun i hi => proj i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))
  · refine g1_log_lift_tower_holds k (k+1) a κ R hR (fun _ => 1) contDiff_const 1 u
      (fun i hi => g1_locallyIntegrableOn_cover ho cover (loc i hi)) proj ?_
    intro i hi
    exact g1_dilation_of_open_cover ho cover (loc i hi.le) (loc (i+1) hi)
      (fun m => (hy m ⟨i,hi⟩).2.2)

end ThermalCrystals.Ground
