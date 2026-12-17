import ThermalCrystals.QuotientLevelEnergyScale
import ThermalCrystals.QuotientBallRestriction
import ThermalCrystals.InteriorOscillation

/-! Physical coefficient freezing and normalized data for the gradient comparison
on concentric subballs of an energy-radius ball. All ball norms use Lebesgue volume. -/
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal
namespace ThermalCrystals.Interior
open CoulombSystems ThermalCrystals.Quotient QuotientRegularity

/-- The torus projection contracts reduced coordinate distances, with the physical
coordinate change contributing the absolute-entry sum of the inverse primitive matrix. -/
theorem liftId_dist (L : Lattice) (x y : Phys) :
    dist (L.lift (id : Cell → Cell) x) (L.lift id y) ≤ invCoordLip L * dist x y := by
  apply (dist_pi_le_iff (mul_nonneg (invCoordLip_nonneg L) dist_nonneg)).mpr
  intro i
  change dist ((toCoord L x i : ℝ) : UnitAddCircle) ((toCoord L y i : ℝ) : UnitAddCircle) ≤ _
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ))).trans
    (abs_toCoord_sub_le L x y i)

/-- A reduced-cell Hölder representative of g² gives a positive frozen value at every
physical center and the stated oscillation for the actual a.e. coefficient. -/
theorem freeze_ground_square (L : Lattice) {g a : Cell → ℝ} {d H α : ℝ}
    (hα : 0 < α) (hH : 0 ≤ H) (hrep : a =ᵐ[μcell] fun t => g t^2)
    (hd : ∀ᵐ t ∂μcell, d ≤ g t^2) (hhold : ∀ x y, |a x-a y| ≤ H*dist x y^α)
    (c : Phys) :
    d ≤ L.lift a c ∧ ∀ r : ℝ, ∀ᵐ x ∂volume.restrict (ball c r),
      |L.lift a c - L.lift (fun t => g t^2) x| ≤ (H*(invCoordLip L)^α)*r^α := by
  have hcont : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Continuous (fun y : Cell => H*dist y x^α) :=
      continuous_const.mul ((Real.continuous_rpow_const hα.le).comp (continuous_id.dist continuous_const))
    apply squeeze_zero (fun y => dist_nonneg) (fun y => hhold y x)
    simpa [Real.zero_rpow hα.ne'] using ht.tendsto x
  have : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  have hfloor := (hrep.and hd).mono fun t hx => hx.2.trans_eq hx.1.symm
  have hall (t : Cell) : d ≤ a t :=
    (isClosed_le continuous_const hcont).closure_subset
      ((μcell.dense_of_ae hfloor).closure_eq ▸ Set.mem_univ t)
  refine ⟨hall _,fun r => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (ae_lift_eq_of_ae L hrep)] with x hx he
  rw [← he]
  have hx' : dist c x ≤ r := (dist_comm c x ▸ (mem_ball.mp hx)).le
  calc
    _ ≤ H*dist (L.lift id c) (L.lift id x)^α := hhold _ _
    _ ≤ H*(invCoordLip L*r)^α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg ((liftId_dist L c x).trans (mul_le_mul_of_nonneg_left hx' (invCoordLip_nonneg L))) hα.le) hH
    _ = _ := by rw [Real.mul_rpow (invCoordLip_nonneg L) (dist_nonneg.trans hx')]; ring

private theorem lpNorm_two_eq_sqrt {E : Type*} [NormedAddCommGroup E] {μ : Measure Phys}
    {f : Phys → E} (hf : MemLp f 2 μ) : lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  rw [← toReal_eLpNorm,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => sq_nonneg _) _),
    Real.sqrt_eq_rpow]

theorem lpNorm_source_le {c : Phys} {r K : ℝ} {f : Phys → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball c r))) (hK : 0 ≤ K)
    (hb : ∀ᵐ x ∂volume.restrict (ball c r), |f x| ≤ K) :
    lpNorm f 2 (volume.restrict (ball c r)) ≤ K*Real.sqrt (volume.real (ball c r)) := by
  rw [lpNorm_two_eq_sqrt hf]
  have : IsFiniteMeasure (volume.restrict (ball c r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : (∫ x in ball c r, ‖f x‖^2) ≤ ∫ _ in ball c r, K^2 := by
    apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (integrable_const _)
    exact hb.mono fun x hx => pow_le_pow_left₀ (abs_nonneg (f x)) hx _
  rw [setIntegral_const,smul_eq_mul] at hi
  have hh := Real.sqrt_le_sqrt hi
  rw [Real.sqrt_mul measureReal_nonneg,Real.sqrt_sq hK] at hh
  exact hh.trans_eq (mul_comm ..)

/-- Square of the initial gradient root-mean-square bound at half the cutoff radius. -/
def initialGradientSquare (r ell Λ K M : ℝ) : ℝ :=
  8/ell * (4*cutoffGradientConst^2*Λ*(2*M+1)^2/r^2 + 2*K*(2*M+1))

theorem initial_gradient_energy {c : Phys} {r ell Λ K M : ℝ} {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : ∀ i, HasWeakPartialOn U (D i) (ball c (2*r)) i) (hE : BallLevelEnergy c (2*r) U D ell Λ K)
    (hb : ∀ᵐ x ∂volume.restrict (ball c (2*r)), |U x| ≤ M) :
    (∫ x in ball c r, ‖derivativeField D x‖^2) ≤ volume.real (ball c r)*initialGradientSquare r ell Λ K M := by
  let k := -M-1
  have H := ballLevelEnergy_double hr hell hΛ hK (by dsimp [k]; linarith : k≤M) h hE
    (hb.mono fun x hx => (le_abs_self _).trans hx)
  have hb' := (ae_restrict_iff' measurableSet_ball).mp hb
  have hi : (∫ x in ball c r ∩ {x | k<U x}, ‖derivativeField D x‖^2) =
      ∫ x in ball c r, ‖derivativeField D x‖^2 := by
    apply setIntegral_congr_set
    filter_upwards [hb'] with x hx
    by_cases hxr : x ∈ ball c r
    · have hl := (abs_le.mp (hx (ball_subset_ball (by linarith : r ≤ 2*r) hxr))).1
      simp [hxr,show k<U x by dsimp [k]; linarith]
    · simp [hxr]
  rw [hi,physical_ball_volume c (by positivity)] at H
  rw [physical_ball_volume c hr.le]
  refine H.trans_eq ?_
  unfold initialGradientSquare k
  ring

structure GradientBallData (c : Phys) (R : ℝ) (U : Phys → ℝ) (D : Fin 3 → Phys → ℝ)
    (A F : Phys → ℝ) (a ell H α K E : ℝ) : Prop where
  floor : ell ≤ a
  initial : lpNorm (derivativeField D) 2 (volume.restrict (ball c R)) ≤ E*Real.sqrt (volume.real (ball c R))
  subball : ∀ r : ℝ, 0 < r → r ≤ R →
    (∀ i, HasWeakPartialOn U (D i) (ball c r) i) ∧ MemLp A ∞ (volume.restrict (ball c r)) ∧
    MemLp F 2 (volume.restrict (ball c r)) ∧
    (∀ᵐ x ∂volume.restrict (ball c r), |a-A x| ≤ H*r^α) ∧ WeakBallEquation c r A F D ∧
    lpNorm F 2 (volume.restrict (ball c r)) ≤ K*Real.sqrt (volume.real (ball c r))

theorem gradient_ball_data {L : Lattice} {g a : Cell → ℝ} {c : Phys} {r ell Λ K M H α : ℝ}
    {U F : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hα : 0 < α) (hH : 0 ≤ H) (hrep : a =ᵐ[μcell] fun t => g t^2)
    (hd : ∀ᵐ t ∂μcell, ell ≤ g t^2) (hhold : ∀ x y, |a x-a y| ≤ H*dist x y^α)
    (h : ∀ i, HasWeakPartialOn U (D i) (ball c (2*r)) i) (hE : BallLevelEnergy c (2*r) U D ell Λ K)
    (hb : ∀ᵐ x ∂volume.restrict (ball c (2*r)), |U x| ≤ M)
    (hA : MemLp (L.lift (fun t => g t^2)) ∞ (volume.restrict (ball c (2*r))))
    (hF : MemLp F 2 (volume.restrict (ball c (2*r))))
    (hFb : ∀ᵐ x ∂volume.restrict (ball c (2*r)), |F x| ≤ K)
    (hw : WeakBallEquation c (2*r) (L.lift (fun t => g t^2)) F D) :
    GradientBallData c r U D (L.lift (fun t => g t^2)) F (L.lift a c) ell (H*(invCoordLip L)^α) α K
      (Real.sqrt (initialGradientSquare r ell Λ K M)) := by
  obtain ⟨hf,hosc⟩ := freeze_ground_square L hα hH hrep hd hhold c
  have sub (t : ℝ) (ht : t≤r) : ball c t ⊆ ball c (2*r) := ball_subset_ball (by linarith)
  refine ⟨hf,?_,?_⟩
  · have hm : MemLp (derivativeField D) 2 (volume.restrict (ball c r)) := by
      let μ := volume.restrict (ball c r)
      have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      apply memLp_finsetSum (s := Finset.univ)
      intro i _
      exact ((weak_partial_restrict (h i) (sub r le_rfl)).2.1).smul
        (memLp_const (p := ∞) (μ := μ) (EuclideanSpace.single i (1:ℝ)))
    rw [lpNorm_two_eq_sqrt hm]
    have hh := Real.sqrt_le_sqrt (initial_gradient_energy hr hell hΛ hK hM h hE hb)
    rw [Real.sqrt_mul measureReal_nonneg] at hh
    exact hh.trans_eq (mul_comm ..)
  · intro t _ ht
    have hs := sub t ht
    have hμ := Measure.restrict_mono_set volume hs
    refine ⟨fun i => weak_partial_restrict (h i) hs,hA.mono_measure hμ,hF.mono_measure hμ,
      hosc t,fun η hη => hw η (testFns_mono hs hη),lpNorm_source_le (hF.mono_measure hμ) hK ?_⟩
    exact ae_mono hμ hFb

end ThermalCrystals.Interior
