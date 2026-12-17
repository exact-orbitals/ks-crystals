import ThermalCrystals.Ground.G1LogLift
import ThermalCrystals.Ground.G2TopShellSelector
import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar

/-! # Read the signed base without a common choice of angular representatives -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground

/-- Extend one shell by zero before the polar pullback. The countable
cover gives genuine joint almost-everywhere sphere integrability. -/
theorem g1_rungTwo_joint_spheres {K : Type} [NormedAddCommGroup K] (k : ℕ)
    {r s : ℝ} (hr : 0 < r) (F : Phys × Phys → K)
    (hf : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      MemLp F 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s))) :
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → 0 < ‖z.1‖ ∧
      Integrable (fun ω : sphere (0 : Phys) 1 => F (‖z.1‖ • (ω : Phys),z.2)) sphMeasure := by
  let U := fun m => g1RungTwoAnnulus (dyadicShellRadius (r/2) m) ×ˢ ball (0 : Phys) s
  let V := fun m => (U m).indicator F
  have good (m : ℕ) : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
      z ∈ ball 0 (max r s) →
      Integrable (fun ω : sphere (0 : Phys) 1 => V m (‖z.1‖ • (ω : Phys),z.2)) sphMeasure := by
    have hO : IsOpen (g1RungTwoAnnulus (dyadicShellRadius (r/2) m)) :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hm : MeasurableSet (U m) := hO.measurableSet.prod measurableSet_ball
    have hV : MemLp (V m) 2 volume := by
      refine (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr
        (hf _ (dyadicShellRadius_pos (half_pos hr) m) ?_)
      change r/2 * (1/2 : ℝ)^m ≤ r/2
      exact mul_le_of_le_one_right (half_pos hr).le (pow_le_one₀ (by norm_num) (by norm_num))
    have hi : IntegrableOn (V m) (ball 0 (max r s)) volume :=
      ((hV.locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    exact (ae_restrict_iff' measurableSet_ball).mp
      (AxisBootstrap.ae_integrable_sphereSlice (d := k) hi)
  have pos : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), 0 < ‖z.1‖ := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae
      (((volume : Measure (PartialWaveSpace k)).ae_ne 0).mono fun _ hx => norm_pos_iff.mpr hx)
  filter_upwards [ae_all_iff.mpr good,pos] with z hz hp hx hy
  have hb : z ∈ ball 0 (max r s) := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
    exact ⟨(mem_ball_zero_iff.mp hx).trans_le (le_max_left _ _),
      (mem_ball_zero_iff.mp hy).trans_le (le_max_right _ _)⟩
  obtain ⟨m,_,_,_,_,sphere⟩ := g2_top_shell_selector hp (mem_ball_zero_iff.mp hx)
  exact ⟨hp,(hz m hb).congr (.of_forall fun ω =>
    indicator_of_mem (show (‖z.1‖ • (ω : Phys),z.2) ∈ U m from ⟨sphere ω,hy⟩) F)⟩

/-- T is the paid split and L its lower sum. Physical agreement with
the upper row need only hold almost everywhere before projection.
The last two guards of g1_rungTwo_guarded_source then follow from the
lower producer's own signed base and sphere integrability. -/
theorem g1_rungTwo_paid_base {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (k : ℕ) (a : Fin (2*k+1)) (κ : ℝ) {r s : ℝ} (hr : 0 < r)
    (H : ℕ → Phys × Phys → K) (T L : Phys × Phys → K) (W : ℝ → Phys → K)
    (mass : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      MemLp (H 0) 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (raw : ∀ᵐ z ∂(volume : Measure (Phys × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → T z = H 0 z + L z)
    (lower : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s →
      Integrable (fun ω : sphere (0 : Phys) 1 => Yk ⟨k,a⟩ ω • L (‖z.1‖ • (ω : Phys),z.2)) sphMeasure ∧
      W (Real.log ‖z.1‖) z.2 = g1CutoffLift k a κ (fun _ => 1) (fun _ => 1) L z) :
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → 0 < ‖z.1‖ ∧
      Integrable (fun ω : sphere (0 : Phys) 1 => Yk ⟨k,a⟩ ω • T (‖z.1‖ • (ω : Phys),z.2)) sphMeasure ∧
      g1LogLiftTower k a κ (fun _ => 1) 1 (fun i x => H i (x,z.2)) 0 (Real.log ‖z.1‖) +
        W (Real.log ‖z.1‖) z.2 = g1CutoffLift k a κ (fun _ => 1) (fun _ => 1) T z := by
  have ha := Measure.ae_ae_of_ae_prod ((AxisBootstrap.quasiMeasurePreserving_sphereMap (d := k)).ae raw)
  filter_upwards [g1_rungTwo_joint_spheres k hr (H 0) mass,ha,lower] with z hz he hw hx hy
  obtain ⟨hp,hH⟩ := hz hx hy
  obtain ⟨hL,hW⟩ := hw hx hy
  let f (F : Phys × Phys → K) (ω : sphere (0 : Phys) 1) := Yk ⟨k,a⟩ ω • F (‖z.1‖ • (ω : Phys),z.2)
  have hU : Integrable (f (H 0)) sphMeasure := integrable_Yk_smul ⟨k,a⟩ hH
  have eq : f T =ᵐ[sphMeasure] f (H 0) + f L := by
    filter_upwards [he] with ω hω
    have hm : ‖z.1‖ • (ω : Phys) ∈ ball (0 : Phys) r := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
        norm_eq_of_mem_sphere ω,mul_one]
      exact mem_ball_zero_iff.mp hx
    have e : T (‖z.1‖ • (ω : Phys),z.2) =
        H 0 (‖z.1‖ • (ω : Phys),z.2) + L (‖z.1‖ • (ω : Phys),z.2) := hω hm hy
    simp only [f,Pi.add_apply,e,smul_add]
  refine ⟨hp,(hU.add hL).congr eq.symm,?_⟩
  have add : angCoeff ⟨k,a⟩ (fun x => T (x,z.2)) ‖z.1‖ =
      angCoeff ⟨k,a⟩ (fun x => H 0 (x,z.2)) ‖z.1‖ + angCoeff ⟨k,a⟩ (fun x => L (x,z.2)) ‖z.1‖ :=
    (integral_congr_ae eq).trans (integral_add hU (show Integrable (f L) sphMeasure from hL))
  have h0 : g1LogLiftTower k a κ (fun _ => 1) 1 (fun i x => H i (x,z.2)) 0 (Real.log ‖z.1‖) =
      g1CutoffLift k a κ (fun _ => 1) (fun _ => 1) (H 0) z :=
    g1LogLiftTower_zero k a κ (fun _ => 1) (fun _ => 1) H z hp
  rw [h0,hW]
  simp only [g1CutoffLift,add,smul_add]

end ThermalCrystals.Ground
