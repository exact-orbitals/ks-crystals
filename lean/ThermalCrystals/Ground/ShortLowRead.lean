import ThermalCrystals.Ground.OriginPairLocal
import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.TheoremJRows34
import ThermalCrystals.Ground.TheoremJRadialTransfer
import ThermalCrystals.Ground.TheoremJBSourceModeRep

/-! Read the physical lower modes on the retained chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p

/-- Read each finite physical mode on the retained chart. -/
theorem read_low_eq {φ θ : ℕ → ℕ} {d : ℕ} {L : ℝ}
    {v : Row d L} (i : Fin (2*d+1)) (ξ : ∀ n, T.TestColumn (φ n))
    (rep : ∀ n, v.u (θ n) =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R d i (ξ n)) (n : ℕ) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      radialTransfer d T.q (v.u (θ n)) z = inner ℂ (ξ n)
        ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R d i ‖z.1‖ z.2) := by
  classical
  let w := fun p : ℝ × Phys => inner ℂ (ξ n)
    ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R d i p.1 p.2)
  let U := (ball (0 : Chart d) L).piecewise (v.u (θ n)) (fun _ => 0)
  have hm : Measurable U :=
    ((v.equi.continuousOn (θ n)).mono ball_subset_closedBall).measurable_piecewise
      continuousOn_const measurableSet_ball
  let f := fun p : ℝ × Phys => U (p.1 • chartUnit d,p.2)
  have hf : StronglyMeasurable f :=
    (hm.comp ((measurable_fst.smul measurable_const).prodMk measurable_snd)).stronglyMeasurable
  have hw : StronglyMeasurable w := stronglyMeasurable_const.inner
    (stronglyMeasurable_harmonicCoeff_prod ⟨d,i⟩ d
      ((T.seq.ensemble (φ n)).twoHoleChartColumn_stronglyMeasurable (T.two (φ n)) c R))
  let A : Set (ℝ × Phys) := {p | L ≤ max p.1 ‖p.2‖} ∪ {p | f p = w p}
  have hA : MeasurableSet A := (measurableSet_le measurable_const
    ((continuous_fst.max continuous_snd.norm).measurable)).union (hf.measurableSet_eq_fun hw)
  have read (e : ℕ) (z : Chart e) (hz : z ∈ ball (0 : Chart e) L) :
      f (‖z.1‖,z.2) = radialTransfer d e (v.u (θ n)) z := by
    have h : theoremJ_radialMap d e z ∈ ball (0 : Chart d) L := by
      rw [mem_ball_zero_iff,theoremJ_radialMap_norm]
      exact mem_ball_zero_iff.mp hz
    exact Set.piecewise_eq_of_mem (ball (0 : Chart d) L) (v.u (θ n)) (fun _ => 0) h
  have ae : ∀ᵐ z ∂((volume : Measure (Dim (2*d+1))).prod (volume : Measure Phys)),
      (‖z.1‖,z.2) ∈ A := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (rep n)] with z hz
    by_cases h : z ∈ ball (0 : Chart d) L
    · right
      have hr := v.radial (θ n) z.1 (‖z.1‖ • chartUnit d) z.2 h
        (theoremJ_radialMap_fst_norm d d z).symm
      exact (read d z h).trans (hr.symm.trans (hz h))
    · left
      rwa [mem_ball_zero_iff,Prod.norm_def,not_lt] at h
  have ha := ae_radial_transfer (volume : Measure (Dim (2*d+1)))
    (volume : Measure (Dim (2*T.q+1))) hA ae
  rw [← Measure.volume_eq_prod] at ha
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ha] with z h hz
  rcases h with h|h
  · exact (not_lt_of_ge h (mem_ball_zero_iff.mp hz)).elim
  · exact (read T.q z hz).symm.trans h

/-- Transfer all the finite identities to the common chart before taking
the limit at the corresponding radial point of the lower chart. -/
theorem read_low {φ θ : ℕ → ℕ} {d : ℕ} {L : ℝ} {a : Chart d → ℂ}
    {v : Row d L} (lim : v.Limit θ a) (i : Fin (2*d+1)) (ξ : ∀ n, T.TestColumn (φ n))
    (rep : ∀ n, v.u (θ n) =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ n)).twoHoleTestedScalar (T.two (φ n)) c R d i (ξ n)) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => inner ℂ (ξ n)
        ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R d i ‖z.1‖ z.2))
        atTop (𝓝 (radialTransfer d T.q a z)) := by
  have eq := T.read_low_eq (v := v) (θ := θ) i ξ rep
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_all_iff.mpr eq] with z hz h
  have mem : theoremJ_radialMap d T.q z ∈ closedBall (0 : Chart d) L := by
    rw [mem_closedBall_zero_iff,theoremJ_radialMap_norm]
    exact (mem_ball_zero_iff.mp hz).le
  exact (lim.point _ mem).congr' (Eventually.of_forall h)

end ThermalCrystals.Ground.CFinalGDRetained
