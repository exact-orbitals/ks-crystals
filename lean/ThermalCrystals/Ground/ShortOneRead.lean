import ThermalCrystals.Ground.ShortMeasured
import ThermalCrystals.Ground.ShortTaylorTest
import ThermalCrystals.Ground.ShortLiftRead
import ThermalCrystals.Ground.TheoremJRows34

/-! The first Taylor coefficient from the four measured degree q+1 profiles. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Scalar form of the radial transfer in `GroundCell.lift_read`. Continuity
gives radiality on the source ball before transferring the null set. -/
private theorem scalar_lift_read (target : ℕ) {j d : ℕ} {L : ℝ} {u : Chart d → ℂ}
    (i : Fin (2*d+1)) (ξ : T.TestColumn j)
    (rep : ContinuousOn u (ball 0 L) ∧ u =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble j).twoHoleTestedScalar (T.two j) c R d i ξ) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart target) L),
      radialTransfer d target u z = inner ℂ ξ
        ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R d i ‖z.1‖ z.2) := by
  classical
  let w := fun p : ℝ × Phys => inner ℂ ξ
    ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R d i p.1 p.2)
  have he : ∀ᵐ z ∂(volume : Measure (Chart d)),
      z ∈ ball (0 : Chart d) L → u z = w (‖z.1‖,z.2) :=
    (ae_restrict_iff' measurableSet_ball).mp rep.2
  have prod : ball (0 : Chart d) L =
      ball (0 : PartialWaveSpace d) L ×ˢ ball (0 : Phys) L :=
    (ball_prod_same _ _ _).symm
  have radial (z : Chart d) (hz : z ∈ ball (0 : Chart d) L) :
      u z = u (theoremJ_radialMap d d z) := by
    have hc := rep.1
    have ha := he
    rw [prod] at hc ha hz
    exact eq_of_norm_eq_of_ae_radial (m := 2*d+3) hc w ha hz
      (theoremJ_radialMap_fst_norm d d z).symm rfl
  let U := (ball (0 : Chart d) L).piecewise u (fun _ => 0)
  have hm : Measurable U :=
    rep.1.measurable_piecewise
      continuousOn_const measurableSet_ball
  let f := fun p : ℝ × Phys => U (p.1 • chartUnit d,p.2)
  have hf : StronglyMeasurable f :=
    (hm.comp ((measurable_fst.smul measurable_const).prodMk measurable_snd)).stronglyMeasurable
  have hw : StronglyMeasurable w := stronglyMeasurable_const.inner
    (stronglyMeasurable_harmonicCoeff_prod ⟨d,i⟩ d
      ((T.seq.ensemble j).twoHoleChartColumn_stronglyMeasurable (T.two j) c R))
  let A : Set (ℝ × Phys) := {p | L ≤ max p.1 ‖p.2‖} ∪ {p | f p = w p}
  have hA : MeasurableSet A := (measurableSet_le measurable_const
    ((continuous_fst.max continuous_snd.norm).measurable)).union (hf.measurableSet_eq_fun hw)
  have read (e : ℕ) (z : Chart e) (hz : z ∈ ball (0 : Chart e) L) :
      f (‖z.1‖,z.2) = radialTransfer d e u z := by
    have h : theoremJ_radialMap d e z ∈ ball (0 : Chart d) L := by
      rw [mem_ball_zero_iff,theoremJ_radialMap_norm]
      exact mem_ball_zero_iff.mp hz
    exact Set.piecewise_eq_of_mem (ball (0 : Chart d) L) u (fun _ => 0) h
  have ae : ∀ᵐ z ∂((volume : Measure (Dim (2*d+1))).prod (volume : Measure Phys)),
      (‖z.1‖,z.2) ∈ A := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [he] with z hz
    by_cases h : z ∈ ball (0 : Chart d) L
    · right
      have hr := radial z h
      exact (read d z h).trans (hr.symm.trans (hz h))
    · left
      rwa [mem_ball_zero_iff,Prod.norm_def,not_lt] at h
  have ha := ae_radial_transfer (volume : Measure (Dim (2*d+1)))
    (volume : Measure (Dim (2*target+1))) hA ae
  rw [← Measure.volume_eq_prod] at ha
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [ha] with z h hz
  rcases h with h|h
  · exact (not_lt_of_ge h (mem_ball_zero_iff.mp hz)).elim
  · exact (read target z hz).symm.trans h

/-- Read the spectator and selected-pair summands on a common conull set. -/
theorem one_read {green : T.TestGreen} {s L : ℝ} {j : ℕ} (ξ : T.TestColumn j)
    (u : Option (Fin 3) → Fin (2*(T.q+1)+1) → Chart (T.q+1) → ℂ)
    (act : ∀ i : Fin 3, ⇑(T.lowerTest green s j ξ 1 (fun _ => i)) =ᵐ[columnMeasure' S(j) N(j)]
      fun p => (T.lowerCoeff green j 1 (fun _ => i) p.2.2.2 : ℂ) * ξ p)
    (base : ∀ a, ContinuousOn (u none a) (ball 0 L) ∧
      u none a =ᵐ[volume.restrict (ball 0 L)]
        (T.seq.ensemble j).twoHoleTestedScalar (T.two j) c R (T.q+1) a ξ)
    (first : ∀ i a, ContinuousOn (u (some i) a) (ball 0 L) ∧
      u (some i) a =ᵐ[volume.restrict (ball 0 L)]
        (T.seq.ensemble j).twoHoleTestedScalar (T.two j) c R (T.q+1) a
          (T.lowerTest green s j ξ 1 (fun _ => i))) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L), ∀ (i : Fin 3) a,
      T.measuredModes green j ξ z 1 (fun _ => i) (T.q+1) a =
        radialTransfer (T.q+1) T.q (u (some i) a) z +
        (pairCoeff (S(j).lift (green j).value) (R-c) z.2 1 (fun _ => i) : ℂ) *
          radialTransfer (T.q+1) T.q (u none a) z := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => ?_
  filter_upwards [T.scalar_lift_read T.q a ξ (base a),
    T.scalar_lift_read T.q a (T.lowerTest green s j ξ 1 (fun _ => i)) (first i a)] with z hξ hi
  rw [hξ,hi,T.inner_lowerTest (act i)]
  simp only [measuredModes,Nat.one_ne_zero,ite_false,testedSymbol]

end ThermalCrystals.Ground.CFinalGDRetained
