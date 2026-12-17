import ThermalCrystals.Ground.ShortPhysicalFamily
import ThermalCrystals.Ground.ShortModeBound
import ThermalCrystals.Ground.ShortOneRead
import ThermalCrystals.Ground.PhysicalClasses

/-! Transfer the limit of one low physical harmonic to the retained chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin
open private JOrigin.transfer_gain from ThermalCrystals.Ground.PhysicalClasses
open private scalar_lift_read from ThermalCrystals.Ground.ShortOneRead

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- A bounded masked test of a low harmonic admits a centred limit on the
retained chart. The finite representatives are transferred before taking limits. -/
theorem low_harmonic (target : ℕ) {s L ρ U : ℝ} {φ : ℕ → ℕ} {X : ∀ n, T.TestColumn (φ n)} {e : ℕ}
    (he : e ≤ T.q) (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (fixed : ∀ᶠ n in atTop, T.axisTest s U (φ n) (X n)) (i : Fin (2*e+1)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ g : Chart target → ℂ,
      ContinuousOn g (ball 0 L) ∧ CentredGain g ∧
      ∀ᵐ z ∂volume.restrict (ball (0 : Chart target) L),
        Tendsto (fun n => inner ℂ (X (θ n))
          ((T.seq.ensemble (φ (θ n))).twoHoleHarmonicCoeff (T.two (φ (θ n))) c R e i ‖z.1‖ z.2))
          atTop (𝓝 (g z)) := by
  let V (n : ℕ) (r : ℝ) (y : Phys) :=
    (T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R e i r y
  let f := fun (_ : Unit) (n : ℕ) (z : Chart e) => inner ℂ (X n) (V n ‖z.1‖ z.2)
  have rad (t : Unit) (n : ℕ) : TagRadialOn (f t n) (ball 0 L) := by
    intro x x' y _ h
    exact congrArg (fun r => inner ℂ (X n) (V n r y)) h
  obtain ⟨ν,hν,row,rep⟩ := T.physical_family (e := fun _ : Unit => e)
    fit low hs hL lift (fun _ => he) f rad (by
      intro t
      refine ⟨i,U,?_⟩
      filter_upwards [fixed] with n hn
      exact ⟨X n,hn.1,fun z => (T.inner_mask hn (V n ‖z.1‖ z.2)).symm⟩)
  obtain ⟨χ,hχ,a,conv⟩ := JOrigin.common (e := fun _ : Unit => e) row strictMono_id
  have lim : (row ()).Limit χ (a ()) := conv ()
  refine ⟨ν ∘ χ,hν.comp hχ,radialTransfer e target (a ()),
    theoremJ_radialTransfer_continuousOn (lim.cont.mono ball_subset_closedBall),
    JOrigin.transfer_gain (lim.scalar hL hχ).gain,?_⟩
  have read (n : ℕ) := scalar_lift_read T target (j := φ (ν (χ n))) (d := e) (L := L)
    (u := (row ()).u (χ n))
    i (X (ν (χ n))) ⟨((row ()).equi.continuousOn (χ n)).mono ball_subset_closedBall,
      rep () (χ n)⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_all_iff.mpr read] with z hz h
  have mem : theoremJ_radialMap e target z ∈ closedBall (0 : Chart e) L := by
    rw [mem_closedBall_zero_iff,theoremJ_radialMap_norm]
    exact (mem_ball_zero_iff.mp hz).le
  exact (lim.point _ mem).congr' (Eventually.of_forall h)

end ThermalCrystals.Ground.CFinalGDRetained
