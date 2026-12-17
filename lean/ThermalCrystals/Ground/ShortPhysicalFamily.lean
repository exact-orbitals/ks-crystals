import ThermalCrystals.Ground.ShortScalarFamily
import ThermalCrystals.Ground.ShortScalarJet

/-! Test the masked harmonic columns on one common physical subsequence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin
namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- Different degrees, harmonic indices and test bounds are allowed.
Every extracted representative reads its own physical column at the same index. -/
theorem physical_family {s L ρ : ℝ} {φ : ℕ → ℕ}
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    {ι : Type} [Finite ι] {e : ι → ℕ} (he : ∀ t, e t ≤ T.q)
    (f : ∀ t, ℕ → Chart (e t) → ℂ)
    (rad : ∀ t n, TagRadialOn (f t n) (ball 0 L))
    (repr : ∀ t, ∃ b : Fin (2*e t+1), ∃ U : ℝ, ∀ᶠ n in atTop,
      ∃ x : T.TestColumn (φ n), ‖x‖ ≤ U ∧ ∀ z, f t n z =
        inner ℂ x ((T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (2*s)
          ((T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R (e t) b ‖z.1‖ z.2))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ v : ∀ t, Row (e t) L,
      ∀ t n, (v t).u n =ᵐ[volume.restrict (ball 0 L)] f t (ν n) := by
  refine scalar_family (e := e) hL f rad ?_
  intro t
  obtain ⟨b,U,rep⟩ := repr t
  obtain ⟨N,energy⟩ := T.physical_energy (b := b) (U := U) (he t) fit low hs hL lift (f t)
    (rep.mono fun _ ⟨x,hx,eq⟩ => ⟨x,hx,Eventually.of_forall eq⟩)
  exact ⟨N,fun ν hν late => (energy ν hν late).tested⟩

end CFinalGDRetained
end ThermalCrystals.Ground
