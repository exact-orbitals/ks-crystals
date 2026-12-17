import ThermalCrystals.Ground.ColdRootForm
import ThermalCrystals.Ground.ColdPhysicalLaw
import ThermalCrystals.Ground.ColdPhysicalYRows

/-! # Physical Y energy rows at every harmonic degree

The input window fixes both final cutoffs. A temporary Y cutoff inside
the root equation's ball gives room for the difference estimate. Only
the original window remains in the graph values passed to the X gain.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport LiftRegularity GroundCell ShellRates
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal GraphTransport.graphInner

theorem padInside {n : ℕ} {L : ℝ} (hL : 0 < L) (η : Cutoff n)
    (inside : tsupport (⇑η) ⊆ ball 0 L) :
    ∃ (ξ : Cutoff n) (r : ℝ), tsupport (⇑ξ) ⊆ ball 0 L ∧
      tsupport (⇑η) ⊆ ball 0 r ∧ ∀ y ∈ ball (0 : Space n) r, ξ y = 1 := by
  obtain ⟨d, hd, sub⟩ := exists_lt_subset_ball (isClosed_tsupport _) inside
  let r := max d (L/2)
  have hr : 0 < r := lt_max_of_lt_right (half_pos hL)
  obtain ⟨s, hs, sl⟩ := exists_between (show r < L from max_lt hd (half_lt_self hL))
  let ξ : Cutoff n := ⟨radialCutoff hr hs, radialCutoff_contDiff hr hs,
    radialCutoff_hasCompactSupport hr hs, fun _ _ => trivial⟩
  exact ⟨ξ, r, (radialCutoff_tsupport (n := n) hr hs).trans (closedBall_subset_ball sl),
    sub.trans (ball_subset_ball (le_max_left _ _)),
    fun _ hy => radialCutoff_eq_one hr hs (mem_ball_zero_iff.mp hy).le⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q*l^3} {c R : Phys} {δ L C a D : ℝ} {B : ℕ → ℝ}
local notation "S₀" => Λ.supercell l hl
local notation "N₀" => (M.q*l^3-2)
local notation "H₀" => ColumnSpace' S₀ N₀
variable {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {Q : RootExteriorForm E hN g c R δ C}

/-- Use the lifted X drift in dimension 2d+3. The interior Y cutoff
gives room to differentiate at every word of length at most two. -/
theorem physicalModeYRows (W : RootWindow E hN g c R δ L)
    (F : PhysicalSecondTagFields Q a D B) (la : L ≤ a) (hD : 1 ≤ D) (hB : ∀ j, 0 ≤ B j)
    {d : ℕ} {i : Fin (2*d+1)}
    {Y : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H₀}
    (ext : DegreeExternal E hN g c R δ L d i Y)
    (α : Cutoff (2*d+3)) (β : Cutoff 3) (χ : Cutoff (2*d+3)) (η : Cutoff 3)
    (hx : ∀ x ∈ ball (0 : PartialWaveSpace d) L, α x = 1)
    (hy : ∀ y ∈ ball (0 : Phys) L, β y = 1)
    (sx : tsupport (⇑χ) ⊆ ball 0 L) (sy : tsupport (⇑η) ⊆ ball 0 L)
    {f : PartialWaveSpace d × Phys → H₀} (mf : MemLp f 2 volume)
    (fine : f =ᵐ[volume.restrict (ball 0 L)]
      fun z => E.twoHolePhysicalSmoothMask c R (δ/2) (E.twoHoleLiftedMode hN c R
        (centreCharge M c) (centreCharge M R) d i z))
    (s : YSeed (Q.evaluation.restrictScalars ℝ) (topZeroBox α β f)) :
    YEnergyRows (Q.evaluation.restrictScalars ℝ)
      (physicalMask E c R δ) χ η s := by
  let I := Q.evaluation.restrictScalars ℝ
  let κ := twoHoleKappa (centreCharge M c) d
  have hm : 2 < 2*d+3 := by omega
  obtain ⟨ξ, r, sub, inside, flat⟩ := padInside W.radius η sy
  obtain ⟨A, cmp⟩ := physicalMaskGate Q
  obtain ⟨dG, weak, base⟩ := physicalRootTensorWith W F la hD ext
    (m1XForce I hm κ) (xForce_read I hm κ) A cmp α β χ hx hy sx mf fine s
  exact physicalYRows F (W.radius.trans_le la) hD hB δ isOpen_ball (ball_subset_ball la)
    χ ξ η sub (O := ball 0 r) isOpen_ball inside flat A cmp s _ dG weak base

end ThermalCrystals.Ground.ColdGain
