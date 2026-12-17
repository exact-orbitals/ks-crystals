import ThermalCrystals.Ground.TwoHoleTailPhysicalPlateau
import ThermalCrystals.Ground.TwoHoleTailPhysicalRootRungs
import ThermalCrystals.Ground.TwoHoleTailPhysicalFixedRoot

/-! The first unused step of the fixed tower supplies the reverse row.
The next weighted rung is used only for payment. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

variable {F A K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : AngularChartDomain F A (Lp K 2 μ) 3}

def PhysicalReverseTest (s : ConormalInteriorStep G) (u : Lp F 2 μ) (T : F →L[ℂ] F) : Prop :=
  ∀ f (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s.U →
    tagFormRow G.kinetic s.Z s.fullForm.val u φ (T (s.J.full (s.J.full f))) = 0

theorem physical_reverse_on_outer (s t : ConormalInteriorStep G) (u : Lp F 2 μ)
    {J O : G.Mask} {U V : Set Phys} {χ ψ : ℝ → ℝ} {Z ζ C : ℝ} {act : Phys → A → A → ℂ}
    (inner : s.PhysicalReadout J U χ Z ζ C act) (outer : t.PhysicalReadout O V ψ Z ζ C act)
    (row : t.Row u) (inside : U ⊆ V) (T : F →L[ℂ] F)
    (fixed : ∀ f, O.full (T (J.full (J.full f))) = T (J.full (J.full f))) :
    s.PhysicalReverseTest u T := by
  have sub : s.U ⊆ t.U := by rw [inner.region, outer.region]; exact inside
  have agree (x : Phys) (hx : x ∈ s.U) : t.fullForm.val x = s.fullForm.val x := by
    apply fullForm_val_eq s t (outer.velocity.trans inner.velocity.symm)
      (outer.secondary.trans inner.secondary.symm) (outer.shift.trans inner.shift.symm)
    ext f h
    exact (outer.action x (sub hx) f h).trans (inner.action x hx f h).symm
  intro f φ hs hc hu
  have e := tagFormRow_congr_on (G := G) (inner.primary.trans outer.primary.symm)
    s.fullForm.val t.fullForm.val u (fun x hx => (agree x hx).symm) φ hu (T (s.J.full (s.J.full f)))
  refine e.trans (row_on_twice_fixed t u row _ ?_ φ hs hc (hu.trans sub))
  rw [outer.mask, inner.mask, fixed f, fixed f]

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep
open private keep_inner_of_core from ThermalCrystals.Ground.TwoHoleTailPhysicalFixedRoot

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)

local notation "L" => Λ.supercell l hl
local notation "Gₚ" => (conormalTransverseChart Q (conormalAlpha_pos hD) mY)
local notation "E" => (conormalEvaluation Q (2*D))

private theorem fixed_plateau_of_radial {h₀ : ℝ} (hh₀ : 0 < h₀) (hb : 0 < b)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) (j k : ℕ) (hj : j+1 ≤ top)
    (h : Phys) (hs : ‖h‖ < h₀) (y : Phys) (hy : rootRadialCut h₀ j (y + -h) ≠ 0) :
    conormalFixedYCut b k y = 1 := by
  have one : rootRadialCut h₀ (j+1) y = 1 := radial_pad_plateau hh₀ j h hs y hy
  have supp := physical_radial_root_support hh₀ room (j+1) hj
  have nz : rootRadialCut h₀ (j+1) y ≠ 0 := by rw [one]; exact one_ne_zero
  exact (conormalFixedYCut_spec hb k).2.2.2 y (supp (subset_tsupport _ nz))

theorem physical_reverse_rung (hw : 0 < width) (hb : 0 < b) (hr : 0 < r)
    {h₀ : ℝ} (hh₀ : 0 < h₀) {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (j k : ℕ) (hj : j+1 ≤ top) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (keep : ∀ q, twoHoleSmoothRep n X Y (2*(2*(2*width))) q * g q = g q)
    (η : Phys → ℝ) (h : Phys) (hs : ‖h‖ < h₀)
    (sm : ContDiff ℝ ∞ (fun y => η (y-h))) (cp : HasCompactSupport (fun y => η (y-h)))
    (off : ∀ y ∉ Y₀, η (y-h) = 0) (s t : ConormalInteriorStep Gₚ)
    {Z ζ : ℝ} {act : Phys → supported Q.Carrier mY → supported Q.Carrier mY → ℂ}
    (inner : s.PhysicalReadout (conormalGate Q (conormalAlpha_pos hD) mY d sg (rootRadialCut h₀ j)
      (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2) (ball 0 (r/8)) s.χ Z ζ C act)
    (outer : t.PhysicalReadout (conormalFixedGate Q hD mY hb k)
      (ball 0 (conormalFixedRadius r k)) (conormalFixedXCut r k) Z ζ C act)
    (u : (Gₚ).Column) (row : t.Row u) :
    PhysicalReverseTest (G := Gₚ)
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q.Carrier mY)) (K := ColumnSpace' L n) (embed E mY))
      s u (graphShift E mY _ sm cp off (-h)) := by
  have spec := conormalFixedYCut_spec hb k
  have smooth := radial_pad_smooth hh₀ j
  refine physical_reverse_on_outer (G := Gₚ)
    (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := ↥(supported Q.Carrier mY)) (K := ColumnSpace' L n) (embed E mY))
    s t u inner outer row (ball_subset_ball (conormalFixedRadius_lower hr k).le) _ ?_
  exact conormalGate_shift_fixed Q hD mY d sg
    (conormalFixedMaskFirst L n X Y width k) (conormalFixedMask_perm n X Y width k)
    (fun q => keep_inner_of_core (conormalFixedMask_core n X Y hw k q) (keep q))
    (rootRadialCut h₀ j) (conormalFixedYCut b k) smooth.1 smooth.2 spec.1 spec.2.1
    _ sm cp off (-h) (fixed_plateau_of_radial hh₀ hb room j k hj h hs)

end ThermalCrystals.Ground.GroundCell
