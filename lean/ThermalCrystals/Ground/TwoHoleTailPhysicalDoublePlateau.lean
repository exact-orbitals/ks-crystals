import ThermalCrystals.Ground.TwoHoleTailPhysicalReversePlateau
import ThermalCrystals.Ground.TwoHoleTailPhysicalReversePair

/-! The four zero tests of the finite second row use the same
original column and the first unused step of the fixed tower. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain ConormalInteriorStep

/-- Consume the product cutoff identity on an abstract carrier.
Only the shift by the sum needs this change of test operator. -/
private theorem reverse_tests_of_rung {F : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F]
    (P : (F →L[ℂ] F) → Prop) (S T : F →L[ℂ] F) {Y : Set Phys} (d : Phys)
    (R : ∀ ξ : Phys → ℝ, ContDiff ℝ ∞ (fun y => ξ (y-d)) →
      HasCompactSupport (fun y => ξ (y-d)) → (∀ y ∉ Y, ξ (y-d) = 0) → F →L[ℂ] F)
    (pair : ∃ (ξ : Phys → ℝ) (s : ContDiff ℝ ∞ (fun y => ξ (y-d)))
      (c : HasCompactSupport (fun y => ξ (y-d))) (o : ∀ y ∉ Y, ξ (y-d) = 0),
      ∀ a, S (T a) = R ξ s c o a)
    (rung : ∀ ξ s c o, P (R ξ s c o)) :
    ∃ U : F →L[ℂ] F, (∀ a, S (T a) = U a) ∧ P U := by
  obtain ⟨ξ, s, c, o, agree⟩ := pair
  exact ⟨R ξ s c o, agree, rung ξ s c o⟩

/-- Evaluate all four tests in one chart with the original twice-masked vector. -/
private theorem four_plateau_tests {F A K : Type}
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : AngularChartDomain F A (Lp K 2 (volume : Measure Phys)) 3}
    (s : ConormalInteriorStep G) (u : Lp F 2 (volume : Measure Phys)) (root : s.Row u)
    (S T : F →L[ℂ] F)
    (tests : s.PhysicalReverseTest u S ∧ s.PhysicalReverseTest u T ∧
      ∃ R : F →L[ℂ] F, (∀ a, S (T a) = R a) ∧ s.PhysicalReverseTest u R) :
    ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s.U →
      let a := s.J.full (s.J.full f)
      let src := s.physicalTestRow u ψ
      src a = 0 ∧ src (S a) = 0 ∧ src (T a) = 0 ∧ src (S (T a)) = 0 := by
  obtain ⟨left, right, R, pair, both⟩ := tests
  intro f ψ hs hc hu a src
  have moved : src (S (T a)) = src (R a) := congrArg src (pair a)
  have zero : src (R a) = 0 := both f ψ hs hc hu
  exact ⟨root ψ hs hc hu f, left f ψ hs hc hu, right f ψ hs hc hu, moved.trans zero⟩

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3 = n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {width C b r D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y width C)
    (hD : 1 ≤ D) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)

local notation "L" => Λ.supercell l hl
local notation "Gₚ" => (conormalTransverseChart Q (conormalAlpha_pos hD) mY)
local notation "E" => (conormalEvaluation Q (2*D))

/-- Two half-width steps allow the composed reverse test even when
the two axes differ. The original row supplies only the unshifted
test. All other tests use the retained outer row. -/
theorem physical_double_plateau (hw : 0 < width) (hb : 0 < b) (hr : 0 < r)
    {h₀ : ℝ} (hh₀ : 0 < h₀) {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4)
    (j k : ℕ) (hj : j+1 ≤ top) {g : Rep n}
    (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (keep : ∀ q, twoHoleSmoothRep n X Y (2*(2*(2*width))) q * g q = g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (p q : Phys) (hp : ‖p‖ < h₀/2) (hq : ‖q‖ < h₀/2)
    (op : ∀ y ∉ Y₀, η (y-p) = 0) (oq : ∀ y ∉ Y₀, η (y-q) = 0)
    (s t : ConormalInteriorStep Gₚ)
    {Z ζ : ℝ} {act : Phys → supported Q.Carrier mY → supported Q.Carrier mY → ℂ}
    (inner : s.PhysicalReadout (conormalGate Q (conormalAlpha_pos hD) mY d sg (rootRadialCut h₀ j)
      (radial_pad_smooth hh₀ j).1 (radial_pad_smooth hh₀ j).2) (ball 0 (r/8)) s.χ Z ζ C act)
    (outer : t.PhysicalReadout (conormalFixedGate Q hD mY hb k)
      (ball 0 (conormalFixedRadius r k)) (conormalFixedXCut r k) Z ζ C act)
    (u : (Gₚ).Column) (root : s.Row u) (row : t.Row u) :
    let S := graphShift E mY _ (contDiff_shift sm p) (hasCompactSupport_shift cp p) op (-p)
    let T := graphShift E mY _ (contDiff_shift sm q) (hasCompactSupport_shift cp q) oq (-q)
    ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ s.U →
      let a := s.J.full (s.J.full f)
      let src := s.physicalTestRow u ψ
      src a = 0 ∧ src (S a) = 0 ∧ src (T a) = 0 ∧ src (S (T a)) = 0 := by
  intro S T
  let V := ↥(graph (embed E mY))
  let W := ↥(supported Q.Carrier mY)
  letI ip : InnerProductSpace ℂ V :=
    instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
      (Q := W) (K := ColumnSpace' L n) (embed E mY)
  let P : (V →L[ℂ] V) → Prop :=
    PhysicalReverseTest (F := V) (A := W) (K := ColumnSpace' L n) (ipF := ip) (G := Gₚ) s u
  have rung (ξ : Phys → ℝ) (h : Phys) (hs : ‖h‖ < h₀)
      (sξ : ContDiff ℝ ∞ (fun y => ξ (y-h))) (cξ : HasCompactSupport (fun y => ξ (y-h)))
      (oξ : ∀ y ∉ Y₀, ξ (y-h) = 0) : P (graphShift E mY _ sξ cξ oξ (-h)) :=
    physical_reverse_rung Q hD mY hw hb hr hh₀ room j k hj d sg keep ξ h hs
      sξ cξ oξ s t inner outer u row
  have left : P S := rung η p (hp.trans (half_lt_self hh₀))
    (contDiff_shift sm p) (hasCompactSupport_shift cp p) op
  have right : P T := rung η q (hq.trans (half_lt_self hh₀))
    (contDiff_shift sm q) (hasCompactSupport_shift cp q) oq
  have hpq : ‖p+q‖ < h₀ :=
    (norm_add_le p q).trans_lt ((add_lt_add hp hq).trans_eq (add_halves h₀))
  let R (ξ : Phys → ℝ) (sξ : ContDiff ℝ ∞ (fun y => ξ (y-(p+q))))
      (cξ : HasCompactSupport (fun y => ξ (y-(p+q))))
      (oξ : ∀ y ∉ Y₀, ξ (y-(p+q)) = 0) : V →L[ℂ] V :=
    graphShift E mY _ sξ cξ oξ (-(p+q))
  have pair := physical_reverse_pair E (conormalEvaluation_injective Q (conormalAlpha_pos hD))
    mY η sm cp p q op oq
  have both := reverse_tests_of_rung (F := V) (ipF := ip) (Y := Y₀) P S T (p+q) R pair
    (fun ξ sξ cξ oξ => rung ξ (p+q) hpq sξ cξ oξ)
  exact four_plateau_tests (F := V) (A := W) (K := ColumnSpace' L n) (ipF := ip) (G := Gₚ)
    s u root S T ⟨left, right, both⟩

end ThermalCrystals.Ground.GroundCell
