import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftedTests
import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientRow
import ThermalCrystals.Ground.TwoHoleTailPhysicalMargin
import ThermalCrystals.Ground.PhysicalConormalRemainderMaskedTest
import ThermalCrystals.Ground.PhysicalConormalGate

/-!
# The root row at the shifted twice-masked tests

`yquotient_word_row` needs the base source `S₀` of the root to
vanish at the test `a = J (J f)` (`zero`) and at its reverse shift `S' a` (`zero'`). With
`S₀ := tagFormRow` of the root step `s`, `zero` is the root row `s.Row` itself. For `zero'` the
reverse-shifted test is not a twice-masked test of `J`. It is fixed by a wider plateau gate `O`
(`graphShift_twiceMasked_fixed`), and a second interior step `s'` with `s'.J = O` and the same
full form, set and charge has the row there.

Generic part (`ConormalInteriorStep`):
* `tagFormRow_congr_on`: the row only reads the form on the support of the scalar test;
* `row_on_twice_fixed`: the row of a step holds at every test fixed by its mask twice;
* `fullForm_val_eq`: two steps with the same velocity row, charges and
  base form on the set have the same full form there;

Physical part (`GroundCell`):
* `plateau_conormalGate_value_ae`: the value of a physical gate is `η y • g`;
* `conormalGate_shift_fixed`: a wider physical gate fixes the shifted twice-gated test, given the
  spectator plateau `g' g = g` and the transverse plateau `η (y + h) ≠ 0 → η' y = 1`;
* `radial_pad_plateau` (TransverseDomain): the transverse plateau for consecutive radial pads and
  every shift with `‖h‖ < h₀` (`radial_pad_shift_margin`).
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {n : ℕ} {G : AngularChartDomain F Q H n}

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
/-- The row reads the form only on the support of the scalar test. -/
theorem tagFormRow_congr_on {Za Zb : ℝ} (hZ : Za = Zb) (Fa Fb : Phys → F →L⋆[ℂ] F →L[ℂ] ℂ)
    (u : Phys → F) {U : Set Phys} (same : ∀ x ∈ U, Fa x = Fb x) (φ : Phys → ℝ)
    (hu : tsupport φ ⊆ U) (a : F) :
    tagFormRow G.kinetic Za Fa u φ a = tagFormRow G.kinetic Zb Fb u φ a := by
  subst hZ
  have e : (fun x => φ x • Fa x a (u x)) = fun x => φ x • Fb x a (u x) := by
    funext x
    by_cases hx : φ x = 0
    · rw [hx, zero_smul, zero_smul]
    · rw [same x (hu (subset_tsupport φ hx))]
  unfold tagFormRow
  rw [e]

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
/-- The row of a step holds at every test fixed by its mask twice. -/
theorem row_on_twice_fixed (s : ConormalInteriorStep G) (u : Lp F 2 μ) (row : s.Row u) (a : F)
    (fixed : s.J.full (s.J.full a) = a) (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ s.U) :
    tagFormRow G.kinetic s.Z s.fullForm.val u φ a = 0 := by
  have r := row φ hs hc hu a
  rw [fixed] at r
  exact r

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q]
    [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
/-- Two steps with the same velocity row, the same charges `ζ, κ` and the same base form at `x`
have the same full form at `x`. -/
theorem fullForm_val_eq (s s' : ConormalInteriorStep G) (hrow : s'.vel.row = s.vel.row)
    (hζ : s'.ζ = s.ζ) (hκ : s'.κ = s.κ) (x : Phys) (hF : s'.F₀.val x = s.F₀.val x) :
    s'.fullForm.val x = s.fullForm.val x := by
  have hd : s'.vel.derivative = s.vel.derivative := by
    change s'.vel.row.comp (ContinuousLinearMap.pi G.dy) = s.vel.row.comp (ContinuousLinearMap.pi G.dy)
    rw [hrow]
  have e₁ : s'.fullForm.val x =
      s'.F₀.val x + angularTransverseForm G.kinetic G.dy s'.vel.derivative s'.ζ s'.κ := rfl
  have e₂ : s.fullForm.val x =
      s.F₀.val x + angularTransverseForm G.kinetic G.dy s.vel.derivative s.ζ s.κ := rfl
  rw [e₁, e₂, hF, hd, hζ, hκ]

/-- The chart in s supplies the Hilbert structure for the whole
tested row, including its column and both slots of the full form. -/
abbrev physicalTestRow (s : ConormalInteriorStep G) (u : Lp F 2 μ) (ψ : Phys → ℝ) (a : F) : ℂ :=
  tagFormRow G.kinetic s.Z s.fullForm.val u ψ a

end ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

/-- **The transverse plateau of consecutive radial pads.** For `‖h‖ < h₀`, pad `j + 1` is one
wherever pad `j`, read at `y - h`, is nonzero. This is the `plateau` hypothesis of
`graphShift_twiceMasked_fixed` for the reverse shift `-h`. -/
theorem radial_pad_plateau {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (h : Phys) (hs : ‖h‖ < h₀) (y : Phys)
    (hy : variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y + -h‖ ≠ 0) :
    variableRadialCut ((2*((j+1:ℕ):ℝ)+1)*h₀) ((2*((j+1:ℕ):ℝ)+2)*h₀) ‖y‖ = 1 := by
  have m : variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y - h‖ *
      variableRadialCut ((2*((j+1:ℕ):ℝ)+1)*h₀) ((2*((j+1:ℕ):ℝ)+2)*h₀) ‖y‖ =
      variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y - h‖ :=
    (radial_pad_shift_margin hh₀ j h hs).1 y
  have e : y + -h = y - h := (sub_eq_add_neg y h).symm
  rw [e] at hy
  exact mul_left_cancel₀ hy (m.trans (mul_one _).symm)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity
open private map_scaled from ThermalCrystals.Ground.PhysicalConormalGate

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C D : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "L" => Λ.supercell l hl
local notation "volY" => (volume : Measure Phys)


/-- The value of a physical gate is the transverse cutoff times the spectator multiplier. -/
theorem plateau_conormalGate_value_ae {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (comp : HasCompactSupport η)
    (u : Lp (ColumnSpace' L n) 2 volY) :
    ⇑((conormalGate Q ha mY d sg η sm comp).value u) =ᵐ[volY]
      fun y => η y • twoHoleColumnMult L g (u y) :=
  mask_value_ae (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY
    (conormalSpectatorMap Q d sg) (twoHoleColumnMult L g) (map_scaled Q d sg)
    (isSelfAdjoint_twoHoleColumnMult L g).adjoint_eq η sm comp u

/-- **A wider physical gate fixes the shifted twice-gated test.** If the outer spectator symbol is
one on the inner one (`g' g = g`) and the outer transverse cutoff is one wherever the inner one,
read at `y + h`, is nonzero, the outer gate fixes every test `graphShift h (J (J f))`. -/
theorem conormalGate_shift_fixed (hD : 1≤D) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g g' : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π)=g' q)
    (keep : ∀ q, g' q * g q = g q)
    (η η' : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (sm' : ContDiff ℝ ∞ η') (cp' : HasCompactSupport η')
    (ηs : Phys → ℝ) (sηs : ContDiff ℝ ∞ ηs) (cηs : HasCompactSupport ηs) (offs : ∀ y ∉ Y₀, ηs y = 0)
    (h : Phys) (plateau : ∀ y, η (y + h) ≠ 0 → η' y = 1)
    (f : graph (embed (conormalEvaluation Q (2*D)) mY)) :
    (conormalGate Q (conormalAlpha_pos hD) mY d' sg' η' sm' cp').full
        (graphShift (conormalEvaluation Q (2*D)) mY ηs sηs cηs offs h
          ((conormalGate Q (conormalAlpha_pos hD) mY d sg η sm cp).full
            ((conormalGate Q (conormalAlpha_pos hD) mY d sg η sm cp).full f))) =
      graphShift (conormalEvaluation Q (2*D)) mY ηs sηs cηs offs h
          ((conormalGate Q (conormalAlpha_pos hD) mY d sg η sm cp).full
            ((conormalGate Q (conormalAlpha_pos hD) mY d sg η sm cp).full f)) := by
  have hRT : ∀ u, twoHoleColumnMult L g' (twoHoleColumnMult L g u) = twoHoleColumnMult L g u := by
    intro u
    have t := twoHoleColumnMult_fixed_test keep (1:ℝ) u
    simpa only [one_smul] using t
  have fx := graphShift_twiceMasked_fixed (conormalEvaluation Q (2*D))
    (conormalEvaluation_injective Q (conormalAlpha_pos hD)) mY ηs sηs cηs offs h
    (conormalGate Q (conormalAlpha_pos hD) mY d sg η sm cp)
    (conormalGate Q (conormalAlpha_pos hD) mY d' sg' η' sm' cp')
    (twoHoleColumnMult L g) (twoHoleColumnMult L g') η η'
    (plateau_conormalGate_value_ae Q (conormalAlpha_pos hD) mY d sg η sm cp)
    (plateau_conormalGate_value_ae Q (conormalAlpha_pos hD) mY d' sg' η' sm' cp')
    hRT plateau f
  exact fx


end ThermalCrystals.Ground.GroundCell
