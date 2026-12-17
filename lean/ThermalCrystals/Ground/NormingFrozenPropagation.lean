import ThermalCrystals.Ground.NormingColumnExponential
import ThermalCrystals.Ground.TwoHoleFormPolarization

/-! # Finite propagation of the two norming vectors on the frozen two-hole form -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic
open private column_diag from ThermalCrystals.Ground.TwoHoleFormPolarization
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "Λlift" => Λ.supercell l hl

/-- For a Hilbert realization of the physical frozen form, both wave filters preserve the
zero pairing between separated column supports up to time √2 d. The only barrier data are
a symmetric C¹ scalar of unit gradient and its plateau on the two input supports. -/
theorem normingWavePower_physical_separation (hN : M.q*l^3=n+2)
    (green : GreenLocalRepresentative Λlift E.cell.green) {c R : Cell} {δ shift : ℝ}
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (ι : Q →L[ℂ] ColumnSpace' Λlift n) (hc : ‖ι‖ ≤ 1)
    (domain : ∀ z, TwoHoleFormDomain c R δ z ↔ ∃ w, ι w = z)
    (form : ∀ z θ, inner ℂ z θ = E.twoHoleShiftedFormPair hN green c R shift 0 0 (ι z) (ι θ))
    (φ : Rep n) (D : FirstDerivatives Λlift φ)
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, φ (q ∘ π) = φ q)
    (unit : ∀ q, ∑ i, ∑ j, (D.d i j q)^2 ≤ 1)
    (u v : ColumnSpace' Λlift n) {d τ : ℝ} (hτ : 0 < τ) (reach : τ ≤ Real.sqrt 2*d)
    (source : ∀ᵐ p ∂columnMeasure' Λlift n, v p ≠ 0 → φ p.2.2.2 = 0)
    (receiver : ∀ᵐ p ∂columnMeasure' Λlift n, u p ≠ 0 → d ≤ φ p.2.2.2) :
    inner ℂ u (normingWavePower ι τ 0 v) = 0 ∧ inner ℂ u (normingWavePower ι τ 1 v) = 0 := by
  apply normingWavePower_pair_vanish hc u v hτ reach (C := ‖u‖*‖v‖)
  intro κ hκ
  let α := Real.sqrt 2 * κ
  let g := normingColumnExponential φ α
  let G := normingColumnExponentialDerivatives D α
  let W := twoHoleColumnMult Λlift g
  have gsym (π : Equiv.Perm (Fin n)) (q) : g (q ∘ π) = g q := by
    simp only [g,normingColumnExponential,ContinuousMap.coe_mk,sym]
  have dom (z : Q) := (domain (ι z)).mpr ⟨z,rfl⟩
  have lift (z : Q) : ∃ θ, ι θ = W (ι z) := (domain _).mp ((dom z).mult G gsym)
  let B (z : Q) := (lift z).choose
  have inter (z : Q) : ι (B z) = W (ι z) := (lift z).choose_spec
  have Wsym : ∀ f h, inner ℂ f (W h) = inner ℂ (W f) h := by
    have h := isSelfAdjoint_spectatorMul' (S := Λlift) (g := fun p : ColumnIndex' n => g p.2.2.2)
      (g.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (fun p => g.norm_coe_le_norm p.2.2.2)
    exact fun f h' => ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h) f h').symm
  have ims (z : Q) : ‖B z‖^2 ≤ (inner ℂ z (B (B z))).re + κ^2*‖W (ι z)‖^2 := by
    have diag := congrArg Complex.re (form (B z) (B z))
    rw [show (inner ℂ (B z) (B z)).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) (B z),
      column_diag,inter] at diag
    have pair := congrArg Complex.re (form z (B (B z)))
    simp only [twoHoleShiftedFormPair,Complex.add_re,Complex.re_ofReal_mul,inter] at pair
    rw [Wsym,show (inner ℂ (W (ι z)) (W (ι z))).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _] at pair
    have weighted := E.twoHoleRegularForm_weighted hN green (twoHoleSiteCharge M l hl c)
      (twoHoleSiteCharge M l hl R) 0 0 (dom z) G gsym α (normingColumnExponential_gradient D α unit)
    have scale : α^2/2 = κ^2 := by
      dsimp [α]; rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring
    change E.twoHoleRegularForm _ _ _ _ _ _ _ _ (W (ι z)) ≤ _ + α^2/2*‖W (ι z)‖^2 at weighted
    rw [scale] at weighted
    linarith only [weighted,diag,pair]
  obtain ⟨fixed,u',rew,sm⟩ := normingColumnExponential_separates φ
    (show 0 ≤ α by dsimp [α]; positivity) u v source receiver
  apply normingShiftedResolvent_offDiagonal hc u v κ (Real.sqrt 2*d) W B inter Wsym ims fixed
  refine ⟨u',rew,?_⟩
  convert sm using 2
  dsimp [α]
  ring_nf

end ThermalCrystals.Ground.GroundCell
