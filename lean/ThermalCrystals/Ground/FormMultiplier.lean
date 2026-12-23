module

public import ThermalCrystals.Ground.ExteriorMultiplier
public import ThermalCrystals.Ground.NormingFormMultiplier
public import ThermalCrystals.Ground.FormMaskPlateau

/-!
# Multipliers on the form space of the spectators

A symmetric multiplier `g` with `|g| ≤ 1` and bounded gradient acts on the form space. The form of
`g u` is that of `u` against `g² u` up to the square of the gradient. If `g θ = θ`, then `θ` has
the same form pairing with `g v` as with `v`.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

section Pair
variable {S : Lattice} {n : ℕ} {g : Rep n}

/-- If `g ≤ 1` and `g Θ = Θ`, then `Θ` has the same kinetic pairing with `g v` as with `v`. -/
theorem twoHoleKineticPair_mult_of_mul_eq (G : FirstDerivatives S g) (le : ∀ q, g q ≤ 1)
    {Θ v : ColumnSpace' S n} (hΘ : ∀ k σ τ, sectorMemH1 S (twoHoleSlice Θ k σ τ))
    (fixed : twoHoleColumnMult S g Θ = Θ) (hv : ∀ k σ τ, sectorMemH1 S (twoHoleSlice v k σ τ)) :
    twoHoleKineticPair Θ (twoHoleColumnMult S g v) = twoHoleKineticPair Θ v := by
  unfold twoHoleKineticPair
  refine tsum_congr fun k => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [twoHoleSlice_mult]
  exact G.sectorKin_mult_of_fixed le (hΘ k σ τ) (by rw [← twoHoleSlice_mult, fixed]) (hv k σ τ)

end Pair

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- If `g ≤ 1` and `g Θ = Θ`, then `Θ` has the same form pairing with `g v` as with `v`. -/
theorem twoHoleRegularFormPair_mult_of_mul_eq {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (gr : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Cell) (Z ζ : ℝ)
    (x y : Phys) {g : Rep n} (G : FirstDerivatives (Λ.supercell l hl) g) (le : ∀ q, g q ≤ 1)
    {Θ v : ColumnSpace' (Λ.supercell l hl) n}
    (hΘ : ∀ k σ τ, sectorMemH1 (Λ.supercell l hl) (twoHoleSlice Θ k σ τ))
    (fixed : twoHoleColumnMult (Λ.supercell l hl) g Θ = Θ)
    (hv : ∀ k σ τ, sectorMemH1 (Λ.supercell l hl) (twoHoleSlice v k σ τ)) :
    E.twoHoleRegularFormPair hN gr c R Z ζ x y Θ (twoHoleColumnMult (Λ.supercell l hl) g v) =
      E.twoHoleRegularFormPair hN gr c R Z ζ x y Θ v := by
  unfold twoHoleRegularFormPair
  rw [twoHoleKineticPair_mult_of_mul_eq G le hΘ fixed hv]
  congr 1
  refine integral_congr_ae ?_
  have value := twoHoleColumnMult_ae (S := Λ.supercell l hl) g Θ
  rw [fixed] at value
  filter_upwards [twoHoleColumnMult_ae (S := Λ.supercell l hl) g v, value] with p h₁ h₂
  rw [h₁]
  by_cases h : Θ p = 0
  · simp [h]
  · have one : (g p.2.2.2 : ℂ) = 1 := by
      have : ((g p.2.2.2 : ℂ) - 1) * Θ p = 0 := by rw [sub_mul, ← h₂]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h)
    rw [one, one_mul]

variable {E} {n : ℕ} {hN : M.q * l ^ 3 = n + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {X Y : Cell} {δ shift : ℝ}

/-- **A symmetric multiplier acts on the form space.** -/
theorem exists_formMultiplier (Q : E.NormingExteriorForm hN gr X Y δ shift) {g : Rep n}
    (G : FirstDerivatives (Λ.supercell l hl) g) (range : ∀ q, |g q| ≤ 1)
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) {L : ℝ} (hL : 0 ≤ L)
    (cost : ∀ q, ∑ i, ∑ j, (G.d i j q) ^ 2 ≤ L) :
    ∃ N : Q.Carrier → Q.Carrier,
      (∀ u, Q.evaluation (N u) = twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u)) ∧
      (∀ u, ‖N u‖ ^ 2 ≤ (4 + L) * ‖u‖ ^ 2) ∧
      (∀ u, ‖N u‖ ^ 2 ≤ (inner ℂ u (N (N u))).re + L / 2 * ‖Q.evaluation u‖ ^ 2) ∧
      ∀ θ, twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation θ) = Q.evaluation θ →
        ∀ u, inner ℂ θ (N u) = inner ℂ θ u := by
  choose N value bound using E.normingExteriorForm_multiplier Q G range sym cost
  have dom (z : Q.Carrier) : TwoHoleFormDomain X Y δ (Q.evaluation z) :=
    (Q.mem_domain_iff _).mpr ⟨z, rfl⟩
  have symm : ∀ f h, inner ℂ f (twoHoleColumnMult (Λ.supercell l hl) g h) =
      inner ℂ (twoHoleColumnMult (Λ.supercell l hl) g f) h := by
    have h := isSelfAdjoint_spectatorMul' (S := Λ.supercell l hl)
      (g := fun p : TwoColumnIndex n => g p.2.2.2)
      (g.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      fun p => g.norm_coe_le_norm p.2.2.2
    exact fun f h' => ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h) f h').symm
  refine ⟨N, value, fun u => ?_, fun u => ?_, fun θ fixed u => ?_⟩
  · have small := (Q.evaluation.le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2) hL
    linarith only [bound u, this]
  · have diag := congrArg Complex.re (Q.represents (N u) (N u))
    rw [show (inner ℂ (N u) (N u)).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) (N u),
      twoHoleShiftedFormPair_self, value] at diag
    have pair := congrArg Complex.re (Q.represents u (N (N u)))
    simp only [twoHoleShiftedFormPair, Complex.add_re, Complex.re_ofReal_mul, value] at pair
    rw [symm, show (inner ℂ (twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u))
      (twoHoleColumnMult (Λ.supercell l hl) g (Q.evaluation u))).re = _ from
        inner_self_eq_norm_sq (𝕜 := ℂ) _] at pair
    have ims := E.twoHoleRegularForm_ims hN gr (twoHoleSiteCharge M l hl X)
      (twoHoleSiteCharge M l hl Y) 0 0 (dom u) G sym
    dsimp only at ims
    have error := normingColumn_gradient_bound G (Q.evaluation u) cost
    linarith only [diag, pair, ims, error]
  · rw [Q.represents, Q.represents, twoHoleShiftedFormPair, twoHoleShiftedFormPair, value,
      E.twoHoleRegularFormPair_mult_of_mul_eq hN gr X Y _ _ 0 0 G
        (fun q => (abs_le.mp (range q)).2) (dom θ).memH1 fixed (dom u).memH1, symm, fixed]

end GroundCell

end ThermalCrystals.Ground
