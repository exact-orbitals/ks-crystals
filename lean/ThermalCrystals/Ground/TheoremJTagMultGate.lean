import ThermalCrystals.Ground.TheoremJTagMultGateBase
import ThermalCrystals.Ground.TheoremJTagMultTaylorGradient
import ThermalCrystals.Ground.NormingPhysicalTaylorTest

/-! # (C6-mult) M6: the Taylor coefficient gates

For a centre `c`, an order `j ≥ 1` and directions `v`, the gate is `γ = χ · (j!/C) T_j` with `χ`
a cutoff with values in `[0, 1]` and `T_j` the smooth spectator Taylor symbol
(`normingTaylorSymbol`). On the sharp hole the Taylor symbol is the actual Taylor coefficient of
the one-tag increment (`normingTaylorSymbol_eq_on_hole`), so wherever `χ = 1` the coefficient is
`C γ`. Only the value and the gradient of the Taylor symbol on the active part of the cutoff
enter the gate bounds. -/

noncomputable section
open Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol
open private scaleFirst from ThermalCrystals.Ground.NormingLocalMultiplier

/-- **The gate of one Taylor coefficient.** Let `χ` be a symmetric cutoff with values in `[0, 1]`
and squared gradient at most `B`, active only on the sharp hole at scale `a / l`. If on the active
part the order-`j` coefficient in the directions `v` is at most `C ≥ 1` and the squared spectator
gradient of the Taylor symbol is at most `L`, there is a symmetric gate `γ` with `|γ| ≤ 1`,
squared gradient at most `2 (B + j!² L)`, and coefficient `= C γ` wherever `χ = 1`. -/
theorem oneTag_taylorGate {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (c R : Phys) {a t D : ℝ} (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a)
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) (clear : t + ρ ≤ D)
    (inj : ρ < greenInjectivityRadius (Λ.supercell l hl))
    {χ : Rep n} (Gχ : FirstDerivatives (Λ.supercell l hl) χ) (range : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1)
    (symχ : ∀ (π : Equiv.Perm (Fin n)) q, χ (q ∘ π) = χ q)
    {B : ℝ} (hB : 0 ≤ B) (cost : ∀ q, ∑ i, ∑ b, (Gχ.d i b q) ^ 2 ≤ B)
    {j : ℕ} (hj : 1 ≤ j) (v : Fin j → Phys) {C L : ℝ} (hC : 1 ≤ C) (hL : 0 ≤ L)
    (active : ∀ q, χ q ≠ 0 →
      twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
        (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n (0, 0, 0, q) = 1 ∧
      |iteratedFDeriv ℝ j (fun x => twoHoleOneTagIncrement M l hl g
        (greenProjection (Λ.supercell l hl) c) x q) 0 v| ≤ C ∧
      ∑ i, ∑ b, ((first (normingTaylorSymbol_smooth M l hl hG η hη c j v n)).d i b q) ^ 2 ≤ L) :
    ∃ (γ : Rep n) (Gγ : FirstDerivatives (Λ.supercell l hl) γ),
      (∀ q, |γ q| ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin n)) q, γ (q ∘ π) = γ q) ∧
      (∀ q, ∑ i, ∑ b, (Gγ.d i b q) ^ 2 ≤ 2 * (B + (j.factorial : ℝ) ^ 2 * L)) ∧
      ∀ p : ColumnIndex' n, χ p.2.2.2 = 1 →
        twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n p = 1 →
        iteratedFDeriv ℝ j (fun x => twoHoleOneTagIncrement M l hl g
          (greenProjection (Λ.supercell l hl) c) x p.2.2.2) 0 v = C * γ p.2.2.2 := by
  have hT := normingTaylorSymbol_smooth M l hl hG η hη c j v n
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hk0 : 0 ≤ (j.factorial : ℝ) / C := div_nonneg hf.le hC0.le
  have hkle : ((j.factorial : ℝ) / C) ^ 2 ≤ (j.factorial : ℝ) ^ 2 :=
    pow_le_pow_left₀ hk0 (div_le_self hf.le hC) 2
  -- the Taylor symbol is the actual coefficient on the sharp hole
  have hval (p : ColumnIndex' n)
      (one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
        (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n p = 1) :
      (j.factorial : ℝ) / C * rep (Λ.supercell l hl) _ hT p.2.2.2 =
        iteratedFDeriv ℝ j (fun x => twoHoleOneTagIncrement M l hl g
          (greenProjection (Λ.supercell l hl) c) x p.2.2.2) 0 v / C := by
    have e := normingTaylorSymbol_eq_on_hole M l hl hG g η hη hN c R ht fit sep clear inj p one
      (d := j) (by omega) v
    change (j.factorial : ℝ) / C * normingTaylorSymbol M l hl G η
      (greenProjection (Λ.supercell l hl) c) j v (fun i => (p.2.2.2 i).1) = _
    rw [e]
    field_simp
  obtain ⟨hγ, hcost⟩ := gate_of_active Gχ (scaleFirst (first hT) ((j.factorial : ℝ) / C)) range
    hB (mul_nonneg (sq_nonneg _) hL) cost (L := (j.factorial : ℝ) ^ 2 * L) (fun q z => by
      obtain ⟨one, bv, bg⟩ := active q z
      refine ⟨?_, ?_⟩
      · have e := hval (0, 0, 0, q) one
        change |(j.factorial : ℝ) / C * rep (Λ.supercell l hl) _ hT q| ≤ 1
        rw [show rep (Λ.supercell l hl) _ hT q = rep (Λ.supercell l hl) _ hT (0, 0, 0, q).2.2.2
          from rfl, e, abs_div, abs_of_pos hC0, div_le_one hC0]
        exact bv
      · change ∑ i, ∑ b, ((j.factorial : ℝ) / C * (first hT).d i b q) ^ 2 ≤ _
        simp only [mul_pow, ← Finset.mul_sum]
        exact mul_le_mul hkle bg (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  refine ⟨χ * ((j.factorial : ℝ) / C) • rep (Λ.supercell l hl) _ hT,
    normingProductFirst Gχ (scaleFirst (first hT) ((j.factorial : ℝ) / C)), hγ, ?_, hcost, ?_⟩
  · intro π q
    change χ (q ∘ π) * ((j.factorial : ℝ) / C * normingTaylorSymbol M l hl G η
        (greenProjection (Λ.supercell l hl) c) j v (fun i => ((q ∘ π) i).1)) =
      χ q * ((j.factorial : ℝ) / C * normingTaylorSymbol M l hl G η
        (greenProjection (Λ.supercell l hl) c) j v (fun i => (q i).1))
    rw [symχ]
    congr 2
    exact normingTaylorSymbol_perm M l hl G η _ j v π (fun i => (q i).1)
  · intro p one₁ one₂
    change _ = C * (χ p.2.2.2 * ((j.factorial : ℝ) / C * rep (Λ.supercell l hl) _ hT p.2.2.2))
    rw [one₁, one_mul, hval p one₂]
    field_simp

end ThermalCrystals.Ground
