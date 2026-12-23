module

public import ThermalCrystals.GibbsNonvacuity.SectorEigenbasis
public import ThermalCrystals.GibbsNonvacuity.KineticHeat
public import ThermalCrystals.GibbsShortRangeStability

/-!
# The Gibbs state from a Kato–Rellich bound of the Coulomb energy

For an even periodic Green function the Coulomb energy `coulomb M l hl G` does not change when the
electrons are relabelled. Its Kato–Rellich bound gives a complete eigenbasis of the sector and the
lower bound `E ≥ (3/4) T - 2b` for the energies. The free heat weights are summable, so a
`GibbsCell` exists at every inverse temperature and in every spin sector. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.GibbsNonvacuity

open Interacting

/-! ## Even Green functions -/

theorem isPeriodicGreen_congr {Λ : Lattice} {G H : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (h : G =ᵐ[μcell] H) : IsPeriodicGreen Λ H := by
  refine ⟨hG.1.congr h, (integral_congr_ae h).symm.trans hG.2.1, fun φ g hg => ?_⟩
  rw [← hG.2.2 φ g hg]
  apply integral_congr_ae
  filter_upwards [h] with θ hθ
  rw [hθ]

/-- The symmetrization `(G θ + G (-θ)) / 2`. -/
def evenPart (G : Cell → ℝ) (θ : Cell) : ℝ := (G θ + G (-θ)) / 2

theorem evenPart_neg (G : Cell → ℝ) (θ : Cell) : evenPart G (-θ) = evenPart G θ := by
  simp only [evenPart, neg_neg, add_comm]

theorem evenPart_ae {G : Cell → ℝ} (h : ∀ᵐ θ ∂μcell, G (-θ) = G θ) :
    G =ᵐ[μcell] evenPart G := by
  filter_upwards [h] with θ hθ
  rw [evenPart, hθ]; ring

/-! ## Relabelling invariance of the Coulomb energy -/

private theorem pair_sum_even {N : ℕ} (r : Fin N → Cell) (k : Cell → ℝ)
    (hk : ∀ θ, k (-θ) = k θ) :
    (∑ i, ∑ j ∈ Finset.Iio i, k (r i - r j)) = ((∑ i, ∑ j, k (r i - r j)) - N * k 0) / 2 := by
  rw [ordered_pair_sum]
  have h (i j : Fin N) : k (r j - r i) = k (r i - r j) := by rw [← neg_sub, hk]
  simp_rw [h]
  simp only [← two_mul, ← Finset.mul_sum]
  ring

theorem coulomb_perm {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : ∀ θ, G (-θ) = G θ) (σ : Equiv.Perm (Fin (M.q * l ^ 3)))
    (x : Fin (M.q * l ^ 3) → Cell × Fin 2) :
    coulomb M l hl G (x ∘ σ) = coulomb M l hl G x := by
  classical
  let _ := M.fintypeSite
  unfold coulomb
  simp only
  rw [pair_sum_even (fun i => ((x ∘ σ) i).1) G hG, pair_sum_even (fun i => (x i).1) G hG]
  congr 1
  · congr 2
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ (fun i => ∑ j, G ((x i).1 - (x (σ j)).1))]
    apply Finset.sum_congr rfl
    intro i _
    exact Equiv.sum_comp σ (fun j => G ((x i).1 - (x j).1))
  · exact Equiv.sum_comp σ (fun i => ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      M.charge a * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a))))

/-! ## The Gibbs state -/

theorem particles_pos {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) :
    0 < M.q * l ^ 3 :=
  Nat.mul_pos M.q_pos (pow_pos hl 3)

/-- A `GibbsCell` in a prescribed spin sector, for an even Green function whose Coulomb energy has
a Kato–Rellich bound with relative constant `1/4`. -/
theorem exists_gibbsCell_of_kato {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β)
    (l : ℕ) (hl : 1 ≤ l) (t : SpinTrace (M.q * l ^ 3)) {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) (heven : ∀ θ, G (-θ) = G θ)
    (K : KatoQuarter (Λ.supercell l hl) (M.q * l ^ 3) (coulomb M l hl G)) :
    ∃ B : GibbsCell M β l hl, B.trace = t ∧ B.green = G := by
  classical
  let S := Λ.supercell l hl
  obtain ⟨ψ, E, hortho, hmem, hcompl, hlev⟩ := exists_nat_sector_levels (particles_pos M hl)
    (coulomb_perm M l hl heven) K t
  choose h2 hm heq hlow using hlev
  have hsum : Summable fun n => Real.exp (-β * E n) := by
    apply gibbs_weights_of_summable_comparison E (fun n => (sectorKin S (ψ n) (ψ n)).re)
      β (3/4) (2 * K.b) hβ.le hlow
    have h := summable_exp_kinetic S ψ hortho (fun n => (h2 n).memH1)
      (by positivity : 0 < β * (3/4))
    simpa only [neg_mul] using h
  let levels : CanonicalGibbsData ℕ :=
    { β := β, energy := E, beta_pos := hβ, summable := hsum }
  refine ⟨GibbsCell.mk t G hG levels rfl ψ hortho hmem hcompl h2 (fun n => ?_), rfl, rfl⟩
  have h := heq n
  filter_upwards [Lp.coeFn_add (sectorKinOp S (ψ n) (h2 n)) (potMul (coulomb M l hl G) (ψ n) (hm n)),
    potMul_ae (ψ n) (hm n), Lp.coeFn_smul ((E n : ℂ)) (ψ n)] with x h₁ h₂ h₃
  have hx := congrFun (congrArg (fun f : SpaceSpinL2 S (M.q * l ^ 3) => (f : _ → ℂ)) h) x
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul] at hx
  exact hx

end ThermalCrystals.GibbsNonvacuity
