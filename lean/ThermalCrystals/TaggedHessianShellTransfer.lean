module

public import ThermalCrystals.TaggedHessianResidual
public import ThermalCrystals.TaggedHessianShellVacancy
public import ThermalCrystals.TaggedHessianOfRemovals
public import ThermalCrystals.TaggedHessianCutoff

/-! # Moves into the free new orbitals on one shell of the count

On one shell the count is at most four times `2^j`. With at least eight times `2^j` disjoint new
orbitals at least half of them are free. Averaging the inequality of detailed balance over the new
orbitals therefore bounds the occupation of the removed orbital. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Interacting
open Spectator TaggedHessian

/-- On one shell of the count half of the occupation of the removed orbital is at most the average
over the new orbitals of the squared norms after the move. -/
theorem shell_replacement_vacancy (S : Lattice) {N Ja : ℕ} (hN : 2 ≤ N) (χ : C(Cell,ℝ))
    (nonneg : ∀ x, 0 ≤ χ x) (j : ℕ) (f : SpinOrbital S) (g : Fin Ja → SpinOrbital S)
    (unit : ∀ t, ‖g t‖ = 1) (E : Fin Ja → Set Cell) (hm : ∀ t, MeasurableSet (E t))
    (supp : ∀ t, ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ E t → g t x = 0)
    (W : Set Cell) (plateau : ∀ x ∈ W, χ x = 1) (inside : ∀ t, E t ⊆ W)
    (distinct : Pairwise fun i k => Disjoint (E i) (E k)) (enough : 8*(2:ℝ)^j ≤ Ja) (hJ : 0 < Ja)
    (u : FermionSpace S N) :
    annihilatorSquare S f (countShell S N χ j u).val / 2 ≤
      (Ja:ℝ)⁻¹ * ∑ k, ‖taggedReplacement S f (g k) N (countShell S N χ j u)‖^2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have h := countShell_vacancy S χ nonneg j f g unit E hm supp W plateau inside distinct enough hJ u
  rw [annihilatorSquare_eq S f (countShell S (n+2) χ j u)]
  exact h

/-- **The localized tagged Hessian from removals of localized plane waves.** The number of
electrons times the squared second derivatives in the first electron of `θ(x₀) v` is at most
twelve times the sum of the squared kinetic energies times the occupations of the localized plane
waves `θ e_k`. -/
theorem localized_hessian_le_occupations (S : Lattice) {N : ℕ} (hN : 1 ≤ N) (θ : WeightedDerivatives.Profile S)
    (v : SpaceSpinL2 S N) (hv : sectorMemH2 S v) :
    let w := SmoothMultiplier.mult S (ForceBalance.tagCut ⟨0, hN⟩ θ.val) v
    let m (a : Fin 2 × (Fin 3 → ℤ)) :=
      S.kin 0 a.2 ^ 2 * annihilatorSquare S (cutoffPlaneWave S θ.val a.1 a.2) v
    Summable m ∧ (N:ℝ) * (∑ j, ‖WeightedDerivatives.second S w ⟨0, hN⟩ j‖^2) ≤ 12 * ∑' a, m a := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  intro w m
  obtain ⟨hw, _⟩ := SmoothMultiplier.graph_mult S (ForceBalance.tagCutJet (0 : Fin (n+1)) θ) v hv
  obtain ⟨sm, bd⟩ := hessian_of_planeWave_removal S w hw
  have hw0 : w = SmoothMultiplier.mult S (ForceBalance.tagCut (0 : Fin (n+1)) θ.val) v := rfl
  have eq (a : Fin 2 × (Fin 3 → ℤ)) :
      m a = (n+1:ℝ) * (S.kin 0 a.2 ^2 * ‖(insertMode S n (planeWaveMode S a.1 a.2)).adjoint w‖^2) := by
    simp only [m, annihilatorSquare, remove_cutoff, hw0]
    ring
  have smm : Summable m := (sm.mul_left (n+1:ℝ)).congr fun a => (eq a).symm
  refine ⟨smm, ?_⟩
  rw [tsum_congr eq, tsum_mul_left]
  have := mul_le_mul_of_nonneg_left bd (show (0:ℝ) ≤ n+1 by positivity)
  push_cast
  change (n+1:ℝ) * (∑ j, ‖WeightedDerivatives.second S w 0 j‖^2) ≤ _
  linarith

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N

/-- **Moves on one shell of the count.** Let `f` be an orbital and `g k` disjoint normalized new
orbitals with the same spin, supported where the smooth indicator function of the ball is one. For
`λ > 0` the occupation of `f` in finitely many levels, restricted to one shell, is bounded
by the average over `k` of the terms `R k` of detailed balance and of the reverse moves. -/
theorem StateMixture.shell_anchor_transfer (B : StateMixture M β l hl)
    (balance : B.DetailedBalance) (hN : 2 ≤ N) (Jt : Finset ℕ)
    (s : Fin 2) (f : SpinOrbital S) (hf : sectorMemH2 S (oneElectron S f)) (fs : modeSpin s f)
    {Ja : ℕ} (g : Fin Ja → SpinOrbital S) (hg : ∀ k, sectorMemH2 S (oneElectron S (g k)))
    (unit : ∀ k, ‖g k‖ = 1) (gs : ∀ k, modeSpin s (g k))
    (χ : WeightedDerivatives.Profile S) (nonneg : ∀ x, 0 ≤ χ.val x) (j : ℕ)
    (E : Fin Ja → Set Cell) (hm : ∀ k, MeasurableSet (E k))
    (supp : ∀ k, ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ E k → g k x = 0)
    (Wp : Set Cell) (plateau : ∀ x ∈ Wp, χ.val x = 1) (inside : ∀ k, E k ⊆ Wp)
    (distinct : Pairwise fun i k => Disjoint (E i) (E k)) (enough : 8*(2:ℝ)^j ≤ Ja) (hJ : 0 < Ja)
    {lam : ℝ} (hp : 0 < lam) (C : Fin Ja → ℕ → Ferm)
    (column : ∀ k, ∀ t ∈ Jt, ∀ i,
      inner ℂ (B.fermionKet i) (C k t) = replacementKernel S f (g k) (coulomb M l hl B.green)
        (B.fermionKet i) (countShell S N χ.val j (B.fermionKet t))) :
    let G := countShell S N χ.val j
    let u := B.fermionKet
    let gdom (t) := (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) (u t) (B.graph t)).choose
    let gateError (t) := fermionKin S (G (u t)) (gdom t) - G (fermionKin S (u t) (B.graph t))
    let R (k : Fin Ja) (t : ℕ) := taggedReplacement S f (kineticOrbital S (g k) (hg k)) N (G (u t)) -
      taggedReplacement S (kineticOrbital S f hf) (g k) N (G (u t)) +
      (lam:ℂ) • taggedReplacement S f (g k) N (G (u t)) +
      taggedReplacement S f (g k) N (gateError t) + C k t
    let heat (k : Fin Ja) := (2*(∑' t, B.weight t *
        ‖(truncatedReplacement S N f (g k) χ.val ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩).adjoint
          (B.ψ t)‖^2)/(Real.exp 1*β)) * lam * Real.exp (-β*lam/4)
    lam^2 * (∑ t ∈ Jt, B.weight t * annihilatorSquare S f (G (u t)).val) ≤
      2 * ((Ja:ℝ)⁻¹ * ∑ k, (2*(∑ t ∈ Jt, B.weight t * ‖R k t‖^2) + heat k)) := by
  intro G u gdom gateError R heat
  let p := B.weight
  have kms (k : Fin Ja) := B.localized_transfer balance Jt s f (g k) hf (hg k) (unit k) fs (gs k) χ
    (shellCutoff j) (shellCutoff_smooth j) hp (C k) (fun t ht i => column k t ht i)
  have each (k : Fin Ja) : lam^2 * (∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) ≤
      2*(∑ t ∈ Jt, p t * ‖R k t‖^2) + heat k := by
    have eqL : (∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) =
        ∑ t ∈ Jt, p t * ‖truncatedReplacement S N f (g k) χ.val ⟨shellCutoff j, (shellCutoff_smooth j).continuous⟩
          (B.ψ t)‖^2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show B.ψ t = (u t).val from rfl, truncatedReplacement_val]
      rfl
    rw [eqL]
    exact kms k
  have vac (t : ℕ) := shell_replacement_vacancy S hN χ.val nonneg j f g unit E hm supp Wp plateau
    inside distinct enough hJ (u t)
  have hJr : (0:ℝ) < Ja := by exact_mod_cast hJ
  have lhs : (∑ t ∈ Jt, p t * annihilatorSquare S f (G (u t)).val) ≤
      2 * ((Ja:ℝ)⁻¹ * ∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hp := (B.weight_nonneg t)
    have v := mul_le_mul_of_nonneg_left (vac t) hp
    rw [← Finset.mul_sum]
    change p t * annihilatorSquare S f (G (u t)).val ≤
      2 * ((Ja:ℝ)⁻¹ * (p t * ∑ k, ‖taggedReplacement S f (g k) N (G (u t))‖^2))
    change p t * (annihilatorSquare S f (G (u t)).val / 2) ≤
      p t * ((Ja:ℝ)⁻¹ * ∑ k, ‖taggedReplacement S f (g k) N (G (u t))‖^2) at v
    nlinarith
  have sumk : lam^2 * (∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) ≤
      ∑ k, (2*(∑ t ∈ Jt, p t * ‖R k t‖^2) + heat k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => each k
  calc lam^2 * (∑ t ∈ Jt, p t * annihilatorSquare S f (G (u t)).val)
      ≤ lam^2 * (2 * ((Ja:ℝ)⁻¹ * ∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2)) :=
        mul_le_mul_of_nonneg_left lhs (sq_nonneg _)
    _ = 2 * ((Ja:ℝ)⁻¹ * (lam^2 * ∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2)) := by
        ring
    _ ≤ _ := by gcongr

end ThermalCrystals.Interacting
