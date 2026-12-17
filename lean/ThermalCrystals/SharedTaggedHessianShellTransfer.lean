import ThermalCrystals.SharedTaggedHessianResidual
import ThermalCrystals.SharedTaggedHessianShellVacancy
import ThermalCrystals.SharedTaggedHessianReadout
import ThermalCrystals.SharedTaggedHessianCutoff

/-! # Canonical transfer to vacant same-spin anchors on one count shell

On one smooth dyadic count shell, the local count is capped by four times
the shell scale. Averaging the localized canonical KMS transfer over a
family of at least eight times that many disjoint normalized same-spin
anchors in the gate plateau pays the removal of the localized orbital by
the residuals of the individual anchor transfers. The removal enters through
the actual occupation `annihilatorSquare`, with its exact particle-number
normalization, of the shell-gated Gibbs ket. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator TaggedHessian

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

theorem shellGate_smooth (j : ℕ) : ContDiff ℝ ∞ (shellGate j) :=
  shellProfile_smooth.comp ((contDiff_const.add contDiff_id).div_const _)

/-- Vacancy on one shell for any particle number at least two, stated with
the actual occupation of the removed orbital and the tagged replacement. -/
theorem shell_replacement_vacancy (S : Lattice) {N Ja : ℕ} (hN : 2 ≤ N) (χ : C(Cell,ℝ))
    (nonneg : ∀ x, 0 ≤ χ x) (j : ℕ) (f : Mode S) (g : Fin Ja → Mode S)
    (unit : ∀ t, ‖g t‖ = 1) (E : Fin Ja → Set Cell) (hm : ∀ t, MeasurableSet (E t))
    (supp : ∀ t, ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ E t → g t x = 0)
    (W : Set Cell) (plateau : ∀ x ∈ W, χ x = 1) (inside : ∀ t, E t ⊆ W)
    (distinct : Pairwise fun i k => Disjoint (E i) (E k)) (enough : 8*(2:ℝ)^j ≤ Ja) (hJ : 0 < Ja)
    (u : FermionSpace S N) :
    annihilatorSquare S f (physicalShell S N χ j u).val / 2 ≤
      (Ja:ℝ)⁻¹ * ∑ k, ‖taggedReplacement S f (g k) N (physicalShell S N χ j u)‖^2 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have h := physicalShell_vacancy S χ nonneg j f g unit E hm supp W plateau inside distinct enough hJ u
  rw [annihilatorSquare_eq S f (physicalShell S (n+2) χ j u)]
  exact h

/-- **Readout of the cut tag Hessian from localized removals.** For a
physical `H²` column `v` and a smooth cutoff `θ` of the first tag, the
Cartesian Hessian of the first tag of `θ(x₀)v`, times the particle
number, is at most twelve times the kinetic-squared Fourier sum of the
actual occupations of the localized plane waves `θ e_k`. -/
theorem cut_hessian_readout (S : Lattice) {N : ℕ} (hN : 1 ≤ N) (θ : WardPilot.Profile S)
    (v : SpaceSpinL2 S N) (hv : sectorMemH2 S v) :
    let w := GateKinetic.mult S (SharedWard.tagCut ⟨0, hN⟩ θ.val) v
    let m (a : Fin 2 × (Fin 3 → ℤ)) :=
      S.kin 0 a.2 ^ 2 * annihilatorSquare S (cutoffPlaneWave S θ.val a.1 a.2) v
    Summable m ∧ (N:ℝ) * (∑ j, ‖WardPilot.second S w ⟨0, hN⟩ j‖^2) ≤ 12 * ∑' a, m a := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  intro w m
  obtain ⟨hw, _⟩ := GateKinetic.graph_mult S (SharedWard.tagCutJet (0 : Fin (n+1)) θ) v hv
  obtain ⟨sm, bd⟩ := hessian_of_planeWave_removal S w hw
  have hw0 : w = GateKinetic.mult S (SharedWard.tagCut (0 : Fin (n+1)) θ.val) v := rfl
  have eq (a : Fin 2 × (Fin 3 → ℤ)) :
      m a = (n+1:ℝ) * (S.kin 0 a.2 ^2 * ‖(insertMode S n (planeWaveMode S a.1 a.2)).adjoint w‖^2) := by
    simp only [m, annihilatorSquare, remove_cutoff, hw0]
    push_cast; ring
  have smm : Summable m := (sm.mul_left (n+1:ℝ)).congr fun a => (eq a).symm
  refine ⟨smm, ?_⟩
  rw [tsum_congr eq, tsum_mul_left]
  have := mul_le_mul_of_nonneg_left bd (show (0:ℝ) ≤ n+1 by positivity)
  push_cast
  change (n+1:ℝ) * (∑ j, ‖WardPilot.second S w 0 j‖^2) ≤ _
  linarith

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N

/-- **Anchor-averaged canonical transfer on one count shell.** For a
localized same-spin input orbital `f`, a family of `Ja` disjoint normalized
same-spin anchors `g k` inside the plateau of the shell profile and any
energy `lam > 0`, the shell-gated thermal occupation of `f` in every
finite truncation of the actual Gibbs columns is paid by the averaged
residuals of the individual anchor transfers and their reverse heat terms. -/
theorem GibbsCell.shell_anchor_transfer (B : GibbsCell M β l hl) (hN : 2 ≤ N) (Jt : Finset ℕ)
    (s : Fin 2) (f : Mode S) (hf : sectorMemH2 S (oneElectron S f)) (fs : modeSpin s f)
    {Ja : ℕ} (g : Fin Ja → Mode S) (hg : ∀ k, sectorMemH2 S (oneElectron S (g k)))
    (unit : ∀ k, ‖g k‖ = 1) (gs : ∀ k, modeSpin s (g k))
    (χ : WardPilot.Profile S) (nonneg : ∀ x, 0 ≤ χ.val x) (j : ℕ)
    (E : Fin Ja → Set Cell) (hm : ∀ k, MeasurableSet (E k))
    (supp : ∀ k, ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ E k → g k x = 0)
    (Wp : Set Cell) (plateau : ∀ x ∈ Wp, χ.val x = 1) (inside : ∀ k, E k ⊆ Wp)
    (distinct : Pairwise fun i k => Disjoint (E i) (E k)) (enough : 8*(2:ℝ)^j ≤ Ja) (hJ : 0 < Ja)
    {lam : ℝ} (hp : 0 < lam) (C : Fin Ja → ℕ → Ferm)
    (column : ∀ k, ∀ t ∈ Jt, ∀ i,
      inner ℂ (B.fermionKet i) (C k t) = replacementKernel S f (g k) (coulomb M l hl B.green)
        (B.fermionKet i) (physicalShell S N χ.val j (B.fermionKet t))) :
    let G := physicalShell S N χ.val j
    let u := B.fermionKet
    let gdom (t) := (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (u t) (B.graph t)).choose
    let gateError (t) := fermionKin S (G (u t)) (gdom t) - G (fermionKin S (u t) (B.graph t))
    let R (k : Fin Ja) (t : ℕ) := taggedReplacement S f (probeKinOp S (g k) (hg k)) N (G (u t)) -
      taggedReplacement S (probeKinOp S f hf) (g k) N (G (u t)) +
      (lam:ℂ) • taggedReplacement S f (g k) N (G (u t)) +
      taggedReplacement S f (g k) N (gateError t) + C k t
    let heat (k : Fin Ja) := (2*(∑' t, canonicalGibbs B.levels t *
        ‖(gatedReplacement S N f (g k) χ.val ⟨shellGate j, (shellGate_smooth j).continuous⟩).adjoint
          (B.ψ t)‖^2)/(Real.exp 1*β)) * lam * Real.exp (-β*lam/4)
    lam^2 * (∑ t ∈ Jt, canonicalGibbs B.levels t * annihilatorSquare S f (G (u t)).val) ≤
      2 * ((Ja:ℝ)⁻¹ * ∑ k, (2*(∑ t ∈ Jt, canonicalGibbs B.levels t * ‖R k t‖^2) + heat k)) := by
  intro G u gdom gateError R heat
  let p := canonicalGibbs B.levels
  have kms (k : Fin Ja) := B.localized_KMS_transfer Jt s f (g k) hf (hg k) (unit k) fs (gs k) χ
    (shellGate j) (shellGate_smooth j) hp (C k) (fun t ht i => column k t ht i)
  have each (k : Fin Ja) : lam^2 * (∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) ≤
      2*(∑ t ∈ Jt, p t * ‖R k t‖^2) + heat k := by
    have eqL : (∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) =
        ∑ t ∈ Jt, p t * ‖gatedReplacement S N f (g k) χ.val ⟨shellGate j, (shellGate_smooth j).continuous⟩
          (B.ψ t)‖^2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show B.ψ t = (u t).val from rfl, gatedReplacement_val]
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
    have hp := (canonicalGibbs_pos B.levels t).le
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

/-- **Gibbs-averaged cut Hessian from mode transfers.** If the kinetic-squared
thermal occupations of the localized plane waves on one count shell are
dominated mode by mode by a summable family `T` (for instance the anchor
transfer residuals of `shell_anchor_transfer` at `lam = kin k`), then the
Gibbs-averaged cut tag Hessian of the shell-gated columns, times the
particle number, is at most `12 ∑ T`. -/
theorem GibbsCell.shell_cut_hessian (B : GibbsCell M β l hl) (hN : 1 ≤ N) (Jt : Finset ℕ)
    (θ : WardPilot.Profile S) (χ : WardPilot.Profile S) (j : ℕ)
    (T : Fin 2 × (Fin 3 → ℤ) → ℝ) (sT : Summable T)
    (modes : ∀ a, Lattice.kin S 0 a.2 ^ 2 * (∑ t ∈ Jt, canonicalGibbs B.levels t *
      annihilatorSquare S (cutoffPlaneWave S θ.val a.1 a.2)
        (physicalShell S N χ.val j (B.fermionKet t)).val) ≤ T a) :
    (∑ t ∈ Jt, canonicalGibbs B.levels t * (((N : ℕ) : ℝ) * ∑ a, ‖WardPilot.second S
      (GateKinetic.mult S (SharedWard.tagCut ⟨0, hN⟩ θ.val)
        (physicalShell S N χ.val j (B.fermionKet t)).val) ⟨0, hN⟩ a‖^2)) ≤ 12 * ∑' a, T a := by
  let p := canonicalGibbs B.levels
  let v (t : ℕ) := (physicalShell S N χ.val j (B.fermionKet t)).val
  have hv (t : ℕ) : sectorMemH2 S (v t) :=
    (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (B.fermionKet t) (B.graph t)).choose
  let m (t : ℕ) (a : Fin 2 × (Fin 3 → ℤ)) :=
    Lattice.kin S 0 a.2 ^ 2 * annihilatorSquare S (cutoffPlaneWave S θ.val a.1 a.2) (v t)
  have read (t : ℕ) := cut_hessian_readout S hN θ (v t) (hv t)
  have sm (t : ℕ) : Summable (m t) := (read t).1
  have step : (∑ t ∈ Jt, p t * (((N : ℕ) : ℝ) * ∑ a, ‖WardPilot.second S
      (GateKinetic.mult S (SharedWard.tagCut ⟨0, hN⟩ θ.val) (v t)) ⟨0, hN⟩ a‖^2)) ≤
      ∑ t ∈ Jt, p t * (12 * ∑' a, m t a) :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (read t).2 (canonicalGibbs_pos _ _).le
  refine step.trans ?_
  have swap : (∑ t ∈ Jt, p t * (12 * ∑' a, m t a)) = 12 * ∑' a, ∑ t ∈ Jt, p t * m t a := by
    rw [Summable.tsum_finsetSum (fun t _ => (sm t).mul_left (p t)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [tsum_mul_left]; ring
  rw [swap]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Summable.tsum_le_tsum (fun a => ?_) (summable_sum fun t _ => (sm t).mul_left (p t)) sT
  have h := modes a
  rw [Finset.mul_sum] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) h
  change p t * (Lattice.kin S 0 a.2 ^ 2 * _) = Lattice.kin S 0 a.2 ^ 2 * (p t * _)
  ring

end ThermalCrystals.PhysicalBoundary
