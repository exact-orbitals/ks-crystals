module

public import ThermalCrystals.GibbsFermionMembership
public import ThermalCrystals.SpectatorOverlap
public import ThermalCrystals.SpectatorDampedOccupation
public import ThermalCrystals.SpectatorLowWindow
public import ThermalCrystals.SpectatorTransferSector
public import ThermalCrystals.SpectatorParseval

/-!
# The overlap of the two transfers in the Gibbs state

For `T g = a†(g) J a(u) Γ^(1/2)`, the inner product of `T f` and `T w` is the damped occupation of
`u`, up to an exchange term that is bounded by the mean of the density near the support of `f`. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
/-- On one state, the inner product of `a†(f) J a(u) ψ` and `a†(w) J a(u) ψ` differs from `‖J a(u)
ψ‖²` by at most `exp(-ε) ‖w‖ ‖ψ‖ ‖a(f) ψ‖`. -/
theorem insertion_overlap (S : Lattice) {N : ℕ} (large : 2 ≤ N) (f w u : SpinOrbital S) (hu : ‖u‖ = 1)
    (pair : inner ℂ f w = 1) {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (pf : ∀ᵐ t ∂spaceSpinMeasure S, h (pos t.1) ≠ 1 → f t = 0)
    (ψ : FermionSpace S N) :
    let J := fun n => sectorDamping S n he hh hp
    let B := insertionColumn S u hu J ψ
    ‖inner ℂ (B f) (B w) - (dampedOrbitalSquare S u hu J ψ : ℂ)‖ ≤
      Real.exp (-ε)*‖w‖*‖ψ‖*Real.sqrt (annihilatorSquare S f ψ.val) := by
  intro J B
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      rw [annihilatorSquare_eq,Real.sqrt_sq (norm_nonneg _)]
      exact probe_overlap S f w u hu pair he hh hp pf ψ

private theorem norm_weighted_mean_le {p y : ℕ → ℝ} (weights : HasSum p 1) (hp : ∀ j, 0 ≤ p j)
    (hy : ∀ j, 0 ≤ y j) (cost : Summable (fun j => p j*y j)) {K : ℝ} (hK : 0 ≤ K)
    {a : ℕ → ℂ} {value : ℂ} (mean : HasSum a value) (bound : ∀ j, ‖a j‖ ≤ K*(p j*Real.sqrt (y j))) :
    ‖value‖ ≤ K*Real.sqrt (∑' j, p j*y j) := by
  have sq (j : ℕ) : p j*Real.sqrt (y j) = Real.sqrt (p j)*Real.sqrt (p j*y j) := by
    rw [Real.sqrt_mul (hp j),← mul_assoc,← sq,Real.sq_sqrt (hp j)]
  have finite (s : Finset ℕ) : (∑ j ∈ s, ‖a j‖) ≤ K*Real.sqrt (∑' j, p j*y j) := by
    apply (Finset.sum_le_sum fun j _ => bound j).trans
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hK
    simp_rw [sq]
    have cs := Real.sum_sqrt_mul_sqrt_le s hp (fun j => mul_nonneg (hp j) (hy j))
    apply cs.trans
    have first : (∑ j ∈ s, p j) ≤ 1 := (weights.summable.sum_le_tsum s (fun j _ => hp j)).trans_eq weights.tsum_eq
    have second := cost.sum_le_tsum s (fun j _ => mul_nonneg (hp j) (hy j))
    exact (mul_le_mul (Real.sqrt_le_sqrt first) (Real.sqrt_le_sqrt second) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (by rw [Real.sqrt_one,one_mul])
  have absSum := summable_of_sum_le (fun j => norm_nonneg (a j)) finite
  rw [← mean.tsum_eq]
  exact (norm_tsum_le_tsum_norm absSum).trans (absSum.tsum_le_of_sum_le finite)

end ThermalCrystals.Spectator

namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-- In the Gibbs state, the inner product of the transfers of `f = a²` and `w` differs from the
damped occupation of `u` by at most `exp(-ε) ‖w‖` times the square root of the mean of `∑
a(x_i)²`. -/
theorem GibbsCell.measured_overlap (B : GibbsCell M β l hl) (large : 2 ≤ N) (s : Fin 2) (u w : SpinOrbital S)
    (hu : ‖u‖ = 1) (hus : modeSpin s u) (hws : modeSpin s w)
    {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (a : C(Cell × Fin 2,ℝ)) (unit : ‖amplitudeMode S a‖ = 1)
    (pair : inner ℂ (amplitudeMode S (a*a)) w = 1)
    (pf : ∀ᵐ t ∂spaceSpinMeasure S, h (pos t.1) ≠ 1 → amplitudeMode S (a*a) t = 0) :
    let J := fun n => sectorDamping S n he hh hp
    let T := B.dampedGibbsReplacement u hu he hh hp
    let f := amplitudeMode S (a*a)
    let donor := ∑' j, canonicalGibbs B.levels j * dampedOrbitalSquare S u hu J (B.fermionKet j)
    ‖inner ℂ (T f) (T w) - (donor : ℂ)‖ ≤
      (Real.exp (-ε)*‖w‖)*Real.sqrt (∫ q, ∑ i : Fin N, a (q i)^2 ∂B.configurationLaw) := by
  intro J T f donor
  let wt := canonicalGibbs B.levels
  let z := B.fermionKet
  let C (g : SpinOrbital S) (j : ℕ) := insertionColumn S u hu J (z j) g
  let d (j : ℕ) := dampedOrbitalSquare S u hu J (z j)
  let occ (j : ℕ) := annihilatorSquare S f (B.ψ j)
  let K := Real.exp (-ε)*‖w‖
  have weights : HasSum wt 1 := (canonicalGibbs_summable B.levels).hasSum_iff.mpr (canonicalGibbs_sum_one B.levels)
  have pos j : 0 ≤ wt j := (canonicalGibbs_pos _ _).le
  have hJ n : ‖J n‖ ≤ 1 := sectorDamping_norm_le S n he hh hp
  have unitψ j : ‖z j‖ = 1 := B.ortho.norm_eq_one j
  have cost (g : SpinOrbital S) : Summable (fun j => wt j * ‖(C g j).val‖^2) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg (pos j) (sq_nonneg _)) _ (weights.summable.mul_right (‖g‖^2))
    intro j
    apply mul_le_mul_of_nonneg_left _ (pos j)
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (insertionColumn_le S u hu J hJ _ g).trans_eq (by rw [unitψ,mul_one])
  have transfer := B.thermalColumn_inner_hasSum (fun j => (C f j).val) (fun j => (C w j).val)
    (cost f) (cost w) (fun j => insertionColumn_trace S B.trace s w u hu hws hus he hh hp (z j) (B.member j))
  change HasSum (fun j => (wt j : ℂ)*inner ℂ (C f j) (C w j)) (inner ℂ (T f) (T w)) at transfer
  have db j := dampedOrbitalSquare_bounds S u hu J hJ (z j)
  have ds : Summable (fun j => wt j*d j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (pos j) (db j).1)
      (fun j => (mul_le_mul_of_nonneg_left (db j).2 (pos j)).trans_eq (by rw [unitψ,one_pow,mul_one])) weights.summable
  have dh : HasSum (fun j => (wt j : ℂ)*(d j : ℂ)) (donor : ℂ) := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul] using Complex.ofRealCLM.hasSum ds.hasSum
  have readout := B.mollifier_annihilator_bound a unit
  have occPos (j) : 0 ≤ occ j := (annihilatorSquare_bounds S (B.ψ j) (B.orbitalKets_fermionic j) f).1
  have per j := insertion_overlap S large f w u hu pair he hh hp pf (z j)
  have exchange := Spectator.norm_weighted_mean_le weights pos occPos readout.1 (K:=K) (by dsimp [K]; positivity)
    (transfer.sub dh) (by
      intro j
      change ‖(wt j : ℂ)*inner ℂ (C f j) (C w j) - (wt j : ℂ)*(d j : ℂ)‖ ≤ _
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pos j)]
      have p := mul_le_mul_of_nonneg_left (per j) (pos j)
      have same : (z j).val = B.ψ j := rfl
      exact p.trans_eq (by simp only [unitψ,mul_one,same]; dsimp only [K,occ]; ring))
  exact exchange.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt readout.2) (by dsimp [K]; positivity))

end ThermalCrystals.Interacting
