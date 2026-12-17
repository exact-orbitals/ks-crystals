import ThermalCrystals.Ground.OneHoleNuclearRowSum
import ThermalCrystals.Ground.OneHoleNuclearGateCover
import ThermalCrystals.Ground.OneHoleNuclearBankRows
import ThermalCrystals.Ground.OneHoleNuclearSignedSlice

/-! # Group the actual residual in a finite Fourier row

The differentiated outgoing probe and the kinetic eigenvalue must stay
together. The kernel witness is chosen for all modes before applying the
signed bank estimate in each spin channel.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

variable {S : Lattice} {n J : ℕ}
private abbrev PairIndex := Fin 2 × (Fin 3 → ℤ)

def oneHoleNuclear_bank_mean (θ : C(Cell,ℝ)) (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S))
    (v : FermionSpace S n) (U : Finset PairIndex) : ℝ≥0∞ :=
  oneHoleNuclear_mean fun t => ENNReal.ofReal
    (oneHoleNuclear_replacement_row θ (fun _ => g t) v U)

def oneHoleNuclear_cut_mean (θ : WardPilot.Profile S) (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S))
    (v : FermionSpace S n) (U : Finset PairIndex) : ℝ≥0∞ :=
  oneHoleNuclear_mean fun t => ENNReal.ofReal
    (∑ p ∈ U, oneHoleNuclear_cut_mode θ (fun _ => g t) v p)

private theorem shift_mean (D : ℝ) (V : Fin J → PairIndex → FermionSpace S n) (U : Finset PairIndex) :
    oneHoleNuclear_mean (fun t => ENNReal.ofReal (∑ p ∈ U, ‖(D : ℂ) • V t p‖^2)) =
      ENNReal.ofReal (D^2) * oneHoleNuclear_mean (fun t => ENNReal.ofReal
        (∑ p ∈ U, ‖V t p‖^2)) := by
  simp only [oneHoleNuclear_mean,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,← Finset.mul_sum,ENNReal.ofReal_mul (sq_nonneg D)]
  ac_rfl

theorem oneHoleNuclear_grouped (θ : WardPilot.Profile S)
    (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S))
    (hg : ∀ t, sectorMemH2 S (oneElectron S (g t)))
    (v T R : FermionSpace S n) (D : ℝ) (V : SectorConfig n → ℝ)
    (I : Finset (Fin 3 → ℤ)) (W : ℝ≥0∞)
    (probe : ∀ (s : Fin 2) (i : Fin 3 → ℤ),
      let f := cutoffPlaneWave S θ.val s i
      let lam := S.kin 0 i
      let A t := taggedReplacement S f (g t) n
      ∃ C : Fin J → FermionSpace S n,
        (∀ t (x : FermionSpace S n), sectorMemH2 S x.val → inner ℂ x (C t) =
          replacementKernel S f (g t) V x v) ∧
        lam^2 * annihilatorSquare S f v.val ≤
          2 * ((J : ℝ)⁻¹ * ∑ t, ‖taggedReplacement S f (probeKinOp S (g t) (hg t)) n v -
            taggedReplacement S (probeKinOp S f (clipped_mode_graph S θ s i)) (g t) n v +
            (lam : ℂ) • A t v + A t T + C t + A t R + (D : ℂ) • A t v‖^2))
    (signed : ∀ (s : Fin 2) (C : Fin J → (Fin 3 → ℤ) → FermionSpace S n),
      (∀ t i (x : FermionSpace S n), sectorMemH2 S x.val → inner ℂ x (C t i) =
        replacementKernel S (cutoffPlaneWave S θ.val s i) (g t) V x v) →
      ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ t, ∑ i ∈ I, ‖C t i‖^2) ≤ W) :
    let U : Finset PairIndex := Finset.univ ×ˢ I
    ENNReal.ofReal (∑ p ∈ U, (S.kin 0 p.2)^2 *
      annihilatorSquare S (cutoffPlaneWave S θ.val p.1 p.2) v.val) ≤
      12 * (oneHoleNuclear_bank_mean θ.val (fun t => probeKinOp S (g t) (hg t)) v U +
        oneHoleNuclear_cut_mean θ g v U + oneHoleNuclear_bank_mean θ.val g T U +
        oneHoleNuclear_bank_mean θ.val g R U +
        ENNReal.ofReal (D^2) * oneHoleNuclear_bank_mean θ.val g v U + 2 * W) := by
  intro U
  dsimp only at probe
  choose C test cost using probe
  let f (p : PairIndex) := cutoffPlaneWave S θ.val p.1 p.2
  let A (t : Fin J) (p : PairIndex) := taggedReplacement S (f p) (g t) n
  let a (t : Fin J) (p : PairIndex) := taggedReplacement S (f p) (probeKinOp S (g t) (hg t)) n v
  let b (t : Fin J) (p : PairIndex) := (S.kin 0 p.2 : ℂ) • A t p v -
    taggedReplacement S (probeKinOp S (f p) (clipped_mode_graph S θ p.1 p.2)) (g t) n v
  let X (p : PairIndex) := (S.kin 0 p.2)^2 * annihilatorSquare S (f p) v.val
  have h (p : PairIndex) : X p ≤ 2 * ((J : ℝ)⁻¹ *
      ∑ t, ‖a t p + b t p + A t p T + A t p R + (D : ℂ) • A t p v + C p.1 p.2 t‖^2) := by
    refine (cost p.1 p.2).trans_eq ?_
    apply congrArg (fun w : ℝ => 2 * ((J : ℝ)⁻¹ * w))
    refine Finset.sum_congr rfl fun t _ => ?_
    apply congrArg (fun w : FermionSpace S n => ‖w‖^2)
    unfold a b A f
    abel
  have hs (s : Fin 2) := signed s (fun t i => C s i t) (fun t i => test s i t)
  have upper := oneHoleNuclear_six I X a b (fun t p => A t p T) (fun t p => A t p R)
    (fun t p => (D : ℂ) • A t p v) (fun t p => C p.1 p.2 t) W h hs
  dsimp only at upper
  rw [shift_mean D (fun t p => A t p v)] at upper
  exact upper

end ThermalCrystals.Ground
