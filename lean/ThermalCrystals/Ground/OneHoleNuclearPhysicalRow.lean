import ThermalCrystals.Ground.OneHoleNuclearNormalizedRow
import ThermalCrystals.Ground.OneHoleNuclearDonors
import ThermalCrystals.Ground.OneHoleNuclearAggregate
import ThermalCrystals.Ground.OneHoleNuclearFieldScale

/-! # The physical row bound for one fixed count shell

The local costs are the two joint estimates on the original row and
the prescribed translated field and count integrals. No Fourier bound
on the input column occurs in this reduction.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

def oneHoleNuclear_graph_coefficient (D M B G R L P : ℝ) (F H : ℝ≥0∞) : ℝ≥0∞ :=
  12 * (ENNReal.ofReal (D*M) + ENNReal.ofReal B + ENNReal.ofReal G +
    ENNReal.ofReal (1*R) + ENNReal.ofReal (L^2) * ENNReal.ofReal (1*M) +
    2 * (ENNReal.ofReal P * (F + H * ENNReal.ofReal B)))

variable {S : Lattice} {n m J : ℕ}

/-- Sum one finite bank. The source column requires no derivative.
The joint row price includes the Hardy energy and both kinetic errors. -/
theorem oneHoleNuclear_physical_row (hn : n = m+1) (hn' : 1 ≤ n)
    (y : Phys) {r₀ b : ℝ} (hr₀ : 0 < r₀) (fit : ChartFits S (2*r₀))
    (hb : 0 < b) (wide : 2*r₀ ≤ b) (big : 2*b < greenInjectivityRadius S)
    (j : ℕ) (I : Finset (Fin 3 → ℤ)) (hJ : 0 < J)
    (g : Fin J → Lp ℂ 2 (spaceSpinMeasure S)) (unit : ∀ t, ‖g t‖ = 1)
    (hg : ∀ t, sectorMemH2 S (oneElectron S (g t)))
    (z R : ColumnSpace S n) (hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n)
    (hu : ∀ r σ, sectorMemH2 S (columnSlice z r σ))
    (hr : ∀ r σ, columnSlice R r σ ∈ FermionSpace S n)
    {D M B G Q L P : ℝ} (hD : 0 ≤ D) (hz : ‖z‖^2 ≤ M) (hR : ‖R‖^2 ≤ Q)
    (donor : ∀ t, ‖probeKinOp S (g t) (hg t)‖^2 * weightedShellCap j ≤ D * weightedShellCap j^3)
    (field : ℕ → Fin 2 → ℝ≥0∞) {F H h : ℝ≥0∞}
    (hF : oneHoleNuclear_rows field ≤ F * ENNReal.ofReal (weightedShellCap j^3))
    (hH : h ≤ H * ENNReal.ofReal (weightedShellCap j^3)) :
    let χ := physicalCountProfile S y hb
    let θ := oneHoleNuclear_original_profile S hr₀ y fit
    let U : Finset (Fin 2 × (Fin 3 → ℤ)) := Finset.univ ×ˢ I
    let u := fun r σ => (⟨columnSlice z r σ,hf r σ⟩ : FermionSpace S n)
    let v := fun r σ => physicalShell S n χ.val j (u r σ)
    let T := fun r σ => shellGateKineticKet χ j (u r σ) (hu r σ)
    let w := fun r σ => physicalShell S n χ.val j ⟨columnSlice R r σ,hr r σ⟩
    let hardy := fun r σ => oneHoleNuclear_hardy_row hn' hr₀ y (columnSlice z r σ)
    let X := fun r σ => ENNReal.ofReal (∑ p ∈ U, (S.kin 0 p.2)^2 *
      annihilatorSquare S (cutoffPlaneWave S θ.val p.1 p.2) (v r σ).val)
    (∀ r σ, X r σ ≤ 12 * (
      oneHoleNuclear_bank_mean θ.val (fun t => probeKinOp S (g t) (hg t)) (v r σ) U +
      oneHoleNuclear_cut_mean θ g (v r σ) U + oneHoleNuclear_bank_mean θ.val g (T r σ) U +
      oneHoleNuclear_bank_mean θ.val g (w r σ) U +
      ENNReal.ofReal (L^2) * oneHoleNuclear_bank_mean θ.val g (v r σ) U +
      2 * (ENNReal.ofReal P * (field r σ + h * hardy r σ)))) →
    (∀ t, oneHoleNuclear_rows (fun r σ => hardy r σ + ENNReal.ofReal
        (∑ p ∈ U, oneHoleNuclear_cut_mode θ (fun _ => g t) (v r σ) p)) ≤ ENNReal.ofReal B ∧
      oneHoleNuclear_rows (fun r σ => ENNReal.ofReal
        (oneHoleNuclear_replacement_row θ.val (fun _ => g t) (T r σ) U)) ≤ ENNReal.ofReal G) →
    let selected := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ.val 0 j z)
    ENNReal.ofReal (S.vol * ∑ i ∈ I, (S.kin 0 i)^2 * ‖selected i‖^2) ≤
      oneHoleNuclear_graph_coefficient D M B G Q L P F H * ENNReal.ofReal (weightedShellCap j^3) := by
  intro χ θ U u v T w hardy X price costs selected
  let row (f : Lp ℂ 2 (spaceSpinMeasure S)) (x : FermionSpace S n) :=
    ENNReal.ofReal (oneHoleNuclear_replacement_row θ.val (fun _ => f) x U)
  let cut (t : Fin J) (r : ℕ) (σ : Fin 2) :=
    ENNReal.ofReal (∑ p ∈ U, oneHoleNuclear_cut_mode θ (fun _ => g t) (v r σ) p)
  have hk : 1 ≤ ENNReal.ofReal (weightedShellCap j ^ 3) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (weightedShellCap_one_le j))
  unfold selected
  rw [oneHoleNuclear_normalized_row hn hr₀ y fit χ.val j z hf I]
  exact oneHoleNuclear_aggregate hJ X
    (fun t r σ => row (probeKinOp S (g t) (hg t)) (v r σ)) cut
    (fun t r σ => row (g t) (T r σ)) (fun t r σ => row (g t) (w r σ))
    (fun t r σ => row (g t) (v r σ)) field hardy
    (D := ENNReal.ofReal (D*M)) (B := ENNReal.ofReal B) (G := ENNReal.ofReal G)
    (R := ENNReal.ofReal (1*Q)) (V := ENNReal.ofReal (1*M))
    (L := ENNReal.ofReal (L^2)) (P := ENNReal.ofReal P) hk price
    (fun t => oneHoleNuclear_donor_rows hn' y hr₀ fit hb wide big j z hf U _
      hz hD (donor t)) (fun t => (costs t).1) (fun t => (costs t).2)
    (fun t => oneHoleNuclear_donor_rows hn' y hr₀ fit hb wide big j R hr U (g t)
      hR zero_le_one (oneHoleNuclear_unit_cubic (unit t) j))
    (fun t => oneHoleNuclear_donor_rows hn' y hr₀ fit hb wide big j z hf U (g t)
      hz zero_le_one (oneHoleNuclear_unit_cubic (unit t) j)) hF hH

end ThermalCrystals.Ground
