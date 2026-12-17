import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordTransfer

/-! # Evaluate the two physical drifts on ordered product tests -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.TopZero
open LiftRegularity
open private radial_slot_mem from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroForcing

variable {d n m : ℕ}

theorem pair_add {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) (cb : HasCompactSupport b)
    {f g : Space n × Space m → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    pair a b (fun z => f z + g z) = pair a b f + pair a b g := by
  unfold pair
  simp only [smul_add]
  exact integral_add (pair_integrable ha ca hb cb hf) (pair_integrable ha ca hb cb hg)

theorem pair_sum {ι : Type*} [Fintype ι] {a : Space n → ℝ} {b : Space m → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) (cb : HasCompactSupport b)
    {f : ι → Space n × Space m → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) :
    pair a b (fun z => ∑ i, f i z) = ∑ i, pair a b (f i) := by
  unfold pair
  simp only [Finset.smul_sum]
  exact integral_finsetSum _ (fun i _ => pair_integrable ha ca hb cb (hf i))

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
local notation "P" => PartialWaveSpace d × Phys
local notation "N" => (2 * d + 3)

variable {J : List (Fin (2 * d + 3)) → List (Fin 3) → (PartialWaveSpace d × Phys) → ℂ}

end ThermalCrystals.Ground.TopZero
end

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground.TopZero
open LiftRegularity
open private radial_slot_mem from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroForcing

variable {n : ℕ}
local notation "P" => Space n × Phys
local notation "partX" => twoHoleTheoremM_part

private theorem pair_sub {a : Space n → ℝ} {b : Phys → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) (cb : HasCompactSupport b)
    {f g : P → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    pair a b (fun z => f z - g z) = pair a b f - pair a b g := by
  unfold pair
  simp only [smul_sub]
  exact integral_sub (pair_integrable ha ca hb cb hf) (pair_integrable ha ca hb cb hg)

private theorem pair_smul (a : Space n → ℝ) (b : Phys → ℝ) (c : ℝ) (f : P → ℂ) :
    pair a b (fun z => c • f z) = c • pair a b f := by
  unfold pair
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun z => smul_comm (a z.1 * b z.2) c (f z))

private theorem kinetic_swap (ζ : ℝ) (a : Space n → ℝ) (b : Phys → ℝ)
    (u : P → ℂ) (dy : Fin 3 → P → ℂ) :
    kinetic ζ b a (fun z => u z.swap) (fun j z => dy j z.swap) =
      (1 / 2 : ℝ) • (∑ j, pair a (partX j b) (dy j)) +
      (∑ j, pair a b (fun z => liftDriftComponent ζ j z.2 • dy j z)) -
      (ζ ^ 2 / 2) • pair a b u := by
  unfold kinetic
  rw [pair_swap a b u]
  refine congrArg (fun r : ℂ => r - (ζ ^ 2 / 2) • pair a b u) ?_
  refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
  · exact congrArg (fun x : ℂ => (1 / 2 : ℝ) • x)
      (Finset.sum_congr rfl fun j _ => pair_swap a (partX j b) (dy j))
  · exact Finset.sum_congr rfl fun j _ =>
      pair_swap a b (fun z => liftDriftComponent ζ j z.2 • dy j z)

private theorem pair_shift_base (k l : ℝ) {a : Space n → ℝ} {b : Phys → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) (cb : HasCompactSupport b)
    {u G R : P → ℂ} (hu : MemLp u 2 volume) (mg : MemLp G 2 volume) (mr : MemLp R 2 volume) :
    MemLp (fun z => G z - R z + k • u z + l • u z) 2 volume ∧
    pair a b (fun z => G z - R z + k • u z + l • u z) =
      pair a b G - pair a b R + k • pair a b u + l • pair a b u := by
  have m : MemLp (fun z => G z - R z) 2 volume := mg.sub mr
  have s : MemLp (fun z => k • u z) 2 volume := hu.const_smul k
  have t : MemLp (fun z => l • u z) 2 volume := hu.const_smul l
  have f : MemLp (fun z => G z - R z + k • u z) 2 volume := m.add s
  have first := (pair_add ha ca hb cb m s).trans
    (congrArg₂ (fun x y : ℂ => x + y) (pair_sub ha ca hb cb mg mr) (pair_smul a b k u))
  exact ⟨f.add t, (pair_add ha ca hb cb f t).trans
    (congrArg₂ (fun x y : ℂ => x + y) first (pair_smul a b l u))⟩

private theorem pair_shift_drifts {a : Space n → ℝ} {b : Phys → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) (cb : HasCompactSupport b)
    {f : P → ℂ} {v : ℂ} (hf : MemLp f 2 volume) (read : pair a b f = v)
    (X : Fin n → P → ℂ) (Y : Fin 3 → P → ℂ)
    (hx : ∀ i, MemLp (X i) 2 volume) (hy : ∀ j, MemLp (Y j) 2 volume) :
    pair a b (fun z => f z - (∑ i, X i z) - ∑ j, Y j z) =
      v - (∑ i, pair a b (X i)) - ∑ j, pair a b (Y j) := by
  have x : MemLp (fun z => ∑ i, X i z) 2 volume := memLp_finsetSum _ fun i _ => hx i
  have y : MemLp (fun z => ∑ j, Y j z) 2 volume := memLp_finsetSum _ fun j _ => hy j
  have h : MemLp (fun z => f z - ∑ i, X i z) 2 volume := hf.sub x
  have first := (pair_sub ha ca hb cb hf x).trans
    (congrArg₂ (fun p q : ℂ => p - q) read (pair_sum ha ca hb cb (f := X) hx))
  exact (pair_sub ha ca hb cb h y).trans
    (congrArg₂ (fun p q : ℂ => p - q) first (pair_sum ha ca hb cb (f := Y) hy))

private theorem shift_balance (C k l : ℝ) (m q gx gy vx vy g r : ℂ)
    (e : g = (gx + vx - k • m) + (gy + vy - l • m) + q + r) :
    q + C • m + gx + gy = g - r + k • m + (C + l) • m - vx - vy := by
  rw [e, add_smul]
  abel

set_option maxHeartbeats 600000 in
/-- The unshifted form on the left acquires exactly C. The commutator
and both principal drifts enter the source with negative signs. -/
theorem shift_energy (κ ζ C : ℝ) {a : Space n → ℝ} {b : Phys → ℝ}
    (ha : Continuous a) (ca : HasCompactSupport a) (hb : Continuous b) (cb : HasCompactSupport b)
    {u G R : P → ℂ} {dx : Fin n → P → ℂ} {dy : Fin 3 → P → ℂ}
    (hu : MemLp u 2 volume) (mx : ∀ i, MemLp (dx i) 2 volume)
    (my : ∀ j, MemLp (dy j) 2 volume) (mg : MemLp G 2 volume) (mr : MemLp R 2 volume)
    (q : P → ℂ) (eq : pair a b G = energy κ ζ a b u dx dy q + pair a b R) :
    pair a b q + C • pair a b u +
      (1 / 2 : ℝ) • (∑ i, pair (partX i a) b (dx i)) +
      (1 / 2 : ℝ) • (∑ j, pair a (partX j b) (dy j)) =
    pair a b (fun z => G z - R z + (κ ^ 2 / 2) • u z + (C + ζ ^ 2 / 2) • u z -
      (∑ i, liftDriftComponent κ i z.1 • dx i z) -
      ∑ j, liftDriftComponent ζ j z.2 • dy j z) := by
  let X := fun (i : Fin n) (z : P) => liftDriftComponent κ i z.1 • dx i z
  let Y := fun (j : Fin 3) (z : P) => liftDriftComponent ζ j z.2 • dy j z
  have hx (i) : MemLp (X i) 2 volume := radial_slot_mem measurable_fst (mx i) κ i
  have hy (j) : MemLp (Y j) 2 volume := radial_slot_mem measurable_snd (my j) ζ j
  have base := pair_shift_base (κ ^ 2 / 2) (C + ζ ^ 2 / 2) ha ca hb cb hu mg mr
  have result := pair_shift_drifts ha ca hb cb base.1 base.2 X Y hx hy
  have split := eq.trans (congrArg
    (fun z : ℂ => kinetic κ a b u dx + z + pair a b q + pair a b R)
    (kinetic_swap ζ a b u dy))
  exact (shift_balance C (κ ^ 2 / 2) (ζ ^ 2 / 2) (pair a b u) (pair a b q)
    ((1 / 2 : ℝ) • (∑ i, pair (partX i a) b (dx i)))
    ((1 / 2 : ℝ) • (∑ j, pair a (partX j b) (dy j)))
    (∑ i, pair a b (X i)) (∑ j, pair a b (Y j)) (pair a b G) (pair a b R) split).trans
    result.symm

end ThermalCrystals.Ground.TopZero
