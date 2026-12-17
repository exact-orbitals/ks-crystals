import ThermalCrystals.Ground.ShortBand

/-! Compactness of the whole finite Taylor polynomial in an auxiliary chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- Keep the bounded gate from the physical Taylor expansion. -/
def auxModes (green : T.TestGreen) (j : ℕ) (x : T.TestColumn j) (Cm : ℝ)
    (γ : (t : ℕ) → (Fin t → Fin 3) → SectorConfig N(j) → ℝ)
    (d : ℕ) (b : Fin (2*d+1)) (m : ℕ) (z : Chart d) : ℂ :=
  ∑ t ∈ Finset.range (m+1), ∑ ι : Fin t → Fin 3,
    ∑ e ∈ Finset.range (t+d+1), ∑ i : Fin (2*e+1),
    (((t.factorial : ℝ)⁻¹ * theoremJ_coupling d b ι e i * ‖z.1‖^(t+e-d) : ℝ) : ℂ) *
      coeffTerm x Cm γ (pairCoeff (S(j).lift (green j).value) (R-c) z.2) t ι
        ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R e i ‖z.1‖ z.2)

private theorem gate_axisTest {s U : ℝ} {j : ℕ} {x : T.TestColumn j}
    (test : T.axisTest s U j x) {g : ColumnIndex' N(j) → ℝ}
    (hg : BddSymbol g) (bound : ∀ p, |g p| ≤ 1) :
    T.axisTest s U j (spectatorMul' S(j) N(j) g x) := by
  constructor
  · have h := (spectatorMul' S(j) N(j) g).le_of_opNorm_le
      (norm_spectatorMul'_le hg.meas zero_le_one bound) x
    rw [one_mul] at h
    exact h.trans test.1
  · let f := twoHoleSmooth (cellPoint S(j) c) (cellPoint S(j) R)
      (2*s/(T.seq.size j : ℝ)) N(j)
    have hf : BddSymbol f :=
      ⟨measurable_twoHoleSmooth _ _ _ _,1,abs_twoHoleSmooth_le _ _ _ _⟩
    exact (spectatorMul'_comm hf hg x).trans (congrArg (spectatorMul' S(j) N(j) g) test.2)

/-- The extra quadratic factor matches the normalization in `Band`.
The degree bound puts every term without a positive power in the low range. -/
theorem aux_band {green : T.TestGreen} {s L ρ U C Cm : ℝ} {φ : ℕ → ℕ}
    {x : ∀ n, T.TestColumn (φ n)} {d m : ℕ} (hd : d ≤ T.q) (hm : m ≤ T.q+8)
    (fit : L ≤ ρ)
    (low : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
      let E := T.seq.ensemble (φ n)
      let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
      ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
      ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η)
    (hs : 0 < s) (hL : 0 < L) (lift : T.liftEnergy s L φ)
    (test : ∀ᶠ n in atTop, T.axisTest s U (φ n) (x n))
    (γ : ∀ n t, (Fin t → Fin 3) → SectorConfig N(φ n) → ℝ)
    (gate : ∀ᶠ n in atTop, ∀ t ι, BddSymbol (fun p : ColumnIndex' N(φ n) => γ n t ι p.2.2.2) ∧
      ∀ q, |γ n t ι q| ≤ 1)
    (b : Fin (2*d+1)) (G : (j : ℕ) → (Fin j → Fin 3) → Phys → ℂ)
    (nn : 0 ≤ C) (cG : ∀ j ι, Continuous (G j ι))
    (lG : ∀ j ι y, ‖G j ι y - G j ι 0‖ ≤ C * ‖y‖)
    (lim : ∀ j : ℕ, 1 ≤ j → j ≤ T.q+8 → ∀ (ι : Fin j → Fin 3) (y : Phys), ‖y‖ ≤ L →
      Tendsto (fun n => (pairCoeff (S(φ n).lift (green (φ n)).value) (R-c) y j ι : ℂ))
        atTop (𝓝 (G j ι y))) :
    Band L (fun n z => ((‖z.1‖^2 : ℝ) : ℂ) * T.auxModes green (φ n) (x n) Cm (γ n) d b m z) := by
  classical
  simp only [auxModes, Finset.mul_sum]
  refine Band.sum _ fun t ht => Band.sum _ fun ι _ =>
    Band.sum _ fun e he => Band.sum _ fun i _ => ?_
  rw [Finset.mem_range] at ht he
  by_cases zero : t = 0
  · simp only [coeffTerm,ite_eq_left zero,mul_zero]
    exact Band.zero
  have pos : 1 ≤ t := by omega
  have up : t ≤ T.q+8 := by omega
  have wide : e ≤ 2*T.q+8 := by omega
  let k := t+e-d
  have many : e > T.q → 4 ≤ 2+k := by unfold k; omega
  let V := fun n (z : Chart d) =>
    (T.seq.ensemble (φ n)).twoHoleHarmonicCoeff (T.two (φ n)) c R e i ‖z.1‖ z.2
  let w := (t.factorial : ℝ)⁻¹ * theoremJ_coupling d b ι e i
  let a := fun z : Chart d => ((w * ‖z.1‖^k : ℝ) : ℂ)
  have term (X : ∀ n, T.TestColumn (φ n))
      (fixed : ∀ᶠ n in atTop, T.axisTest s U (φ n) (X n)) :
      Band L (fun n z => ((‖z.1‖^2 : ℝ) : ℂ) * (a z * inner ℂ (X n) (V n z))) := by
    refine (T.harmonic_band d fit low hs hL lift wide i w (2+k) (by omega)
      many X fixed).congr fun n z => ?_
    change ((w * ‖z.1‖^(2+k) : ℝ) : ℂ) * inner ℂ (X n) (V n z) = _
    unfold a
    rw [pow_add]
    simp only [Complex.ofReal_mul]
    ring
  let p := fun n y => (pairCoeff (S(φ n).lift (green (φ n)).value) (R-c) y t ι : ℂ)
  let X := fun n => spectatorMul' S(φ n) N(φ n)
    (fun q => γ n t ι q.2.2.2) (x n)
  have fixed : ∀ᶠ n in atTop, T.axisTest s U (φ n) (X n) := by
    filter_upwards [test,gate] with n ht hg
    exact T.gate_axisTest ht (hg t ι).1 (fun q => (hg t ι).2 q.2.2.2)
  have tagged := (term X fixed).weight Cm 0
  have bare := (term x test).pair p (G t ι) nn (cG t ι) (lG t ι) (lim t pos up ι)
  refine (tagged.add bare).congr fun n z => ?_
  simp only [coeffTerm,ite_eq_right zero,pow_zero,Complex.ofReal_one,mul_one]
  change _ = ((‖z.1‖^2 : ℝ) : ℂ) * (a z *
    ((Cm : ℂ) * inner ℂ (X n) (V n z) + p n z.2 * inner ℂ (x n) (V n z)))
  ring

end ThermalCrystals.Ground.CFinalGDRetained
