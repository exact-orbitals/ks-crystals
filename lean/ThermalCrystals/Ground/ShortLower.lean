import ThermalCrystals.Ground.OriginDataLocal
import ThermalCrystals.Ground.ShortTaylorField
import ThermalCrystals.Ground.ShortTaylorTest
import ThermalCrystals.Ground.ShortLowRead
import ThermalCrystals.Ground.TheoremJBSourceExpand

/-! The angular Taylor modes with j + e = q have no residual radial power.
The two tests share their index and angular factor. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin
namespace JOrigin

abbrev LowerModes (k : ℕ) :=
  Σ j : Fin k, Σ _ι : Fin (j.val+1) → Fin 3, Fin (2*(k-(j.val+1))+1)

abbrev Slot (k : ℕ) := Fin (Fintype.card (LowerModes k))

def mode (k : ℕ) (i : Slot k) : LowerModes k := (Fintype.equivFin _).symm i

def lowerDegree (k : ℕ) (i : Slot k) : ℕ := k - ((mode k i).1.val + 1)

/-- Signed for the source. The displacement has the opposite sign. -/
def signedWeight (k : ℕ) (b : Fin (2*k+1)) (i : Slot k) : ℂ :=
  let x := mode k i
  let w : ℝ := (Nat.factorial (x.1.val+1) : ℝ)⁻¹ * theoremJ_coupling k b x.2.1 (lowerDegree k i) x.2.2
  Neg.neg (w : ℂ)

abbrev DerivField := (j : ℕ) → (Fin j → Fin 3) → Phys → ℂ

def TailRows.withLower {k : ℕ} {ζ L : ℝ} (A : TailRows k ζ L) (b : Fin (2*k+1))
    (G : DerivField) {C : ℝ} (_nn : 0 ≤ C) (cont : ∀ j ι, Continuous (G j ι))
    (step : ∀ j ι y, ‖G j ι y - G j ι 0‖ ≤ C * ‖y‖) :
    ReceiverRows k (lowerDegree k) (lowerDegree k) ζ L where
  toTailRows := A
  c₀ := signedWeight k b
  e₀_le := fun _ => Nat.sub_le _ _
  p₁ := fun i y => signedWeight k b i * G _ (mode k i).2.1 y
  e₁_le := fun _ => Nat.sub_le _ _
  Cp := (∑ i : Slot k, ‖signedWeight k b i‖) * C
  p₁_cont := fun i => continuous_const.mul (cont _ (mode k i).2.1)
  p₁_lip := by
    intro i y
    rw [← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul (Finset.single_le_sum (f := fun j => ‖signedWeight k b j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (step _ _ y)
      (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

end JOrigin
namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "degL" => lowerDegree T.q

def lowerColumn (j : ℕ) (i : Slot T.q) (z : Chart T.q) : T.TestColumn j :=
  (T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R (degL i) (mode T.q i).2.2 ‖z.1‖ z.2

def lowerSource (green : T.TestGreen) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  (∑ i : Slot T.q, signedWeight T.q b i *
    (∫ p, (T.lowerCoeff green j _ (mode T.q i).2.1 p.2.2.2 : ℂ) *
       (star (ξ p) * T.lowerColumn j i z p) ∂columnMeasure' S(j) (M.q * T.seq.size j ^ 3 - 2))) +
  ∑ i : Slot T.q, signedWeight T.q b i *
    (pairCoeff (S(j).lift (green j).value) (R-c) z.2 _ (mode T.q i).2.1 : ℂ) *
      inner ℂ ξ (T.lowerColumn j i z)

def lowerAction (green : T.TestGreen) (s : ℝ) {φ : ℕ → ℕ} (Ξ : ∀ n, T.TestColumn (φ n))
    (θ : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ i : Slot T.q,
      ⇑(T.lowerTest green s (φ (θ n)) (Ξ (θ n)) _ (mode T.q i).2.1)
        =ᵐ[columnMeasure' S(φ (θ n)) (M.q * T.seq.size (φ (θ n)) ^ 3 - 2)]
      fun p => (T.lowerCoeff green (φ (θ n)) _ (mode T.q i).2.1 p.2.2.2 : ℂ) * Ξ (θ n) p

def lowerReps (green : T.TestGreen) (s : ℝ) {φ : ℕ → ℕ} (Ξ : ∀ n, T.TestColumn (φ n))
    {L : ℝ} (v w : ∀ i : Slot T.q, Row (degL i) L) (θ : ℕ → ℕ) : Prop :=
  ∀ i : Slot T.q, ∀ n,
    (v i).u (θ n) =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ (θ n))).twoHoleTestedScalar (T.two (φ (θ n))) c R (degL i)
        (mode T.q i).2.2 (T.lowerTest green s _ (Ξ (θ n)) _ (mode T.q i).2.1) ∧
    (w i).u (θ n) =ᵐ[volume.restrict (ball 0 L)]
      (T.seq.ensemble (φ (θ n))).twoHoleTestedScalar (T.two (φ (θ n))) c R (degL i)
        (mode T.q i).2.2 (Ξ (θ n))

/-- Both measured families are read on the same chart. The integral uses
the physical derivative even before one checks the square-integrable test. -/
theorem lower_limit {green : T.TestGreen} {s : ℝ} {φ θ : ℕ → ℕ}
    {Ξ : ∀ n, T.TestColumn (φ n)} {L : ℝ} {rows : ∀ t, Row (degree T.q degL degL t) L}
    {a : Limits T.q degL degL} (conv : ∀ t, (rows t).Limit θ (a t))
    (rep : T.lowerReps green s Ξ (fun i => rows (.inr (.inr (.inl i))))
      (fun i => rows (.inr (.inr (.inr i)))) θ)
    (act : T.lowerAction green s Ξ θ)
    (A : TailRows T.q (M.charge T.p.1) L) (b : Fin (2*T.q+1))
    (G : DerivField) {C : ℝ} (nn : 0 ≤ C) (cont : ∀ j ι, Continuous (G j ι))
    (step : ∀ j ι y, ‖G j ι y - G j ι 0‖ ≤ C * ‖y‖)
    (coef : ∀ i : Slot T.q, ∀ y : Phys, ‖y‖ ≤ L → Tendsto (fun n =>
      (pairCoeff (S(φ (θ n)).lift (green (φ (θ n))).value) (R-c) y _ (mode T.q i).2.1 : ℂ))
      atTop (𝓝 (G _ (mode T.q i).2.1 y))) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      Tendsto (fun n => T.lowerSource green (φ (θ n)) (Ξ (θ n)) b z) atTop
        (𝓝 ((A.withLower b G nn cont step).lower a z)) := by
  have h₀ (i : Slot T.q) := T.read_low (φ := fun n => φ (θ n)) (d := degL i)
    (conv (.inr (.inr (.inl i)))) (mode T.q i).2.2
    (fun n => T.lowerTest green s _ (Ξ (θ n)) _ (mode T.q i).2.1) (fun n => (rep i n).1)
  have h₁ (i : Slot T.q) := T.read_low (φ := fun n => φ (θ n)) (d := degL i)
    (conv (.inr (.inr (.inr i)))) (mode T.q i).2.2 (fun n => Ξ (θ n)) (fun n => (rep i n).2)
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_all_iff.mpr h₀,ae_all_iff.mpr h₁]
    with z hz at₀ at₁
  have hy := (norm_snd_le z).trans (mem_ball_zero_iff.mp hz).le
  unfold lowerSource ReceiverRows.lower
  refine Tendsto.add (tendsto_finsetSum _ fun i _ => ?_) (tendsto_finsetSum _ fun i _ => ?_)
  · refine ((at₀ i).const_mul (signedWeight T.q b i)).congr' ?_
    filter_upwards [act] with n hn
    exact congrArg (fun v => signedWeight T.q b i * v) (T.inner_lowerTest (hn i) _)
  · exact ((coef i z.2 hy).const_mul (signedWeight T.q b i)).mul (at₁ i)

end CFinalGDRetained
end ThermalCrystals.Ground
