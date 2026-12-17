import ThermalCrystals.Ground.ShortLower
import ThermalCrystals.Ground.ShortOscSum
import ThermalCrystals.Ground.ShortSphereRead
import ThermalCrystals.Ground.ShortPairCap
import ThermalCrystals.Ground.ShortOscMode

/-! On the graph image, remove the same measured terms by sphere oscillation.
No limiting value of the entire image source is needed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport JOrigin

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "degL" => lowerDegree T.q

/-- The eventual test identity can be used before passing to spheres. -/
private theorem replace_tail {k : ℕ} {L : ℝ} {f g : ℕ → Chart k → ℂ}
    (h : ReceiverDifference L f) (eq : ∀ᶠ n in atTop, ∀ z, f n z = g n z) :
    ReceiverDifference L g := by
  obtain ⟨ok,full,osc⟩ := h
  refine ⟨ok,full,fun ε hε => ?_⟩
  filter_upwards [osc ε hε] with z hz
  intro good δ hδ
  filter_upwards [hz good δ hδ,eq] with n hn he
  rw [← funext he]
  exact hn

theorem lower_osc {green : T.TestGreen} {s L : ℝ} {φ θ : ℕ → ℕ}
    {Υ : ∀ n, T.TestColumn (φ n)} {Y : ∀ p : Bool × Slot T.q, Row (degL p.2) L}
    {a : ∀ p : Bool × Slot T.q, Chart (degL p.2) → ℂ}
    (hL : 0 < L) (cut : L < ‖R-c‖ / 2) (mono : StrictMono φ) (inc : StrictMono θ)
    (b : Fin (2*T.q+1)) (conv : ∀ p, (Y p).Limit θ (a p))
    (rep : T.lowerReps green s Υ (fun i => Y (false,i)) (fun i => Y (true,i)) θ)
    (act : T.lowerAction green s Υ θ) :
    ReceiverDifference L (fun n => T.lowerSource green (φ (θ n)) (Υ (θ n)) b) := by
  obtain ⟨B,nn,cap⟩ := T.lower_pair_cap T.q green (mono.comp inc) hL cut
  let w := signedWeight T.q b
  let f (i : Slot T.q) (n : ℕ) (z : Chart T.q) := inner ℂ
    (T.lowerTest green s _ (Υ (θ n)) _ (mode T.q i).2.1) (T.lowerColumn (φ (θ n)) i z)
  let g (i : Slot T.q) (n : ℕ) (y : Phys) := w i *
    (pairCoeff (S(φ (θ n)).lift (green (φ (θ n))).value) (R-c) y _ (mode T.q i).2.1 : ℂ)
  let v (i : Slot T.q) (n : ℕ) (z : Chart T.q) :=
    inner ℂ (Υ (θ n)) (T.lowerColumn (φ (θ n)) i z)
  have first (i : Slot T.q) : ReceiverDifference L (fun n z => w i * f i n z) := by
    refine receiver_mode hL ((conv (false,i)).scalar hL inc) (f i) (fun _ _ => w i)
      (norm_nonneg (w i)) (Eventually.of_forall fun _ y _ => ⟨le_rfl,?_⟩) ?_
    · rw [sub_self,norm_zero]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact T.low_sphere (φ := fun n => φ (θ n)) (d := degL i) (conv (false,i))
        (mode T.q i).2.2 (fun n => T.lowerTest green s _ (Υ (θ n)) _ (mode T.q i).2.1)
        (fun n => (rep i n).1) hL
  have second (i : Slot T.q) : ReceiverDifference L (fun n z => g i n z.2 * v i n z) := by
    refine receiver_mode hL ((conv (true,i)).scalar hL inc) (v i) (g i)
      (mul_nonneg (norm_nonneg (w i)) nn) ?_ ?_
    · filter_upwards [cap] with n hn
      intro y hy
      obtain ⟨h₁,h₂⟩ := hn _ (Nat.succ_pos _) (mode T.q i).1.isLt (mode T.q i).2.1 y hy
      dsimp only [g]
      rw [norm_mul,← mul_sub,norm_mul,mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left h₁ (norm_nonneg _),mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)⟩
    · exact T.low_sphere (φ := fun n => φ (θ n)) (d := degL i) (conv (true,i))
        (mode T.q i).2.2 (fun n => Υ (θ n)) (fun n => (rep i n).2) hL
  refine replace_tail ((receiver_sum _ first).add (receiver_sum _ second)) ?_
  filter_upwards [act] with n hn
  intro z
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  exact congrArg (fun x => w i * x) (T.inner_lowerTest (hn i) (T.lowerColumn _ i z))

end ThermalCrystals.Ground.CFinalGDRetained
