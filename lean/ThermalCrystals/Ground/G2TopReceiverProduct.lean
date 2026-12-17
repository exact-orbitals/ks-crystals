import ThermalCrystals.Ground.G1RungTwoFirstMixedShell
import ThermalCrystals.Ground.G1TailEulerReceiverJet

/-! # One and two receiver letters on the same paid dilation tower -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open ColumnEngine GroundCell
open private g1_paid_add_mass g1_paid_add_shell from ThermalCrystals.Ground.G1RungTwoFirstMixedShell

namespace G2Top
variable {S : Lattice} {n : ℕ}
local notation "K" => ColumnSpace' S n

/-- The receiver Leibniz sum is taken before applying dilation. In particular
the two middle terms are retained also for repeated letters. -/
def receiverTower (b : List (Fin 3) → ℕ → Phys × Phys → ColumnIndex' n → ℝ)
    (u : ℕ → List (Fin 3) → Phys × Phys → K) :
    ℕ → ℕ → ℕ → List (Fin 3) → Phys × Phys → K
  | 0, i, a, w, z => g1TailEulerReceiverProduct
      (fun v y => b v i (z.1,y)) (fun v y => u a v (z.1,y)) w z.2
  | j+1, i, a, w, z => receiverTower b u j i (a+1) w z + receiverTower b u j (i+1) a w z

private def Step (t s L : ℝ) (f g : Phys × Phys → K) :=
  let O := g1RungTwoAnnulus t
  let Y := ball (0 : Phys) s
  let μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y)
  (MemLp f 2 μ ∧ t ^ (-(3:ℝ)) * (∫ z, ‖f z‖^2 ∂μ) ≤ L^2) ∧
  (MemLp g 2 μ ∧ t ^ (-(3:ℝ)) * (∫ z, ‖g z‖^2 ∂μ) ≤ (2*L)^2) ∧
  ∀ᵐ y ∂(volume : Measure Phys).restrict Y, ConormalGenerator.dilation.WeakDerivativeOn O
    (fun x => f (x,y)) (fun x => g (x,y))

private theorem Step.twice {t s L : ℝ} {f g : Phys × Phys → K}
    (h : Step t s L f g) : Step t s (2*L) f g :=
  ⟨⟨h.1.1,h.1.2.trans (by nlinarith [sq_nonneg L])⟩,
    ⟨h.2.1.1,h.2.1.2.trans (by nlinarith [sq_nonneg L])⟩,h.2.2⟩

private theorem Step.add {t s L : ℝ} {f g u v : Phys × Phys → K}
    (h : Step t s L f g) (e : Step t s L u v) (ht : 0 < t) :
    Step t s (2*L) (fun z => f z + u z) (fun z => g z + v z) := by
  have hO : IsOpen (g1RungTwoAnnulus t) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  exact ⟨g1_paid_add_mass h.1.1 e.1.1 ht h.1.2 e.1.2,
    g1_paid_add_mass h.2.1.1 e.2.1.1 ht h.2.1.2 e.2.1.2,
    g1_paid_add_shell hO.measurableSet .dilation h.1.1 e.1.1 h.2.1.1 e.2.1.1 h.2.2 e.2.2⟩

/-- Add two receiver contributions, gathering the two column successors
and the two multiplier successors in the order of the dilation recursion. -/
private theorem add_parts {t s L : ℝ} (ht : 0 < t) {f g h u v w : Phys × Phys → K}
    (a : Step t s L f (fun z => g z + h z)) (b : Step t s L u (fun z => v z + w z)) :
    Step t s (2*L) (fun z => f z + u z) (fun z => (g z + v z) + (h z + w z)) := by
  have e : (fun z => (g z + v z) + (h z + w z)) = fun z => (g z + h z) + (v z + w z) := by
    funext z
    abel
  rw [e]
  exact a.add b ht

variable {f : Phys × Phys → ColumnSpace' S n} {j₀ d m N : ℕ} {rB sB ε C r s t D : ℝ}

/-- There is no shift of either 2B (`twoHole_conormal_tail_2B_statement`) order. Each summand uses the specified
receiver word and only the next dilation on that same word. -/
private theorem receiver_step
    (U : G1RungTwoRawRows f j₀ d rB sB ε C)
    (hrB : r ≤ rB) (hsB : s ≤ sB) (hr1 : r ≤ 1) (ht : 0 < t) (htr : t ≤ r/2)
    (hD : 0 ≤ D) {a : ℕ} (ha : a < j₀)
    (b q : Phys × Phys → ColumnIndex' n → ℝ)
    (H : G1RungTwoShellPair S n (g1RungTwoAnnulus t) (ball 0 s) (D*t^m) b q)
    (v : List (Fin 3)) (hv : v.length ≤ 2) :
    let u := fun j => U.row (List.replicate j .dilation) v
    Step t s ((D*(2*C)) * t^(((d+m : ℕ):ℝ)-ε))
      (fun z => spectatorMul' S n (b z) (u a z))
      (fun z => spectatorMul' S n (b z) (u (a+1) z) + spectatorMul' S n (q z) (u a z)) := by
  intro u
  let Y := ball (0 : Phys) s
  let O := g1RungTwoAnnulus t
  have hν : (volume : Measure Phys).restrict Y ≤ volume.restrict (ball 0 sB) :=
    Measure.restrict_mono (ball_subset_ball hsB) le_rfl
  have hμ : (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y) ≤
      volume.restrict (O ×ˢ ball (0 : Phys) sB) :=
    Measure.restrict_mono (Set.prod_mono Subset.rfl (ball_subset_ball hsB)) le_rfl
  have cost (j : ℕ) (hj : j ≤ j₀) :
      MemLp (u j) 2 (volume.restrict (O ×ˢ Y)) ∧
      t ^ (-(3:ℝ)) * (∫ z in O ×ˢ Y, ‖u j z‖^2) ≤ ((2*C) * t ^ ((d:ℝ)-ε))^2 := by
    obtain ⟨hm,hc⟩ := U.mass (List.replicate j .dilation) v
      (by simpa only [List.length_replicate] using hj) hv t ht (by linarith) (by linarith)
    refine ⟨hm.mono_measure hμ,le_trans ?_ hc⟩
    exact mul_le_mul_of_nonneg_left (integral_mono_measure hμ (.of_forall fun _ => sq_nonneg _)
      (hm.integrable_norm_pow two_ne_zero)) (Real.rpow_nonneg ht.le _)
  have h₀ := cost a ha.le
  have h₁ := cost (a+1) ha
  have hw := U.conormal (List.replicate a .dilation) v .dilation
    (by simpa only [List.length_replicate] using ha) hv t ht (by linarith)
  have hpow : t ^ (((d+m:ℕ):ℝ) - d) = t^m := by
    rw [Nat.cast_add,add_sub_cancel_left,Real.rpow_natCast]
  obtain ⟨hb,hb',hweak⟩ := @g1_mixed_shell_spectator_successor_holds S n inferInstance
    ConormalGenerator.dilation t (2*C) D ε ht hD d (d+m) Y measurableSet_ball
    (u a) (u (a+1)) b q h₀.1 h₁.1 h₀.2 h₁.2 H.measurable_base H.measurable_next H.bounded
    (fun z hz p => by rw [hpow]; exact H.cap z hz p) (by
      filter_upwards [ae_mono hν hw,H.matrix] with y hy hM
      refine ⟨?_,hM.1,?_⟩
      · simpa only [u,List.replicate_succ,g1RungTwoAnnulus] using hy
      · intro x hx e e'
        exact hM.2 x hx e e')
  refine ⟨hb,⟨hb'.1,hb'.2.trans_eq ?_⟩,hweak⟩
  rw [mul_assoc (2 : ℝ) (D*(2*C))]

/-- All three receiver orders use a single physical bound. At the top
Euler order the last successor provides the mass without an extra row. -/
theorem receiver_product
    (U : G1RungTwoRawRows f j₀ d rB sB ε C)
    (hrB : r ≤ rB) (hsB : s ≤ sB) (hr1 : r ≤ 1) (hN : N ≤ j₀)
    (ht : 0 < t) (htr : t ≤ r/2) (hD : 0 ≤ D)
    (b : List (Fin 3) → ℕ → Phys × Phys → ColumnIndex' n → ℝ)
    (hpair : ∀ w : List (Fin 3), w.length ≤ 2 → ∀ i < N,
      G1RungTwoShellPair S n (g1RungTwoAnnulus t) (ball 0 s) (D*t^m) (b w i) (b w (i+1))) :
    let u := fun a => U.row (List.replicate a .dilation)
    let W := receiverTower (S := S) (n := n) b u
    let Y := ball (0 : Phys) s
    let O := g1RungTwoAnnulus t
    let μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y)
    let L := (D*(2*C)) * t^(((d+m : ℕ):ℝ)-ε)
    ∀ (w : List (Fin 3)), w.length ≤ 2 → ∀ j i a : ℕ, j+i+a < N →
      (MemLp (W j i a w) 2 μ ∧
        t ^ (-(3:ℝ)) * (∫ z, ‖W j i a w z‖^2 ∂μ) ≤ (2^j * (8*L))^2) ∧
      (MemLp (W (j+1) i a w) 2 μ ∧
        t ^ (-(3:ℝ)) * (∫ z, ‖W (j+1) i a w z‖^2 ∂μ) ≤ (2^(j+1) * (8*L))^2) ∧
      ∀ᵐ y ∂(volume : Measure Phys).restrict Y, ConormalGenerator.dilation.WeakDerivativeOn O
        (fun x => W j i a w (x,y)) (fun x => W (j+1) i a w (x,y)) := by
  intro u W Y O μ L w hw
  have step : ∀ j i a : ℕ, j+i+a < N →
      Step t s (2^j * (8*L)) (W j i a w) (W (j+1) i a w) := by
    intro j
    induction j with
    | zero =>
      intro i a hia
      have hi : i < N := by omega
      have ha : a < j₀ := by omega
      have e (v z : List (Fin 3)) (hv : v.length ≤ 2) (hz : z.length ≤ 2) :=
        receiver_step U hrB hsB hr1 ht htr hD ha (b v i) (b v (i+1)) (hpair v hv i hi) z hz
      rw [pow_zero,one_mul,show 8*L = 2*(2*(2*L)) by ring]
      rcases w with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃,w⟩⟩⟩
      · exact (e [] [] (by simp) (by simp)).twice.twice.twice
      · exact (add_parts ht (e [] [b₁] (by simp) (by simp))
          (e [b₁] [] (by simp) (by simp))).twice.twice
      · exact add_parts ht (e [] [b₁,b₂] (by simp) (by simp)).twice.twice
          (add_parts ht (add_parts ht (e [b₁] [b₂] (by simp) (by simp))
            (e [b₂] [b₁] (by simp) (by simp))) (e [b₁,b₂] [] (by simp) (by simp)).twice)
      · simp at hw
    | succ j ih =>
      intro i a hia
      have e := (ih i (a+1) (by omega)).add (ih (i+1) a (by omega)) ht
      rw [pow_succ',mul_assoc]
      exact e
  intro j i a hia
  obtain ⟨h₁,h₂,h₃⟩ := step j i a hia
  refine ⟨h₁,⟨h₂.1,h₂.2.trans_eq ?_⟩,h₃⟩
  rw [pow_succ' (2:ℝ) j,mul_assoc]

end G2Top
end ThermalCrystals.Ground
