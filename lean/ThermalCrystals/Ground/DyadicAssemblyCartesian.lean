import ThermalCrystals.Ground.DyadicAssemblyRates
import ThermalCrystals.Ground.DyadicAssemblyWeak
import ThermalCrystals.Ground.DyadicAssemblyLog

/-! # The Cartesian derivative tower of a weak radial Euler tower -/

noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ENNReal Topology ContDiff
namespace ThermalCrystals.Ground.DyadicAssembly

variable {n p : ℕ} {R γ : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (u : ℕ → ℝ → H)

/-- The actual log-radius profiles of orders zero through p. Their squared physical
shell mass is bounded by C t^(n+2γ), exactly the normalized shell norm bound. -/
structure EulerTower (n p : ℕ) (R γ : ℝ) (u : ℕ → ℝ → H) : Prop where
  rate : ∀ j ≤ p, ShellBound R ((n:ℝ)+2*γ) (fun x : Space n => u j (Real.log ‖x‖))
  weak : ∀ j < p, HasLogShellDerivativeOn (Iio (Real.log R)) (u j) (u (j+1))

/-- Each term in a Cartesian derivative has one true Euler derivative and a homogeneous
scalar coefficient. Its Euler order never exceeds its Cartesian order. -/
structure Term (n k : ℕ) where
  factor : Symbol n k
  order : ℕ
  bounded : order ≤ k

namespace Term
variable {k : ℕ} (a : Term n k)

def val (x : Space n) : H := a.factor.val x • u a.order (Real.log ‖x‖)

def spatial (i : Fin n) : Term n (k+1) :=
  ⟨a.factor.coordinateDerivative i,a.order,Nat.le_succ_of_le a.bounded⟩

def euler (i : Fin n) : Term n (k+1) := ⟨a.factor.radial i,a.order+1,Nat.succ_le_succ a.bounded⟩

theorem shell (h : EulerTower n p R γ u) (hR : 0 < R) (hk : k ≤ p) :
    ShellBound R (((n:ℝ)+2*γ)-2*k) (a.val u) :=
  (h.rate a.order (a.bounded.trans hk)).symbol hR a.factor

variable {u}

private theorem rate_pos {k : ℕ} (hk : k ≤ p) (he : 0 < (n:ℝ)-2*p+2*γ) :
    0 < ((n:ℝ)+2*γ)-2*k := by have h := Nat.cast_le (α := ℝ).mpr hk; linarith

theorem on_ball (h : EulerTower n p R γ u) (hn : 0 < n) (hR : 0 < R) (hk : k ≤ p)
    (he : 0 < (n:ℝ)-2*p+2*γ) : MemLp (a.val u) 2 (volume.restrict (ball 0 R)) :=
  ((a.shell u h hR hk).memLp hn hR (rate_pos hk he)).mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)

private def inverseRadius (n : ℕ) : Symbol n 1 where
  val x := ‖x‖⁻¹
  smooth := (contDiffOn_id.norm ℝ (fun _ h => h)).inv (fun _ h => norm_ne_zero_iff.mpr h)
  scale := by intro t ht x; rw [norm_smul,Real.norm_of_nonneg ht.le,mul_inv_rev,pow_one,mul_comm]

theorem partialOn [CompleteSpace H] (h : EulerTower n p R γ u) (hn : 0 < n) (hR : 0 < R)
    (hk : k < p) (he : 0 < (n:ℝ)-2*p+2*γ) (i : Fin n) :
    PartialOn R i (a.val u) ((a.spatial i).val u + (a.euler i).val u) := by
  let j := a.order
  have hj : j < p := a.bounded.trans_lt hk
  let V := fun r => u j (Real.log r)
  let B := fun r => r⁻¹ • u (j+1) (Real.log r)
  let g := fun x : Space n => (x i / ‖x‖) • B ‖x‖
  have hv : MemLp (fun x : Space n => V ‖x‖) 2 (volume.restrict (ball 0 R)) := by
    have hh := (h.rate j hj.le).memLp hn hR (by linarith only [he, Nat.cast_nonneg (α := ℝ) p])
    exact hh.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hB : MemLp (fun x : Space n => B ‖x‖) 2 (volume.restrict (ball 0 R)) := by
    have hh := ((h.rate (j+1) hj).symbol hR (inverseRadius n)).memLp hn hR (rate_pos (k := 1) (by omega) he)
    exact hh.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have base : PartialOn R i (fun x : Space n => V ‖x‖) g := by
    intro φ hd hc hs h0
    cases n with
    | zero => omega
    | succ d =>
      have eqn := radial_weak_on_ball d hR hv hB (radial_derivative_of_log (h.weak j hj)) hd hc hs h0
        (EuclideanSpace.single i 1)
      simpa [g,PiLp.single_apply] using eqn
  have eqg : (fun x => a.factor.val x • g x) = (a.euler i).val u := by
    funext x
    dsimp [g,B,euler,Symbol.radial,val,j]
    simp only [smul_smul,div_eq_mul_inv,pow_two]
    congr 1
    ring
  have hg : MemLp (fun x => a.factor.val x • g x) 2 (volume.restrict (ball 0 R)) :=
    eqg ▸ (a.euler i).on_ball h hn hR hk he
  have w := base.symbol_product a.factor (a.on_ball h hn hR hk.le he)
    ((a.spatial i).on_ball h hn hR hk he) hg
  change PartialOn R i (a.val u) (fun x => (a.spatial i).val u x + a.factor.val x • g x) at w
  rw [← eqg]
  exact w

end Term

/-- Cartesian differentiation differentiates both the previous coefficient and its Euler profile. -/
def terms (n : ℕ) : (w : List (Fin n)) → List (Term n w.length)
  | [] => [⟨Symbol.one n,0,by simp⟩]
  | i::w => (terms n w).flatMap fun a => [a.spatial i,a.euler i]

def termSum {k : ℕ} (L : List (Term n k)) : Space n → H := (L.map (Term.val u)).sum

def jet (n : ℕ) (w : List (Fin n)) : Space n → H := termSum u (terms n w)

theorem jet_nil (x : Space n) : jet u n [] x = u 0 (Real.log ‖x‖) := by
  simp [jet,terms,termSum,Term.val,Symbol.one]

private theorem sum_rate {k : ℕ} (h : EulerTower n p R γ u) (hR : 0 < R)
    (hk : k ≤ p) (L : List (Term n k)) :
    ShellBound R (((n:ℝ)+2*γ)-2*k) (termSum u L) := by
  induction L with
  | nil => exact (by simpa only [termSum,List.map_nil,List.sum_nil] using ShellBound.zero (H := H) n R (((n:ℝ)+2*γ)-2*k))
  | cons a L ih =>
    simpa only [termSum,List.map_cons,List.sum_cons] using (a.shell u h hR hk).add ih hR

/-- The estimate for each genuine Cartesian derivative of the actual radial profile. -/
theorem jet_rate (h : EulerTower n p R γ u) (hR : 0 < R) (w : List (Fin n)) (hw : w.length ≤ p) :
    ShellBound R ((n:ℝ)-2*w.length+2*γ) (jet u n w) := by
  rw [show (n:ℝ)-2*w.length+2*γ = ((n:ℝ)+2*γ)-2*w.length by ring]
  exact sum_rate u h hR hw (terms n w)

private theorem sum_partial [CompleteSpace H] {k : ℕ} (h : EulerTower n p R γ u) (hn : 0 < n)
    (hR : 0 < R) (hk : k < p) (he : 0 < (n:ℝ)-2*p+2*γ) (i : Fin n) (L : List (Term n k)) :
    PartialOn R i (termSum u L) (termSum u (L.flatMap fun a => [a.spatial i,a.euler i])) := by
  have l2 {a : ℕ} (I : List (Term n a)) (ha : a ≤ p) :
      MemLp (termSum u I) 2 (volume.restrict (ball 0 R)) :=
    ((sum_rate u h hR ha I).memLp hn hR (by have h := Nat.cast_le (α := ℝ).mpr ha; linarith)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  induction L with
  | nil => simpa only [termSum,List.flatMap_nil,List.map_nil,List.sum_nil] using PartialOn.zero (H := H) R i
  | cons a L ih =>
    have one := a.partialOn h hn hR hk he i
    have both := one.add ih (a.on_ball h hn hR hk.le he) (l2 _ hk.le)
      (((a.spatial i).on_ball h hn hR hk he).add ((a.euler i).on_ball h hn hR hk he)) (l2 _ hk)
    simpa only [termSum,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,add_assoc] using both

/-- The preceding shell coefficients are the successive weak partials on every test
supported inside the punctured physical ball, with no classical differentiability input. -/
theorem jet_partial [CompleteSpace H] (h : EulerTower n p R γ u) (hn : 0 < n)
    (hR : 0 < R) (he : 0 < (n:ℝ)-2*p+2*γ) (w : List (Fin n)) (hw : w.length < p) (i : Fin n) :
    PartialOn R i (jet u n w) (jet u n (i::w)) :=
  sum_partial u h hn hR hw he i (terms n w)

end ThermalCrystals.Ground.DyadicAssembly
