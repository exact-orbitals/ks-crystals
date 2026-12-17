import ThermalCrystals.Ground.ColdLocalGain
import ThermalCrystals.Ground.MixedJetWord

/-! # Add the top X row to a mixed jet

All rows through X order p stay as given. The new Y identities follow by
commuting two derivatives of smooth tests, independently of both jet orders.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity M1Tight

variable {n q : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → K

/-- Complete a commuting square of local weak derivatives. -/
theorem interchange {O : Set Z} {a b : Z} {f g u v : Z → K}
    (fu : edge O f u a) (gv : edge O g v a) (fg : edge O f g b) :
    edge O u v b := by
  intro φ hs hc sub
  let t : Test n := ⟨φ, hs, hc, fun _ _ => trivial⟩
  have sub' (c : Z) : tsupport (⇑(diff c t)) ⊆ O :=
    (tsupport_fderiv_apply_subset (f := φ) ℝ c).trans sub
  have alongB := fg _ (diff a t).contDiff (diff a t).hasCompactSupport (sub' a)
  simp_rw [diff_apply_comm a b t] at alongB
  rw [fu _ (diff b t).contDiff (diff b t).hasCompactSupport (sub' b)] at alongB
  exact (neg_injective alongB).trans (gv φ hs hc sub)

private theorem yEdge {O : Set Z} {f : Z → K} {g : Fin 3 → Z → K}
    (h : HasMixedWeakGradientY f g) (j : Fin 3) : edge O f (g j) (ey j) := by
  intro φ hs hc _
  simpa [ey, EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq'] using
    h φ hs hc (EuclideanSpace.single j 1)

/-- Read an individual row with the same bound as the incoming jet. -/
theorem rowBound {p : ℕ} {D : ℝ} {U : Sheet} (kin : IsMixedSobolevJet p q U)
    (cap : mixedJetNormSq U p q ≤ D^2) {w : List (Fin n)} {v : List (Fin 3)}
    (hw : w.length ≤ p) (hv : v.length ≤ q) : (eLpNorm (U w v) 2 volume).toReal ≤ |D| := by
  have m := kin.memLp w v hw hv
  have eq : ‖m.toLp (U w v)‖^2 = ∫ z, ‖U w v z‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with z hz
    rw [hz]
  rw [Lp.norm_toLp] at eq
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (abs_nonneg _)).mp
  rw [eq, sq_abs]
  exact (mixedJetWord_normSq_le U w v hw hv).trans cap

/-- The last X derivatives, needed only against tests in O. -/
def LastEdges (O : Set Z) (p q : ℕ) (C : ℝ) (U : Sheet) : Prop :=
  ∀ v : List (Fin 3), v.length ≤ q → ∀ w : List (Fin n), w.length = p →
    ∃ h : Fin n → Z → K, ∀ j, MemLp (h j) 2 volume ∧
      (eLpNorm (h j) 2 volume).toReal ≤ C ∧ edge O (U w v) (h j) (ex j)

/-- Extend just the top order. A single cutoff then gives a global jet
whose bound is independent of the chosen local representatives. -/
theorem extend {p : ℕ} {O : Set Z} (χ : Test n) (sub : tsupport (⇑χ) ⊆ O)
    {C D : ℝ} {U : Sheet} (kin : IsMixedSobolevJet p q U)
    (cap : mixedJetNormSq U p q ≤ D^2) (top : LastEdges O p q C U) :
    let B := max |D| C
    let V := joint B χ (U [] [])
    IsMixedSobolevJet (p+1) q V ∧ mixedJetNormSq V (p+1) q ≤ budget B χ (p+1) q ∧
      V [] [] =ᵐ[volume] (fun z => χ z • U [] [] z) := by
  intro B V
  unfold LastEdges at top
  choose! H data using top
  let A : Sheet := fun w v => match w with
    | [] => U [] v
    | i :: t => if t.length = p then H v t i else U (i::t) v
  have old (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p) : A w v = U w v := by
    cases w with
    | nil => rfl
    | cons i t =>
      simp only [List.length_cons] at hw
      exact if_neg (by omega)
  have added (i : Fin n) (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length = p) :
      A (i::w) v = H v w i := if_pos hw
  have dx (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p) (hv : v.length ≤ q)
      (i : Fin n) : edge O (A w v) (A (i::w) v) (ex i) := by
    rw [old w v hw]
    rcases hw.eq_or_lt with h | h
    · rw [added i w v h]
      exact (data v hv w h i).2.2
    · rw [old (i::w) v (by simpa using h)]
      exact xEdge (kin.weakX w v h hv) i
  refine localize (p := p+1) (q := q) (C := B) χ sub A ?_
    (fun w hw => dx w [] (by omega) (by simp)) ?_
  · intro w v hw hv
    by_cases low : w.length ≤ p
    · rw [old w v low]
      exact ⟨kin.memLp w v low hv, (rowBound kin cap low hv).trans (le_max_left _ _)⟩
    cases w with
    | nil => simp at low
    | cons i t =>
      simp only [List.length_cons] at hw low
      have ht : t.length = p := by omega
      rw [added i t v ht]
      have h := data v hv t ht i
      exact ⟨h.1, h.2.1.trans (le_max_right _ _)⟩
  · intro w v hw hv k
    by_cases low : w.length ≤ p
    · rw [old w v low, old w (k::v) low]
      exact yEdge (kin.weakY w v low hv) k
    cases w with
    | nil => simp at low
    | cons i t =>
      have ht : t.length ≤ p := by simpa using hw
      refine interchange (dx t v ht hv.le i) (dx t (k::v) ht (by simpa using hv) i) ?_
      rw [old t v ht, old t (k::v) ht]
      exact yEdge (kin.weakY t v ht hv) k

end ThermalCrystals.Ground.ColdGain
