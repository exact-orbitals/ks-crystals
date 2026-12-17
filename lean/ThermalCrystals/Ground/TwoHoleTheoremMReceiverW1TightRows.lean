import ThermalCrystals.Ground.SobolevTraceMixed
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightTest

/-! # A compatible mixed jet from local rows ordered X first, then y -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity
open private tested_insert from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightTest

variable {n p q : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "P" => Space n × Phys
local notation "Jet" => List (Fin n) → List (Fin 3) → P → K

def ex (i : Fin n) : P := (EuclideanSpace.single i 1,0)
def ey (j : Fin 3) : P := (0,EuclideanSpace.single j 1)

def dirs (w : List (Fin n)) (v : List (Fin 3)) : List P := w.map ex ++ v.map ey

private theorem tracks {O : Set P} {C : ℝ} (F : Jet)
    (m : ∀ w v, w.length ≤ p → v.length ≤ q →
      MemLp (F w v) 2 volume ∧ (eLpNorm (F w v) 2 volume).toReal ≤ C)
    (dx : ∀ w, w.length < p → ∀ i, edge O (F w []) (F (i::w) []) (ex i))
    (dy : ∀ w v, w.length ≤ p → v.length < q → ∀ j, edge O (F w v) (F w (j::v)) (ey j))
    (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p) (hv : v.length ≤ q) :
    track O C (dirs w v) (F [] []) := by
  have yr (b : List (Fin n)) (hb : b.length ≤ p) :
      ∀ (t r : List (Fin 3)), t.length + r.length ≤ q →
        track O C (t.map ey) (F b r) := by
    intro t
    induction t with
    | nil =>
      intro r h
      exact m b r hb (by simpa using h)
    | cons j t ih =>
      intro r h
      simp only [List.length_cons] at h
      exact ⟨ih r (by omega),F b (j::r),dy b r hb (by omega) j,
        ih (j::r) (by simp only [List.length_cons]; omega)⟩
  suffices h : ∀ (t b : List (Fin n)), t.length + b.length ≤ p →
      track O C (dirs t v) (F b []) from h w [] (by simpa using hw)
  intro t
  induction t with
  | nil =>
    intro b h
    exact yr b (by simpa using h) v [] (by simpa using hv)
  | cons i t ih =>
    intro b h
    simp only [List.length_cons] at h
    exact ⟨ih b (by omega),F (i::b) [],dx b (by omega) i,
      ih (i::b) (by simp only [List.length_cons]; omega)⟩

private theorem axes {m : ℕ} (A : Space m →L[ℝ] P)
    {f : P → K} {g : Fin m → P → K}
    (mf : MemLp f 2 volume) (mg : ∀ i, MemLp (g i) 2 volume)
    (h : ∀ i (φ : Test n), (∫ z, φ z • g i z) =
      -∫ z, diff (A (EuclideanSpace.single i 1)) φ z • f z)
    (φ : P → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Space m) :
    (∫ z, fderiv ℝ φ z (A v) • f z) = -∫ z, φ z • ∑ i, v i • g i z := by
  let ψ : Test n := ⟨φ,hs,hc,fun _ _ => trivial⟩
  let d := fun i => diff (A (EuclideanSpace.single i 1)) ψ
  have lin (z : P) : fderiv ℝ φ z (A v) = ∑ i, v i * d i z := by
    have sum : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v).symm
    conv_lhs => rw [sum,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]
    <;> rfl
  have hi (u : P → K) (mu : MemLp u 2 volume) (t : Test n) (i : Fin m) :
      Integrable (fun z => v i • t z • u z) :=
    ((mu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      t.continuous t.hasCompactSupport).smul _
  have left (z : P) : fderiv ℝ φ z (A v) • f z = ∑ i, v i • d i z • f z := by
    rw [lin,Finset.sum_smul]
    simp only [smul_smul]
  have right (z : P) : φ z • (∑ i, v i • g i z) = ∑ i, v i • ψ z • g i z := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm (φ z) (v i) (g i z)
  simp_rw [left,right]
  rw [integral_finsetSum _ (fun i _ => hi f mf (d i) i),
    integral_finsetSum _ (fun i _ => hi (g i) (mg i) ψ i),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul,integral_smul,h i ψ,smul_neg,neg_neg]

/-- The row count and price are independent of the carrier and the
cell. Each ordered pair of words occurs once. -/
def cost (C : ℝ) (χ : Test n) : ℕ → ℕ → List (Fin n) → List (Fin 3) → ℝ
  | 0,0,w,v => price C (dirs w v) χ ^ 2
  | 0,b+1,w,v => ∑ j, cost C χ 0 b w (j::v)
  | a+1,b,w,v => ∑ i, cost C χ a b (i::w) v

def budget (C : ℝ) (χ : Test n) (p q : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (q+1), cost C χ a b [] []

private theorem budget_bound (F : Jet) (C : ℝ) (χ : Test n)
    (h : ∀ w v, w.length ≤ p → v.length ≤ q →
      (∫ z, ‖F w v z‖^2) ≤ price C (dirs w v) χ ^ 2) :
    mixedJetNormSq F p q ≤ budget C χ p q := by
  suffices h' : ∀ a b w v, a + w.length ≤ p → b + v.length ≤ q →
      mixedJetIntegral F a b w v ≤ cost C χ a b w v by
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
      h' a b [] [] (by simpa using Finset.mem_range.mp ha) (by simpa using Finset.mem_range.mp hb)
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero =>
      intro w v hw hv
      rw [mixedJetIntegral, cost]
      exact h w v (by simpa using hw) (by simpa using hv)
    | succ b ih =>
      intro w v hw hv
      rw [mixedJetIntegral,cost]
      exact Finset.sum_le_sum fun j _ => ih w (j::v) hw (by simp only [List.length_cons]; omega)
  | succ a ih =>
    intro b w v hw hv
    rw [mixedJetIntegral,cost]
    exact Finset.sum_le_sum fun i _ => ih b (i::w) v (by simp only [List.length_cons]; omega) hv

open Classical in
private def selectRow (C : ℝ) (χ : Test n) (f : P → K) (l : List P) :
    Lp K 2 (volume : Measure P) :=
  if h : ∃ u : Lp K 2 (volume : Measure P), ‖u‖ ≤ price C l χ ∧
      ∀ φ : Test n, (∫ z, φ z • u z) = tested l (fun z => χ z • f z) φ then
    h.choose else 0

/-- The same row is selected independently of the rectangle in which
it is requested. In particular the two kinetic rectangles overlap literally. -/
def joint (C : ℝ) (χ : Test n) (f : P → K) : Jet :=
  fun w v => ⇑(selectRow C χ f (dirs w v))

set_option maxHeartbeats 950000 in
/-- No X derivative on the last receiver row is assumed. Commutation
on smooth test functions supplies that side of the rectangle. -/
theorem localize {O : Set P} {C : ℝ} (χ : Test n) (sub : tsupport (⇑χ) ⊆ O) (F : Jet)
    (m : ∀ w v, w.length ≤ p → v.length ≤ q →
      MemLp (F w v) 2 volume ∧ (eLpNorm (F w v) 2 volume).toReal ≤ C)
    (dx : ∀ w, w.length < p → ∀ i, edge O (F w []) (F (i::w) []) (ex i))
    (dy : ∀ w v, w.length ≤ p → v.length < q → ∀ j, edge O (F w v) (F w (j::v)) (ey j)) :
    let U := joint C χ (F [] [])
    IsMixedSobolevJet p q U ∧ mixedJetNormSq U p q ≤ budget C χ p q ∧
      U [] [] =ᵐ[volume] (fun z => χ z • F [] [] z) := by
  intro U
  let root := fun z => χ z • F [] [] z
  let u := fun w v => selectRow C χ (F [] []) (dirs w v)
  have hu (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p) (hv : v.length ≤ q) :
      ‖u w v‖ ≤ price C (dirs w v) χ ∧
      ∀ φ : Test n, (∫ z, φ z • u w v z) = tested (dirs w v) root φ := by
    have h := cut_word (tracks F m dx dy w v hw hv) χ sub
    unfold u selectRow
    rw [dif_pos h]
    exact h.choose_spec
  refine ⟨⟨fun w v _ _ => Lp.memLp (u w v),?_,?_⟩,budget_bound U C χ ?_,?_⟩
  · intro w v hw hv
    refine axes (ContinuousLinearMap.inl ℝ (Space n) Phys) (Lp.memLp (u w v))
      (fun i => Lp.memLp (u (i::w) v)) ?_
    intro i φ
    have e := (hu (i::w) v (by simpa using hw) hv).2 φ
    exact e.trans ((tested_insert [] (dirs w v) (ex i) root φ).trans
      (congrArg Neg.neg ((hu w v hw.le hv).2 (diff (ex i) φ)).symm))
  · intro w v hw hv
    refine axes (ContinuousLinearMap.inr ℝ (Space n) Phys) (Lp.memLp (u w v))
      (fun i => Lp.memLp (u w (i::v))) ?_
    intro i φ
    have e := (hu w (i::v) hw (by simpa using hv)).2 φ
    exact e.trans ((tested_insert (w.map ex) (v.map ey) (ey i) root φ).trans
      (congrArg Neg.neg ((hu w v hw hv.le).2 (diff (ey i) φ)).symm))
  · intro w v hw hv
    have h := pow_le_pow_left₀ (norm_nonneg _) (hu w v hw hv).1 2
    rw [← real_inner_self_eq_norm_sq, L2.inner_def] at h
    change (∫ z, ‖(u w v) z‖ ^ 2) ≤ price C (dirs w v) χ ^ 2
    simpa only [real_inner_self_eq_norm_sq] using h
  · have r : MemLp root 2 volume :=
      (χ.continuous.memLp_top_of_hasCompactSupport χ.hasCompactSupport volume).smul
        (m [] [] (by simp) (by simp)).1
    apply ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp (u [] [])).locallyIntegrable (by norm_num)) (r.locallyIntegrable (by norm_num))
    intro φ hs hc
    let t : Test n := ⟨φ,hs,hc,fun _ _ => trivial⟩
    have e := (hu [] [] (by simp) (by simp)).2 t
    simp only [tested,dirs,List.map_nil,List.nil_append,List.length_nil,derivs,pow_zero,one_smul] at e
    exact e

end ThermalCrystals.Ground.M1Tight
