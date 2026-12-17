import ThermalCrystals.Ground.LiftDifferenceTranslation

/-! # Cut a single ordered sequence of weak rows on a product chart -/

noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace BoundedContinuousFunction

namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity

abbrev Test (n : ℕ) := TestFunction (⊤ : Opens (Space n × Phys)) ℝ ⊤

variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "P" => Space n × Phys

def diff (a : P) (χ : Test n) : Test n :=
  ⟨fun z => fderiv ℝ χ z a, (χ.contDiff.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    χ.hasCompactSupport.fderiv_apply ℝ _,fun _ _ => trivial⟩

private theorem second (a b : P) (χ : Test n) : diff a (diff b χ) = diff b (diff a χ) := by
  ext z
  have calcD (v w : P) :
      fderiv ℝ (fun y => fderiv ℝ χ y w) z v = fderiv ℝ (fderiv ℝ χ) z v w := by
    rw [fderiv_clm_apply ((χ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const _)]
    simp
  change fderiv ℝ (fun y => fderiv ℝ χ y b) z a = fderiv ℝ (fun y => fderiv ℝ χ y a) z b
  rw [calcD,calcD]
  exact ((χ.contDiff.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq a b

/-- Equality on tests supplies the mixed weak derivative square. -/
theorem diff_apply_comm (a b : P) (χ : Test n) (z : P) :
    fderiv ℝ (diff a χ) z b = fderiv ℝ (diff b χ) z a :=
  congrArg (fun ψ : Test n => ψ z) (second b a χ)

def derivs : List P → Test n → Test n
  | [], φ => φ
  | a::l, φ => diff a (derivs l φ)

private theorem derivs_comm (l : List P) (a : P) (φ : Test n) :
    derivs l (diff a φ) = diff a (derivs l φ) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [derivs,ih,derivs,second]

def tested (l : List P) (f : P → K) (φ : Test n) : K :=
  (-1 : ℝ)^l.length • ∫ z, derivs l φ z • f z

private theorem tested_insert (l r : List P) (a : P) (f : P → K) (φ : Test n) :
    tested (l ++ a::r) f φ = -tested (l ++ r) f (diff a φ) := by
  have eq : derivs (l ++ a::r) φ = derivs (l ++ r) (diff a φ) := by
    induction l with
    | nil => simpa only [List.nil_append,derivs] using (derivs_comm r a φ).symm
    | cons b l ih => simp only [List.cons_append,derivs,ih]
  have len : (l ++ a::r).length = (l ++ r).length + 1 := by simp [Nat.add_assoc]
  rw [tested,tested,eq,len,pow_succ,mul_smul,neg_one_smul,smul_neg]

def price (C : ℝ) : List P → Test n → ℝ
  | [], χ => ‖(χ : P →ᵇ ℝ)‖ * C
  | a::l, χ => price C l (diff a χ) + price C l χ

/-- Only the test derivatives use both orders of differentiation.
An edge of the input is a local identity in one direction. -/
def edge (O : Set P) (f g : P → K) (a : P) : Prop :=
  ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    (∫ z, fderiv ℝ φ z a • f z) = -∫ z, φ z • g z

def track (O : Set P) (C : ℝ) : List P → (P → K) → Prop
  | [], f => MemLp f 2 volume ∧ (eLpNorm f 2 volume).toReal ≤ C
  | a::l, f => track O C l f ∧ ∃ g, edge O f g a ∧ track O C l g

private theorem track_mem {O : Set P} {C : ℝ} {l : List P} {f : P → K}
    (h : track O C l f) : MemLp f 2 volume := by
  induction l with
  | nil => exact h.1
  | cons _ _ ih => exact ih h.1

private theorem test_int {f : P → K} (m : MemLp f 2 volume) (φ χ : Test n) :
    Integrable (fun z => (φ z * χ z) • f z) :=
  (m.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (φ.continuous.mul χ.continuous) φ.hasCompactSupport.mul_right

private theorem product (a : P) (l : List P) {f g : P → K}
    (mf : MemLp f 2 volume) {O : Set P} (h : edge O f g a)
    (χ : Test n) (sub : tsupport (⇑χ) ⊆ O) (φ : Test n) :
    tested (a::l) (fun z => χ z • f z) φ =
      tested l (fun z => diff a χ z • f z) φ + tested l (fun z => χ z • g z) φ := by
  let t := derivs l φ
  have e := h (fun z => t z * χ z) (t.contDiff.mul χ.contDiff) t.hasCompactSupport.mul_right
    (tsupport_mul_subset_right.trans sub)
  have eq : (∫ z, (diff a t z * χ z) • f z + (t z * diff a χ z) • f z) =
      -∫ z, (t z * χ z) • g z := by
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards with z
    rw [fderiv_fun_mul (t.contDiff.differentiable (by simp) z)
      (χ.contDiff.differentiable (by simp) z)]
    change (fderiv ℝ t z a * χ z) • f z + (t z * fderiv ℝ χ z a) • f z = _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, add_smul]
    <;> module
  rw [integral_add (test_int mf (diff a t) χ) (test_int mf t (diff a χ))] at eq
  have balance : -(∫ z, (diff a t z * χ z) • f z) =
      (∫ z, (t z * diff a χ z) • f z) + (∫ z, (t z * χ z) • g z) := by
    have eq' := congrArg Neg.neg eq
    rw [neg_neg] at eq'
    rw [← eq']
    abel
  unfold tested
  rw [List.length_cons,pow_succ,mul_smul,neg_one_smul,← smul_add]
  simp only [derivs,smul_smul]
  exact congrArg (fun x => (-1:ℝ)^l.length • x) balance


/-- All directional derivatives of a single localized representative,
at a cost depending only on the cutoff, the word and the row bound. -/
theorem cut_word {O : Set P} {C : ℝ} {l : List P} {f : P → K}
    (h : track O C l f) (χ : Test n) (sub : tsupport (⇑χ) ⊆ O) :
    ∃ v : Lp K 2 (volume : Measure P), ‖v‖ ≤ price C l χ ∧
      ∀ φ : Test n, (∫ z, φ z • v z) = tested l (fun z => χ z • f z) φ := by
  induction l generalizing f χ with
  | nil =>
    obtain ⟨mf,cap⟩ := h
    have m : MemLp (fun z => χ z • f z) 2 volume :=
      (χ.continuous.memLp_top_of_hasCompactSupport χ.hasCompactSupport volume).smul mf
    refine ⟨m.toLp _,?_,?_⟩
    · have b : ‖mf.toLp f‖ ≤ C := by rwa [Lp.norm_toLp]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left b (norm_nonneg (χ : P →ᵇ ℝ)))
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [m.coeFn_toLp,mf.coeFn_toLp] with z e a
      rw [e,a,norm_smul]
      exact mul_le_mul_of_nonneg_right ((χ : P →ᵇ ℝ).norm_coe_le_norm z) (norm_nonneg _)
    · intro φ
      simp only [tested,derivs,List.length_nil,pow_zero,one_smul]
      exact integral_congr_ae (m.coeFn_toLp.mono fun z e => congrArg (fun t => φ z • t) e)
  | cons a l ih =>
    obtain ⟨hf,g,step,hg⟩ := h
    have sd : tsupport (⇑(diff a χ)) ⊆ O := (tsupport_fderiv_apply_subset (f := ⇑χ) ℝ a).trans sub
    obtain ⟨v,nv,rv⟩ := ih (f := f) hf (diff a χ) sd
    obtain ⟨w,nw,rw'⟩ := ih (f := g) hg χ sub
    refine ⟨v+w,(norm_add_le _ _).trans (add_le_add nv nw),?_⟩
    intro φ
    have hi (u : Lp K 2 (volume : Measure P)) : Integrable (fun z => φ z • u z) :=
      ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        φ.continuous φ.hasCompactSupport
    rw [product a l (track_mem hf) step χ sub φ,← rv,← rw',← integral_add (hi v) (hi w)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add v w] with z e
    rw [e,Pi.add_apply,smul_add]

end ThermalCrystals.Ground.M1Tight
