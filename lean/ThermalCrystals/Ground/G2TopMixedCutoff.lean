import ThermalCrystals.Ground.G2TopReceiverExchange

/-! # Mixed cutoff from local X derivatives and the bottom receiver jet -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground
open DyadicAssembly
open private G2Top.dx_dy from ThermalCrystals.Ground.G2TopReceiverExchange

namespace G2Top
variable {n p q : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev Joint (n : ℕ) := Space n × Phys
private abbrev Table (n : ℕ) (K : Type*) := List (Fin n) → List (Fin 3) → Joint n → K
private abbrev Family (n : ℕ) (K : Type*) := (Joint n → ℝ) → Table n K

private def TestOn (U : Set (Joint n)) (χ : Joint n → ℝ) :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U

private theorem TestOn.dir {U : Set (Joint n)} {χ : Joint n → ℝ}
    (hχ : TestOn U χ) (a : Joint n) : TestOn U (fun z => fderiv ℝ χ z a) :=
  ⟨(hχ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hχ.2.1.fderiv_apply ℝ a,(tsupport_fderiv_apply_subset ℝ a).trans hχ.2.2⟩

private def Weak (a : Joint n) (f g : Joint n → K) :=
  MemLp f 2 volume ∧ MemLp g 2 volume ∧
    ∀ φ : Joint n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z, fderiv ℝ φ z a • f z) = -∫ z, φ z • g z

private theorem Weak.add {a : Joint n} {f g u v : Joint n → K}
    (h : Weak a f g) (k : Weak a u v) :
    Weak a (fun z => f z + u z) (fun z => g z + v z) := by
  refine ⟨h.1.add k.1,h.2.1.add k.2.1,?_⟩
  intro φ hd hc
  have A {w : Joint n → K} (hw : MemLp w 2 volume) :
      Integrable (fun z => fderiv ℝ φ z a • w z) :=
    (hw.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ a)
  have B {w : Joint n → K} (hw : MemLp w 2 volume) : Integrable (fun z => φ z • w z) :=
    (hw.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc
  simp only [smul_add,integral_add (A h.1) (A k.1),integral_add (B h.2.1) (B k.2.1),
    h.2.2 φ hd hc,k.2.2 φ hd hc,neg_add]

private theorem mul_mem {χ : Joint n → ℝ} (hd : Continuous χ) (hc : HasCompactSupport χ)
    {f : Joint n → K} (hf : MemLp f 2 volume) : MemLp (fun z => χ z • f z) 2 volume := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd
  exact hf.of_le_mul (hd.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun z => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _))

private theorem weak_cut {U : Set (Joint n)} {χ : Joint n → ℝ} (hχ : TestOn U χ)
    (a : Joint n) {f g : Joint n → K} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : ∀ φ : Joint n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, fderiv ℝ φ z a • f z) = -∫ z, φ z • g z) :
    Weak a (fun z => χ z • f z) (fun z => fderiv ℝ χ z a • f z + χ z • g z) := by
  have hD := hχ.dir a
  refine ⟨mul_mem hχ.1.continuous hχ.2.1 hf,
    (mul_mem hD.1.continuous hD.2.1 hf).add (mul_mem hχ.1.continuous hχ.2.1 hg),?_⟩
  intro φ hd hc
  have ht := h (fun z => φ z * χ z) (hd.mul hχ.1) hc.mul_right
    ((tsupport_mul_subset_right (f := φ) (g := χ)).trans hχ.2.2)
  let A := fun z => (fderiv ℝ φ z a * χ z) • f z
  let B := fun z => (φ z * fderiv ℝ χ z a) • f z
  let C := fun z => (φ z * χ z) • g z
  have ha : Integrable A := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (((hd.continuous_fderiv (by simp)).clm_apply continuous_const).mul hχ.1.continuous)
    (hc.fderiv_apply ℝ a).mul_right
  have hb : Integrable B := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (hd.continuous.mul hD.1.continuous) hc.mul_right
  have hg' : Integrable C := (hg.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    (hd.continuous.mul hχ.1.continuous) hc.mul_right
  have e : (∫ z, A z + B z) = -∫ z, C z := by
    convert ht using 1
    congr 1
    funext z
    rw [fderiv_fun_mul (hd.differentiable (by simp) z) (hχ.1.differentiable (by simp) z)]
    simp [A,B,add_smul,add_comm,mul_comm]
  simp only [smul_add,smul_smul]
  change (∫ z, A z) = -∫ z, B z + C z
  rw [integral_add ha hb,← add_eq_zero_iff_eq_neg] at e
  rw [integral_add hb hg',← add_eq_zero_iff_eq_neg,← add_assoc]
  exact e

/- The evaluation functional is linear in the family. Prepending a letter
acts on every leaf, including multiplicities of repeated letters. -/
private def evaluate (χ : Joint n → ℝ) :
    List (Fin n) → List (Fin 3) → Family n K → Joint n → K
  | [], [], F => F χ [] []
  | [], j::v, F => evaluate χ [] v (fun d w b z => F (dy j d) w b z + F d w (j::b) z)
  | i::w, v, F => evaluate χ w v (fun d a b z => F (dx i d) a b z + F d (i::a) b z)

private theorem evaluate_weak {U : Set (Joint n)} {χ : Joint n → ℝ} (hχ : TestOn U χ)
    (a : Joint n) : ∀ (w : List (Fin n)) (v : List (Fin 3)) (F G : Family n K),
    (∀ d, TestOn U d → ∀ u b, List.length u ≤ w.length → List.length b ≤ v.length →
      Weak a (F d u b) (G d u b)) →
    Weak a (evaluate χ w v F) (evaluate χ w v G)
  | [], [], F, G, h => by
    rw [evaluate,evaluate]
    exact h χ hχ [] [] le_rfl le_rfl
  | [], j::v, F, G, h => by
    rw [evaluate,evaluate]
    apply evaluate_weak hχ a [] v
    intro d hd u b hu hb
    exact (h (dy j d) (hd.dir _) u b hu (hb.trans (Nat.le_succ _))).add
      (h d hd u (j::b) hu (Nat.succ_le_succ hb))
  | i::w, v, F, G, h => by
    rw [evaluate,evaluate]
    apply evaluate_weak hχ a w v
    intro d hd u b hu hb
    exact (h (dx i d) (hd.dir _) u b (hu.trans (Nat.le_succ _)) hb).add
      (h d hd (i::u) b (Nat.succ_le_succ hu) hb)

/-- Ordered mixed Leibniz expansion with a single scalar chart cutoff. -/
def cutJet (χ : Space n × Phys → ℝ) (J : List (Fin n) → List (Fin 3) → Space n × Phys → K)
    (w : List (Fin n)) (v : List (Fin 3)) : Space n × Phys → K :=
  evaluate χ w v (fun d u b z => d z • J u b z)

@[simp] theorem cutJet_nil (χ : Space n × Phys → ℝ)
    (J : List (Fin n) → List (Fin 3) → Space n × Phys → K) (z : Space n × Phys) :
    cutJet χ J [] [] z = χ z • J [] [] z := by rw [cutJet,evaluate]

private theorem all_axes {m : ℕ} (A : Space m →L[ℝ] Joint n) {f : Joint n → K}
    {g : Fin m → Joint n → K} (hf : MemLp f 2 volume)
    (h : ∀ i, Weak (A (EuclideanSpace.single i 1)) f (g i))
    (φ : Joint n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Space m) :
    (∫ z, fderiv ℝ φ z (A v) • f z) = -∫ z, φ z • ∑ i, v i • g i z := by
  let d := fun i z => fderiv ℝ φ z (A (EuclideanSpace.single i 1))
  have ev : (∑ i, v i • EuclideanSpace.single i (1:ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  have ef (z) : fderiv ℝ φ z (A v) • f z = ∑ i, v i • (d i z • f z) := by
    conv_lhs => arg 1; rw [← ev]
    simp [d,Finset.sum_smul,smul_smul]
  have eg (z) : φ z • ∑ i, v i • g i z = ∑ i, v i • (φ z • g i z) := by
    simp only [Finset.smul_sum,smul_comm (φ z)]
  have idf (i) : Integrable (fun z => d i z • f z) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ _)
  have ig (i) : Integrable (fun z => φ z • g i z) :=
    ((h i).2.1.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc
  simp_rw [ef,eg]
  rw [integral_finsetSum Finset.univ (f := fun i z => v i • (d i z • f z)) (fun i _ => (idf i).smul (v i)),
    integral_finsetSum Finset.univ (f := fun i z => v i • (φ z • g i z)) (fun i _ => (ig i).smul (v i)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [integral_smul,d,(h i).2.2 φ hd hc,smul_neg]

private theorem mixed_of_axes {J : Table n K}
    (m₀ : MemLp (J [] []) 2 volume)
    (x : ∀ w v, List.length w < p → List.length v ≤ q → ∀ i : Fin n,
      Weak (EuclideanSpace.single i 1,0) (J w v) (J (i::w) v))
    (y₀ : ∀ v, List.length v < q → ∀ j : Fin 3,
      Weak (0,EuclideanSpace.single j 1) (J [] v) (J [] (j::v))) :
    IsMixedSobolevJet p q J := by
  have y : ∀ w v, List.length w ≤ p → List.length v < q → ∀ j : Fin 3,
      Weak (0,EuclideanSpace.single j 1) (J w v) (J w (j::v)) := by
    intro w
    induction w with
    | nil => exact fun v _ hv => y₀ v hv
    | cons i w ih =>
      intro v hw hv j
      have hwp : w.length < p := by simpa using hw
      have hx := x w v hwp hv.le i
      have hx' := x w (j::v) hwp (Nat.succ_le_of_lt hv) i
      refine ⟨hx.2.1,hx'.2.1,?_⟩
      intro φ hd hc
      have hdx : ContDiff ℝ ∞ (dx i φ) :=
        (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have hdy : ContDiff ℝ ∞ (dy j φ) :=
        (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      have A : (∫ z, dy j (dx i φ) z • J w v z) = -∫ z, dx i φ z • J w (j::v) z :=
        (ih v hwp.le hv j).2.2 _ hdx (hc.fderiv_apply ℝ _)
      have B : (∫ z, dx i (dy j φ) z • J w v z) = -∫ z, dy j φ z • J (i::w) v z :=
        hx.2.2 _ hdy (hc.fderiv_apply ℝ _)
      rw [← G2Top.dx_dy i j hd,B] at A
      exact (neg_injective A).trans (hx'.2.2 φ hd hc)
  have mem : ∀ w v, List.length w ≤ p → List.length v ≤ q → MemLp (J w v) 2 volume := by
    intro w v hw hv
    cases v with
    | nil =>
      cases w with
      | nil => exact m₀
      | cons i w => exact (x w [] (by simpa using hw) hv i).2.1
    | cons j v => exact (y w v hw (by simpa using hv) j).2.1
  refine ⟨mem,?_,?_⟩
  · intro w v hw hv
    exact all_axes (ContinuousLinearMap.inl ℝ (Space n) Phys) (g := fun i => J (i::w) v)
      (mem w v hw.le hv) (x w v hw hv)
  · intro w v hw hv
    exact all_axes (ContinuousLinearMap.inr ℝ (Space n) Phys) (g := fun j => J w (j::v))
      (mem w v hw hv.le) (y w v hw hv)

/-- Only the bottom y gradient is needed. Local X laws for the requested
receiver orders propagate the y equations, including the last X row. -/
theorem cutJet_mixed {U : Set (Space n × Phys)} {χ : Space n × Phys → ℝ}
    (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    {J : List (Fin n) → List (Fin 3) → Space n × Phys → K}
    (hm : ∀ w v, List.length w ≤ p → List.length v ≤ q → MemLp (J w v) 2 volume)
    (hx : ∀ w v, List.length w < p → List.length v ≤ q → ∀ i : Fin n,
      ∀ φ : Space n × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ z, dx i φ z • J w v z) = -∫ z, φ z • J (i::w) v z)
    (hy : ∀ v, List.length v < q → ∀ j : Fin 3,
      ∀ φ : Space n × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ z, dy j φ z • J [] v z) = -∫ z, φ z • J [] (j::v) z) :
    IsMixedSobolevJet p q (cutJet χ J) := by
  have test : TestOn U χ := ⟨hd,hc,hs⟩
  apply mixed_of_axes
  · have e : cutJet χ J [] [] = fun z => χ z • J [] [] z := funext (cutJet_nil χ J)
    rw [e]
    exact mul_mem hd.continuous hc (hm [] [] (Nat.zero_le _) (Nat.zero_le _))
  · intro w v hw hv i
    unfold cutJet
    conv => arg 3; rw [evaluate]
    apply evaluate_weak test
    intro d ht a b ha hb
    exact weak_cut ht (EuclideanSpace.single i 1,0)
      (hm a b (ha.trans hw.le) (hb.trans hv))
      (hm (i::a) b (Nat.succ_le_of_lt (lt_of_le_of_lt ha hw)) (hb.trans hv))
      (hx a b (lt_of_le_of_lt ha hw) (hb.trans hv) i)
  · intro v hv j
    unfold cutJet
    conv => arg 3; rw [evaluate]
    apply evaluate_weak test
    intro d ht a b ha hb
    have ea : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ha)
    subst a
    exact weak_cut ht (0,EuclideanSpace.single j 1)
      (hm [] b (Nat.zero_le _) (hb.trans hv.le))
      (hm [] (j::b) (Nat.zero_le _) (Nat.succ_le_of_lt (lt_of_le_of_lt hb hv)))
      (hy b (lt_of_le_of_lt hb hv) j)

end G2Top
end ThermalCrystals.Ground
