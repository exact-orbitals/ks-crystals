import ThermalCrystals.Ground.HilbertHardyIteration

/-! # Chart cutoffs on genuine weak Cartesian Sobolev jets -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

section FirstOrder
variable [NormedSpace ℝ H]

private theorem dir_eq_sum (χ : E n → ℝ) (x v : E n) :
    fderiv ℝ χ x v = ∑ i, v i * fderiv ℝ χ x (EuclideanSpace.single i (1:ℝ)) := by
  have h : v = ∑ i, v i • EuclideanSpace.single i (1:ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  conv_lhs => rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Weak Leibniz rule for a smooth scalar multiplier, proved by testing against the product.
Bounds and support of the multiplier enter only when one asks for global L² membership. -/
theorem HasHilbertWeakGradientN.smooth_smul {f : E n → H} {g : Fin n → E n → H}
    (hg : HasHilbertWeakGradientN f g) (hf : LocallyIntegrable f volume)
    (hgi : ∀ j, LocallyIntegrable (g j) volume) {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    HasHilbertWeakGradientN (fun x => χ x • f x) (fun j x =>
      (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ))) • f x + χ x • g j x) := by
  intro φ hφ hc v
  let d := fun (a : E n → ℝ) (x : E n) => fderiv ℝ a x v
  have hd (a : E n → ℝ) (ha : ContDiff ℝ ∞ a) : Continuous (d a) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have htest := hg (fun x => φ x * χ x) (hφ.mul hχ) hc.mul_right v
  let A := fun x => (d φ x * χ x) • f x
  let B := fun x => (φ x * d χ x) • f x
  let C := fun x => (φ x * χ x) • ∑ j, v j • g j x
  have hiA : Integrable A := hf.integrable_smul_left_of_hasCompactSupport
    ((hd φ hφ).mul hχ.continuous) (hc.fderiv_apply ℝ v).mul_right
  have hiB : Integrable B := hf.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul (hd χ hχ)) hc.mul_right
  have ht : ∫ x, A x + B x = -∫ x, C x := by
    convert htest using 1
    congr 1
    funext x
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
    simp [A,B,d, add_smul, add_comm, mul_comm]
  rw [integral_add hiA hiB] at ht
  have hs (x : E n) :
      φ x • ∑ j, v j • (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ)) • f x + χ x • g j x) =
        B x + C x := by
    simp only [B,C,d, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [dir_eq_sum]
    simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hl : (fun x => fderiv ℝ φ x v • χ x • f x) = A := by
    funext x
    exact smul_smul _ _ _
  simp_rw [hs]
  rw [hl]
  have hsum : LocallyIntegrable (fun x => ∑ j, v j • g j x) volume := by
    apply locallyIntegrable_finsetSum
    exact fun j _ => (hgi j).smul _
  have hiC : Integrable C := hsum.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul hχ.continuous) hc.mul_right
  rw [integral_add hiB hiC]
  rw [← add_eq_zero_iff_eq_neg] at ht ⊢
  rwa [← add_assoc]


end FirstOrder

variable [InnerProductSpace ℝ H]

private theorem mul_memLp {a : E n → ℝ} (ha : Continuous a) (hc : HasCompactSupport a)
    {u : E n → H} (hu : MemLp u 2 volume) : MemLp (fun x => a x • u x) 2 volume := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous ha
  exact hu.of_le_mul (ha.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

private theorem weak_add {u v : E n → H} {g h : Fin n → E n → H}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hh : ∀ j, MemLp (h j) 2 volume) (wu : HasHilbertWeakGradientN u g)
    (wv : HasHilbertWeakGradientN v h) :
    HasHilbertWeakGradientN (fun x => u x + v x) (fun j x => g j x + h j x) := by
  intro φ hd hc z
  have hA (f : E n → H) (hm : MemLp f 2 volume) : Integrable (fun x => (fderiv ℝ φ x z) • f x) :=
    (hm.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((hd.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ z)
  have hB (G : Fin n → E n → H) (hm : ∀ j, MemLp (G j) 2 volume) :
      Integrable (fun x => φ x • ∑ j, z j • G j x) := by
    apply LocallyIntegrable.integrable_smul_left_of_hasCompactSupport _ hd.continuous hc
    apply locallyIntegrable_finsetSum
    exact fun j _ => ((hm j).locallyIntegrable (by norm_num)).smul _
  simp only [smul_add, Finset.sum_add_distrib, integral_add (hA u hu) (hA v hv),
    integral_add (hB g hg) (hB h hh), wu φ hd hc z, wv φ hd hc z, neg_add]

private abbrev Word (n : ℕ) := List (Fin n)
private abbrev Split (n : ℕ) := Word n × Word n

/-- Distribute the ordered derivatives between the two factors without commuting mixed
derivatives. Equal pairs occur with their correct multiplicities. -/
private def splits {n : ℕ} : Word n → List (Split n)
  | [] => [([],[])]
  | j::w => (splits w).flatMap fun (a,b) => [(j::a,b), (a,j::b)]

private theorem splits_length {w : Word n} {t : Split n} (ht : t ∈ splits w) :
    t.1.length + t.2.length = w.length := by
  induction w generalizing t with
  | nil =>
    have ht' : t = ([],[]) := by simpa [splits] using ht
    simp [ht']
  | cons j w ih =>
    simp only [splits, List.mem_flatMap] at ht
    obtain ⟨⟨a,b⟩,hab,h⟩ := ht
    have hl : a.length+b.length = w.length := ih hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [List.length_cons] <;> omega

private def term (χ : E n → ℝ) (J : Word n → E n → H) (t : Split n) (x : E n) :=
  hardyCartesianDerivative χ t.1 x • J t.2 x

/-- The exact ordered Leibniz jet of a scalar chart cutoff and a weak Sobolev jet. -/
def chartCutoffJet (χ : E n → ℝ) (J : Word n → E n → H) (w : Word n) (x : E n) :=
  ((splits w).map fun t => term χ J t x).sum

@[simp] theorem chartCutoffJet_nil (χ : E n → ℝ) (J : Word n → E n → H) (x : E n) :
    chartCutoffJet χ J [] x = χ x • J [] x := by
  simp [chartCutoffJet, splits, term, hardyCartesianDerivative]

private theorem chartCutoffJet_cons (χ : E n → ℝ) (J : Word n → E n → H) (w : Word n) (j : Fin n) (x : E n) :
    chartCutoffJet χ J (j::w) x = ((splits w).map fun (a,b) =>
        term χ J (j::a,b) x + term χ J (a,j::b) x).sum := by
  simp only [chartCutoffJet, splits, List.map_flatMap]
  generalize splits w = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨a,b⟩
    simp only [List.map_cons, List.map_nil] at ih
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero, add_assoc, ih]

omit [InnerProductSpace ℝ H] in
private theorem sum_memLp {α : Type*} (ts : List α) (f : α → E n → H)
    (hm : ∀ t ∈ ts, MemLp (f t) 2 volume) :
    MemLp (fun x => (ts.map (fun t => f t x)).sum) 2 volume := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    exact (hm t (.head _)).add (ih (fun u hu => hm u (.tail _ hu)))

private theorem sum_weak {α : Type*} (ts : List α) (f : α → E n → H) (g : α → Fin n → E n → H)
    (hm : ∀ t ∈ ts, MemLp (f t) 2 volume) (hmg : ∀ t ∈ ts, ∀ j, MemLp (g t j) 2 volume)
    (hw : ∀ t ∈ ts, HasHilbertWeakGradientN (f t) (g t)) :
    HasHilbertWeakGradientN (fun x => (ts.map (fun t => f t x)).sum)
      (fun j x => (ts.map (fun t => g t j x)).sum) := by
  induction ts with
  | nil => intro φ hd hc v; simp
  | cons t ts ih =>
    apply weak_add (hm t (.head _)) (sum_memLp ts f (fun u hu => hm u (.tail _ hu)))
      (hmg t (.head _)) (fun j => sum_memLp ts (fun t => g t j) (fun u hu => hmg u (.tail _ hu) j))
      (hw t (.head _))
    exact ih (fun u hu => hm u (.tail _ hu)) (fun u hu => hmg u (.tail _ hu))
      (fun u hu => hw u (.tail _ hu))

/-- Multiply every order of an actual weak jet by a smooth compactly supported chart cutoff.
The resulting jet contains the full Cartesian product rule and requires no radial symmetry. -/
theorem IsHilbertSobolevJet.chartCutoff {p : ℕ} {J : Word n → E n → H} (hJ : IsHilbertSobolevJet p J)
    {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    IsHilbertSobolevJet p (chartCutoffJet χ J) := by
  have htm (t : Split n) (ht : t.2.length ≤ p) : MemLp (term χ J t) 2 volume :=
    mul_memLp (hardyCartesianDerivative_smooth hχ t.1).continuous (hardyCartesianDerivative_compact hc t.1)
      (hJ.memLp t.2 ht)
  constructor
  · intro w hw
    apply sum_memLp
    intro t ht
    exact htm t (by have := splits_length ht; omega)
  · intro w hw
    let G := fun (t : Split n) (j : Fin n) (x : E n) => term χ J (j::t.1,t.2) x + term χ J (t.1,j::t.2) x
    have hb (t : Split n) (ht : t ∈ splits w) : t.2.length < p := by have := splits_length ht; omega
    have hgrad (t : Split n) (ht : t ∈ splits w) : HasHilbertWeakGradientN (term χ J t) (G t) := by
      have hl := hb t ht
      exact (hJ.weak t.2 hl).smooth_smul ((hJ.memLp _ (hb t ht).le).locallyIntegrable (by norm_num))
        (fun j => (hJ.memLp (j::t.2) (by simp only [List.length_cons]; omega)).locallyIntegrable (by norm_num))
        (hardyCartesianDerivative_smooth hχ t.1)
    have hG (t : Split n) (ht : t ∈ splits w) (j : Fin n) : MemLp (G t j) 2 volume :=
      (htm (j::t.1,t.2) (hb t ht).le).add (htm (t.1,j::t.2) (by change t.2.length+1 ≤ p; exact hb t ht))
    have heq : (fun j => chartCutoffJet χ J (j::w)) =
        (fun j x => ((splits w).map fun t => G t j x).sum) := by
      funext j x
      exact chartCutoffJet_cons χ J w j x
    rw [heq]
    exact sum_weak (splits w) (term χ J) G (fun t ht => htm t (hb t ht).le) hG hgrad

end ThermalCrystals.Ground
