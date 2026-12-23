module

public import ThermalCrystals.Ground.RegularPotentialTail
public import ThermalCrystals.Ground.TailSobolev

/-! # The tail of a product with a smooth field, on a ball

`Tempered ρ σ m p s B f` states that the derivatives of `f` of order `i ≤ m` in the first tag are
square integrable off the axis, and those of order `i > m` with the weight `‖x‖ ^ (i - m)`. A smooth
field preserves the class, and a coordinate of the first tag maps the class `m` to the class `m +
1`. If the tails of degree `e ≤ d` of `v` are in the classes `e + 2`, then the tail of degree `d` of
`m v` has `d + 2` square-integrable derivatives in the first tag on a ball
(`exists_regular_tail_bound`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Class

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {ρ σ B B' C : ℝ} {m p s : ℕ} {f g : Euclid 6 → H}

/-- Derivatives off the axis; those of order `i > m` in the first tag are bounded with the weight
`‖x‖ ^ (i - m)`. -/
def Tempered (ρ σ : ℝ) (m p s : ℕ) (B : ℝ) (f : Euclid 6 → H) : Prop :=
  ∃ J : Multiset (Fin 6) → Euclid 6 → H, LocalJet (punctured ρ σ) (tagOrder p s) J ∧ J 0 = f ∧
    ∀ c ∈ tagOrder p s, SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ (orderX c - m) • J c z

namespace Tempered

theorem nonneg (h : Tempered ρ σ m p s B f) : 0 ≤ B := by
  obtain ⟨J, -, -, bound⟩ := h
  exact (bound 0 (zero_mem_tagOrder p s)).1

theorem squareBound (h : Tempered ρ σ m p s B f) : SquareBound (punctured ρ σ) B f := by
  obtain ⟨J, -, rfl, bound⟩ := h
  simpa only [orderX_zero, Nat.zero_sub, pow_zero, one_smul] using bound 0 (zero_mem_tagOrder p s)

theorem mono (h : Tempered ρ σ m p s B f) (hB : B ≤ B') : Tempered ρ σ m p s B' f := by
  obtain ⟨J, jet, start, bound⟩ := h
  exact ⟨J, jet, start, fun c hc => (bound c hc).mono subset_rfl hB⟩

theorem congr (h : Tempered ρ σ m p s B f)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ → g z = f z) :
    Tempered ρ σ m p s B g := by
  classical
  have openU := isOpen_punctured ρ σ
  have hf := h.squareBound.locallyL2 openU.measurableSet
  have hg := hf.congr same
  obtain ⟨J, jet, rfl, bound⟩ := h
  refine ⟨fun c => if c = 0 then g else J c, ⟨jet.lower, fun c hc => ?_, fun c hc => ?_⟩,
    ite_eq_left rfl, fun c hc => ?_⟩
  · by_cases h : c = 0
    · simpa only [h, ↓reduceIte] using hg
    · simpa only [h, ↓reduceIte] using jet.mem c hc
  · by_cases h : c = 0
    · simpa only [h, ↓reduceIte] using HasWeakDerivative.refl g
    · simpa only [h, ↓reduceIte] using (jet.weak c hc).congr_left same
  · by_cases h : c = 0
    · subst h
      simp only [↓reduceIte]
      refine (bound 0 hc).congr ?_
      filter_upwards [ae_restrict_of_ae same, ae_restrict_mem openU.measurableSet] with z e hz
      rw [e hz]
    · simpa only [h, ↓reduceIte] using bound c hc

theorem add (h : Tempered ρ σ m p s B f) (h' : Tempered ρ σ m p s B' g) :
    Tempered ρ σ m p s (B + B') fun z => f z + g z := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  obtain ⟨J', jet', rfl, bound'⟩ := h'
  refine ⟨fun c z => J c z + J' c z, jet.add jet', rfl, fun c hc => ?_⟩
  simpa only [smul_add] using (bound c hc).add (bound' c hc)

/-- **Multiplication by a field.** If the derivatives of `A` of order `i ≤ a` in the first tag are
bounded by `C ‖x‖ ^ (a - i)` and the others by `C`, then `A` maps the class `m` to `m + a`. -/
theorem field (h : Tempered ρ σ m p s B f) (hρ : ρ ≤ 1) {a : ℕ}
    {A : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] V} (hC : 0 ≤ C)
    (cont : ∀ c ∈ tagOrder p s, ContinuousOn (A c) (punctured ρ σ))
    (deriv : ∀ i c, i ::ₘ c ∈ tagOrder p s → ∀ z ∈ punctured ρ σ,
      HasDerivAt (fun t : ℝ => A c (z + t • EuclideanSpace.single i (1:ℝ))) (A (i ::ₘ c) z) 0)
    (size : ∀ c ∈ tagOrder p s, ∀ z ∈ punctured ρ σ, ‖A c z‖ ≤ C * ‖tagX z‖ ^ (a - orderX c)) :
    Tempered ρ σ (m + a) p s (2 ^ (p + s) * (C * B)) fun z => A 0 z (f z) := by
  have openU := isOpen_punctured ρ σ
  have hB := h.nonneg
  obtain ⟨J, jet, rfl, bound⟩ := h
  refine ⟨LocalJet.leibniz A J, jet.field openU cont deriv, ?_, fun b hb => ?_⟩
  · funext z
    simp only [LocalJet.leibniz, Multiset.antidiagonal_zero, Multiset.map_singleton,
      Multiset.sum_singleton]
  have weight (k : ℕ) : Continuous fun z : Euclid 6 => ‖tagX z‖ ^ k := tagX.continuous.norm.pow k
  have term (r) (hr : r ∈ b.antidiagonal) : SquareBound (punctured ρ σ) (C * B) fun z =>
      ‖tagX z‖ ^ (orderX b - (m + a)) • A r.1 z (J r.2 z) := by
    have eq := Multiset.mem_antidiagonal.mp hr
    have h₁ : r.1 ∈ tagOrder p s := isLowerSet_tagOrder p s (eq ▸ Multiset.le_add_right _ _) hb
    have h₂ : r.2 ∈ tagOrder p s := isLowerSet_tagOrder p s (eq ▸ Multiset.le_add_left _ _) hb
    have hx : orderX b = orderX r.1 + orderX r.2 := by rw [← eq, orderX_add]
    refine (bound r.2 h₂).of_norm_le hC ((weight _).aestronglyMeasurable.smul
      (((jet.mem _ h₂).field openU (cont _ h₁)).aestronglyMeasurable openU)) ?_
    filter_upwards [ae_restrict_mem openU.measurableSet] with z hz
    have pos := norm_tagX_pos hz
    have one : ‖tagX z‖ ≤ 1 := hz.1.1.le.trans hρ
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg pos.le _),
      Real.norm_of_nonneg (pow_nonneg pos.le _)]
    calc _ ≤ ‖tagX z‖ ^ (orderX b - (m + a)) *
          (C * ‖tagX z‖ ^ (a - orderX r.1) * ‖J r.2 z‖) :=
          mul_le_mul_of_nonneg_left ((A r.1 z).le_of_opNorm_le (size _ h₁ z hz) _)
            (pow_nonneg pos.le _)
      _ = C * (‖tagX z‖ ^ (orderX b - (m + a) + (a - orderX r.1)) * ‖J r.2 z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one pos.le one (by omega)) (norm_nonneg _)) hC
  have total := SquareBound.multisetSum b.antidiagonal term
  rw [Multiset.map_const', Multiset.sum_replicate, Multiset.card_antidiagonal, nsmul_eq_mul]
    at total
  have card : b.card ≤ p + s := by
    rw [← orderX_add_orderY]
    exact add_le_add hb.1 hb.2
  have value : (fun z => ‖tagX z‖ ^ (orderX b - (m + a)) • LocalJet.leibniz A J b z) =
      fun z => (b.antidiagonal.map fun r =>
        ‖tagX z‖ ^ (orderX b - (m + a)) • A r.1 z (J r.2 z)).sum := by
    funext z
    rw [LocalJet.leibniz, Multiset.smul_sum, Multiset.map_map]
    rfl
  rw [value]
  refine total.mono subset_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC hB))
  push_cast
  exact pow_le_pow_right₀ (by norm_num) card

/-- Multiplication by a smooth field. -/
theorem smooth (h : Tempered ρ σ m p s B f) (hρ : ρ ≤ 1) {N : ℕ}
    {A : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] V} (hC : 0 ≤ C)
    (hA : SmoothFamily (tagBall ρ σ) N C A) (hN : p + s ≤ N) :
    Tempered ρ σ m p s (2 ^ (p + s) * (C * B)) fun z => A 0 z (f z) := by
  have card {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p s) : c.card ≤ N := by
    rw [← orderX_add_orderY]
    exact (add_le_add hc.1 hc.2).trans hN
  refine h.field hρ (a := 0) hC (fun c hc => (hA.cont c (card hc)).mono inter_subset_left)
    (fun i c hc z hz => hA.deriv i c (by
      have := card hc
      rw [Multiset.card_cons] at this
      omega) z hz.1) fun c hc z hz => ?_
  rw [Nat.zero_sub, pow_zero, mul_one]
  exact hA.bound c (card hc) z hz.1

/-- The derivatives of a coordinate of the first tag. -/
private def coordinateField (i : Fin 3) (c : Multiset (Fin 6)) (z : Euclid 6) : ℝ :=
  open Classical in if c = 0 then tagX z i else if c = {letterX i} then 1 else 0

private theorem coordinateField_deriv (i : Fin 3) (j : Fin 6) (c : Multiset (Fin 6)) (z : Euclid 6) :
    HasDerivAt (fun t : ℝ => coordinateField i c (z + t • EuclideanSpace.single j (1:ℝ)))
      (coordinateField i (j ::ₘ c) z) 0 := by
  classical
  by_cases hc : c = 0
  · subst hc
    have value (t : ℝ) : coordinateField i 0 (z + t • EuclideanSpace.single j (1:ℝ)) =
        tagX z i + t * coordinateField i (j ::ₘ 0) z := by
      simp only [coordinateField, ↓reduceIte, tagX_apply, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Multiset.cons_zero, Multiset.singleton_inj,
        Multiset.singleton_ne_zero, eq_comm (a := j)]
    rw [funext value]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (coordinateField i (j ::ₘ 0) z)).const_add
      (tagX z i)
  · have zero : coordinateField i (j ::ₘ c) z = 0 := by
      have : j ::ₘ c ≠ {letterX i} := fun h => hc (by
        have := congrArg Multiset.card h
        rwa [Multiset.card_cons, Multiset.card_singleton, Nat.add_eq_right,
          Multiset.card_eq_zero] at this)
      simp only [coordinateField, Multiset.cons_ne_zero, this, ↓reduceIte]
    simp only [zero]
    simpa only [coordinateField, hc, ↓reduceIte] using hasDerivAt_const (0:ℝ) _

/-- Multiplication by a coordinate of the first tag. -/
theorem coordinate (h : Tempered ρ σ m p s B f) (hρ : ρ ≤ 1) (i : Fin 3) :
    Tempered ρ σ (m + 1) p s (2 ^ (p + s) * B) fun z => tagX z i • f z := by
  classical
  have := h.field hρ (a := 1) (C := 1)
    (A := fun c z => coordinateField i c z • ContinuousLinearMap.id ℝ H) zero_le_one
    (fun c _ => by
      have : Continuous fun z => coordinateField i c z := by
        unfold coordinateField
        split_ifs
        · exact (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.comp tagX.continuous
        · exact continuous_const
        · exact continuous_const
      exact (this.smul (continuous_const (y := ContinuousLinearMap.id ℝ H))).continuousOn)
    (fun j c _ z _ => (coordinateField_deriv i j c z).smul_const (ContinuousLinearMap.id ℝ H))
    fun c _ z hz => by
      rw [one_mul, norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
      by_cases hc : c = 0
      · subst hc
        simp only [coordinateField, ↓reduceIte, orderX_zero, Nat.sub_zero, pow_one]
        exact PiLp.norm_apply_le (tagX z) i
      · by_cases hc' : c = {letterX i}
        · have : orderX c = 1 := by
            rw [hc', ← Multiset.cons_zero, orderX_cons_letterX, orderX_zero]
          rw [this, Nat.sub_self, pow_zero, hc']
          simp [coordinateField]
        · simp only [coordinateField, hc, hc', ↓reduceIte, norm_zero]
          positivity
  rw [one_mul] at this
  refine this.congr (.of_forall fun z _ => ?_)
  simp only [coordinateField, ↓reduceIte]
  rfl

/-- In the class `m` the derivatives of order at most `m` are derivatives on the ball. -/
theorem jetBound (h : Tempered ρ σ m p s B f) (hp : p ≤ m) :
    JetBound (tagBall ρ σ) (tagOrder p s) B f := by
  have openU := isOpen_tagBall ρ σ
  obtain ⟨J, jet, rfl, bound⟩ := h
  have flat (c) (hc : c ∈ tagOrder p s) : SquareBound (tagBall ρ σ) B (J c) := by
    have := bound c hc
    rw [Nat.sub_eq_zero_of_le (hc.1.trans hp)] at this
    simp only [pow_zero, one_smul] at this
    exact this.of_punctured
  exact ⟨J, .of_punctured openU tagX tagX_ne_zero jet
    (fun c hc => (flat c hc).locallyL2 openU.measurableSet) inv_tagX_memLp, rfl, flat⟩

end Tempered

end Class

section Tail

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The axis does not matter for the tail of a function on a region. -/
theorem regionTail_punctured (ρ σ : ℝ) (d : ℕ) (f : Euclid 6 → H) :
    regionTail (punctured ρ σ) d f = regionTail (tagBall ρ σ) d f := by
  have same : (punctured ρ σ).indicator f =ᵐ[volume] (tagBall ρ σ).indicator f := by
    filter_upwards [ae_ne_zero tagX_ne_zero] with z hz
    by_cases h : z ∈ tagBall ρ σ
    · rw [indicator_of_mem h, indicator_of_mem (⟨h, hz⟩ : z ∈ punctured ρ σ)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' : z ∈ punctured ρ σ => h h'.1]
  have : columnOn (punctured ρ σ) f = columnOn (tagBall ρ σ) f := by
    by_cases h : MemLp ((tagBall ρ σ).indicator f) 2 volume
    · exact Lp.ext ((jetColumn_ae (h.ae_eq same.symm)).trans (same.trans (jetColumn_ae h).symm))
    · have h' : ¬MemLp ((punctured ρ σ).indicator f) 2 volume := fun h' => h (h'.ae_eq same)
      rw [columnOn, columnOn, jetColumn, jetColumn, dite_eq_right h, dite_eq_right h']
  rw [regionTail, regionTail, this]

/-- The part of a product with a smooth field that enters the tail of degree `d`. -/
private theorem exists_tempered_source.{u} (p s d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {ρ σ M B B₀ : ℝ} {N : ℕ}
      {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H} {v : Euclid 6 → H}, 0 < ρ → ρ ≤ 1 → 0 ≤ M →
      p + s + d ≤ N → SmoothFamily (tagBall ρ σ) N M m → SquareBound (punctured ρ σ) B₀ v →
      (∀ e ≤ d, Tempered ρ σ (e + 2) p s B (regionTail (punctured ρ σ) e v)) →
        ∃ G : Euclid 6 → H, Tempered ρ σ (d + 2) p s (C * (M * B)) G ∧
          ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ →
            regionTail (punctured ρ σ) d (fun z => m 0 z (v z)) z =
              regionTail (punctured ρ σ) d G z := by
  induction d with
  | zero =>
    refine ⟨2 ^ (p + s), by positivity, ?_⟩
    intro H _ _ _ _ ρ σ M B B₀ N m v hρ hρ₁ hM hN hm hv h
    have mU := (isOpen_punctured ρ σ).measurableSet
    have G := (h 0 le_rfl).smooth hρ₁ hM hm hN
    refine ⟨_, G, .of_forall fun z _ => ?_⟩
    rw [regionTail_congr (hv.smooth hm hM) G.squareBound mU]
    filter_upwards [regionTail_zero hv mU] with z hz mem
    rw [hz mem]
  | succ d ih =>
    obtain ⟨C, hC₀, hC⟩ := ih
    refine ⟨2 ^ (p + s) + 2 ^ (p + s) * C + 2 ^ (p + s) * C + 2 ^ (p + s) * C, by positivity, ?_⟩
    intro H _ _ _ _ ρ σ M B B₀ N m v hρ hρ₁ hM hN hm hv h
    have openU := isOpen_punctured ρ σ
    have mU := openU.measurableSet
    have product := tagProduct_punctured ρ σ
    obtain ⟨m₀, R, hm₀, hR, only, value⟩ := SmoothFamily.hadamard (N := p + s + d) (hm.lower hN)
    have low := h (d + 1) le_rfl
    have hv₀ := hv.smooth hm₀ hM
    have hvR (i) := (hv.smooth (hR i) hM).coordinate hρ₁ i
    choose G hG same using fun i => hC hρ hρ₁ hM le_rfl (hR i) hv fun e he =>
      h e (he.trans d.le_succ)
    have G₀ := low.smooth hρ₁ hM hm₀ (by omega)
    have term (i) := (hG i).coordinate hρ₁ i
    have total := ((G₀.add (term 0)).add (term 1)).add (term 2)
    refine ⟨_, total.mono (by linarith), ?_⟩
    -- the terms with a coordinate
    have each (i : Fin 3) : regionTail (punctured ρ σ) (d + 1) (fun z => tagX z i • R i 0 z (v z)) =
        regionTail (punctured ρ σ) (d + 1) fun z => tagX z i • G i z := by
      rw [regionTail_coordinate hρ₁ (hv.smooth (hR i) hM) i,
        regionTail_coordinate hρ₁ (hG i).squareBound i]
      refine regionTail_congr ((Lp.squareBound _).coordinate hρ₁ i)
        ((Lp.squareBound _).coordinate hρ₁ i) mU ?_
      filter_upwards [same i] with z hz mem
      rw [hz mem]
    -- the term with the value on the axis
    have fixed : regionTail (punctured ρ σ) (d + 1) (regionTail (punctured ρ σ) (d + 1) v) =
        regionTail (punctured ρ σ) (d + 1) v := by
      rw [regionTail, columnOn_regionTail product hv, twoTagTail_idem]
      rfl
    have second {f : Euclid 6 → H} {B : ℝ} (hf : SquareBound (punctured ρ σ) B f) :=
      regionTail_second (d := d + 1) hρ hf hM (hm₀.cont 0 (Nat.zero_le _))
        (hm₀.bound 0 (Nat.zero_le _)) (only 0)
    have split : regionTail (punctured ρ σ) (d + 1) (fun z => m 0 z (v z)) =
        regionTail (punctured ρ σ) (d + 1) fun z => m₀ 0 z (v z) + tagX z 0 • R 0 0 z (v z) +
          tagX z 1 • R 1 0 z (v z) + tagX z 2 • R 2 0 z (v z) := by
      refine regionTail_congr (hv.smooth hm hM) (((hv₀.add (hvR 0)).add (hvR 1)).add (hvR 2)) mU
        (.of_forall fun z hz => ?_)
      rw [value z hz.1, Fin.sum_univ_three]
      simp only [_root_.add_apply, _root_.smul_apply, add_assoc]
    have t (i) := (term i).squareBound
    filter_upwards [regionTail_add (d := d + 1) ((hv₀.add (hvR 0)).add (hvR 1)) (hvR 2) mU,
      regionTail_add (d := d + 1) (hv₀.add (hvR 0)) (hvR 1) mU,
      regionTail_add (d := d + 1) hv₀ (hvR 0) mU,
      regionTail_add (d := d + 1) ((G₀.squareBound.add (t 0)).add (t 1)) (t 2) mU,
      regionTail_add (d := d + 1) (G₀.squareBound.add (t 0)) (t 1) mU,
      regionTail_add (d := d + 1) G₀.squareBound (t 0) mU,
      second hv, second low.squareBound] with z h₁ h₂ h₃ k₁ k₂ k₃ a b mem
    rw [split, h₁, h₂, h₃, k₁, k₂, k₃, a mem, b mem, fixed, each, each, each]

/-- **The regular potential on a ball.** If the derivatives of order `i` in the first tag of the
tails of degree `e ≤ d` of `v` are bounded with the weights `‖x‖ ^ (i - e - 2)`, then the tail of
degree `d` of `m v` has `p ≤ d + 2` square-integrable derivatives in the first tag. -/
theorem exists_regular_tail_bound.{u} (p s d : ℕ) (hp : p ≤ d + 2) {ρ₀ ρ₁ σ₀ σ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) (hρ : ρ₀ < ρ₁) (hσ : σ₀ < σ₁) (hρ₁ : ρ₁ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {M B B₀ : ℝ} {N : ℕ}
      {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] H} {v : Euclid 6 → H}, 0 ≤ M →
      p + s + d ≤ N → SmoothFamily (tagBall ρ₁ σ₁) N M m → SquareBound (punctured ρ₁ σ₁) B₀ v →
      (∀ e ≤ d, Tempered ρ₁ σ₁ (e + 2) p s B (regionTail (punctured ρ₁ σ₁) e v)) →
        JetBound (tagBall ρ₀ σ₀) (tagOrder p s) (C * (M * B))
          (regionTail (punctured ρ₁ σ₁) d fun z => m 0 z (v z)) := by
  obtain ⟨C₁, hC₁, source⟩ := exists_tempered_source.{u} p s d
  obtain ⟨C₂, hC₂, tail⟩ := exists_regionTail_bound.{u} d p s hρ₀ hσ₀ hρ hσ
  refine ⟨C₂ * C₁, by positivity, ?_⟩
  intro H _ _ _ _ M B B₀ N m v hM hN hm hv h
  obtain ⟨G, hG, same⟩ := source (hρ₀.trans hρ) hρ₁ hM hN hm hv h
  rw [mul_assoc]
  refine (tail (hG.jetBound hp)).congr (zero_mem_tagOrder p s) (isOpen_tagBall ρ₀ σ₀) ?_
  filter_upwards [same, ae_ne_zero tagX_ne_zero] with z hz ne mem
  rw [hz ⟨tagBall_mono hρ.le hσ.le mem, ne⟩, regionTail_punctured]

end Tail

end ThermalCrystals.Ground.LiftRegularity
