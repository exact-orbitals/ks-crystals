import ThermalCrystals.Ground.TwoHoleTailYWordEquation
import ThermalCrystals.Ground.TwoHoleTailWordStep

/-!
# The y-sources of the word step (2B.Y)

`yquotient_word_equation` gives the y-difference quotient of a word column the original row with
an extra source: the y-coefficient sources `ySources word` of the y-difference form on the root
family. This file bounds that source at the squared localized test of Lemma E, in the shape of the
extra source of `angular_energy_word_step`; the y-layer (`yword_pad_assembly`) runs the word step
with it.

* `ySources_shape`: every y-source is a unit coefficient source whose form word and column
  together have the length of the word.
* `ySource_graph`: the y-sources have one continuous action on the energy graph.
* `ySource_bound`: by `graphTerm_coefficient_bound` with the column masked by the shifted
  mask `J₂`, at the squared test the y-source sum is bounded by the target mass times the
  `J₂`-masked masses of the root columns and their lower Taylor modes. The order-0 source uses the
  split of the y-difference form into a frozen part and angular increments (named hypothesis,
  uniform in the step), the higher orders use jets of the y-difference form (named hypothesis).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

namespace ConormalChartColumns

/-- Every y-source is a unit coefficient source; its form word and its column together have the
length of the word. -/
theorem ySources_shape (word : List ConormalGenerator) :
    ∀ s ∈ ySources word, s.factor=1 ∧ ∃ w, s.kind=.coefficient w ∧ w.length+s.column.length=word.length := by
  induction word with
  | nil => intro s hs; simp [ySources] at hs; subst hs; simp
  | cons v w ih =>
    intro s hs
    simp only [ySources, List.mem_flatMap] at hs
    obtain ⟨p, hp, hs⟩ := hs
    obtain ⟨hf, w', hk, hl⟩ := ih p hp
    rcases p with ⟨c, kind, col⟩
    simp only at hf hk hl
    subst hf hk
    simp only [ConormalWordSource.differentiate, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨rfl, w', rfl, by simp; omega⟩
    · exact ⟨rfl, v::w', rfl, by simp; omega⟩

/-- The y-sources have one continuous action on the energy graph. -/
theorem ySource_graph {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N)
    {U : Set Phys} {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R) (Gy : ConormalChartForm F U) (Z : ℝ)
    (word : List ConormalGenerator) (legal : word.length<N) :
    ∃ L : ProductChartGraph 3 F H →L⋆[ℂ] ℂ, (∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x∉U → p.1 x=0) →
      L p=((ySources word).map (fun s => C.graphTerm Gy Z s p)).sum) ∧
      ∀ (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ a : F,
        L (realChartTensor E hφ hc a)=((ySources word).map (fun s => C.term Gy Z s φ a)).sum := by
  have short : ∀ s∈ySources word, s.column.length<N := fun s hs => (ySources_length word s hs).trans_lt legal
  generalize ySources word = terms at short ⊢
  induction terms with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons h t ih =>
    obtain ⟨a,ag,atens⟩ := C.exists_graph_term Gy Z ho ball h (short h (List.mem_cons_self ..))
    obtain ⟨b,bg,btens⟩ := ih (fun s hs => short s (List.mem_cons_of_mem _ hs))
    refine ⟨a+b,fun p hp => ?_,fun φ hφ hc hu v => ?_⟩
    · simp only [add_apply,ag p hp,bg p hp,List.map_cons,List.sum_cons]
    · simp only [add_apply,atens φ hφ hc hu v,btens φ hφ hc hu v,List.map_cons,List.sum_cons]

/-- The form word of a source (empty for tag and pole sources). -/
def sourceFormWord (s : ConormalWordSource) : List ConormalGenerator :=
  match s.kind with
  | .coefficient w => w
  | _ => []

/-- The per-source constant of the y-source bound. -/
def ySourceConst (k : ℕ) (Rb : ℝ) (s : ConormalWordSource) : ℝ :=
  ((graphTerm_coefficient_bound (sourceFormWord s) k Rb).choose+1)*(1+2*Rb+2*k)

theorem ySourceConst_nonneg (k : ℕ) {Rb : ℝ} (hRb : 0≤Rb) (s : ConormalWordSource) : 0≤ySourceConst k Rb s :=
  mul_nonneg (by linarith [(graphTerm_coefficient_bound (sourceFormWord s) k Rb).choose_spec.1]) (by positivity)

/-- The `J₂`-masked localized mass of a column with its lower Taylor modes. -/
def yMass {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (J₂ : F →L[ℂ] F) (χ : ℝ → ℝ)
    (a δ ε : ℝ) (k : ℕ) (p : Lp F 2 μ) : ℝ :=
  (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J₂ (angularTail k p x)‖^2) +
    ∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*
      ‖χ ‖x‖ • J₂ (angularProj d.val p x)‖^2

theorem yMass_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J₂ : F →L[ℂ] F) (χ : ℝ → ℝ) (a δ ε : ℝ) (k : ℕ) (p : Lp F 2 μ) : 0≤yMass J₂ χ a δ ε k p :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem two_term_le {A B sH sS sL sY K : ℝ} (hA : 0≤A) (hB : 0≤B) (h0 : 0≤ sH) (hS : sS≤ sY) (hL : sL≤ sY)
    (hK : A+B≤K) (hY : 0≤ sY) : A*sH*sS+B*sH*sL ≤ K*sH*sY := by
  have e1 : A*sH*sS ≤ A*sH*sY := mul_le_mul_of_nonneg_left hS (mul_nonneg hA h0)
  have e2 : B*sH*sL ≤ B*sH*sY := mul_le_mul_of_nonneg_left hL (mul_nonneg hB h0)
  have e3 : (A+B)*(sH*sY) ≤ K*(sH*sY) := mul_le_mul_of_nonneg_right hK (mul_nonneg h0 hY)
  nlinarith

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The y-source bound.** At the squared localized test of the target column `u` (mask `J`),
the y-sources of the y-difference form `Gy` on the root family `C` are bounded by the target mass
times the `J₂`-masked masses of the root columns (`yMass`). Named inputs: jets of `Gy` of order
`1..max k 1 + |word|` bounded by `C₀` on `O`, and the split of `Gy` on `O` into a frozen form and
two angular increments, all of size `Cq`, moving `J ∘ J` to `(J, J₂)`. -/
theorem ySource_bound {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (word : List ConormalGenerator) (k : ℕ) {Rb : ℝ} (hRb : 0≤Rb)
    {N : ℕ} (E : F →L[ℂ] H) (C : ConormalChartColumns E N)
    {U O : Set Phys} (openO : IsOpen O) (convO : Convex ℝ O) (OU : O ⊆ U) (zeroO : (0:Phys)∈O)
    (ballO : ∀ x∈O, ‖x‖≤Rb) {R : ℝ} (hR : 0≤R) (hRR : R≤Rb) (inside : closedBall (0:Phys) R ⊆ O)
    (Gy : ConormalChartForm F U) (Z : ℝ) {C₀ Cq : ℝ} (hC₀ : 0≤C₀) (hCq : 0≤Cq)
    (Gjet : ∀ j, 1≤j → j≤(max k 1+word.length) → ∀ x∈O, ∀ f h,
      ‖iteratedFDeriv ℝ j (fun y => Gy.val y f h) x‖≤C₀*‖f‖*‖h‖)
    (frozen : F →L⋆[ℂ] F →L[ℂ] ℂ) (cap : ∀ f h, ‖frozen f h‖≤Cq*‖f‖*‖h‖)
    (S P : AngularChartIncrement F O k Cq) (split : ∀ x∈O, Gy.val x=frozen+(S.val x+P.val x))
    (J J₂ : F →L[ℂ] F) (comm₀ : ∀ f h, frozen (J (J f)) h=frozen (J f) (J₂ h))
    (comm : ∀ x∈O, ∀ f h, (S.val x+P.val x) (J (J f)) h=(S.val x+P.val x) (J f) (J₂ h))
    {a ε δ : ℝ} (ha : 0≤a) (he : ε<1/4) (hδ : 0<δ) (stage : k=0 ∨ a=angularExponent k ε)
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ⊤ μ) (outside : ∀ r>R, χ r=0)
    (u : Lp F 2 μ) (t : ProductChartGraph 3 F H)
    (test : ⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • J (J (angularTail k u x))) :
    ‖((ySources word).map (fun s => C.graphTerm Gy Z s t)).sum‖ ≤
      ((ySources word).map (ySourceConst k Rb)).sum*(C₀+Cq)*
        Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k u x)‖^2)*
        Real.sqrt ((ySources word).map (fun s => yMass J₂ χ a δ ε k (C.column s.column))).sum := by
  set Ht := ∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k u x)‖^2
  have hHt : 0≤Ht := integral_nonneg fun _ => sq_nonneg _
  have hYm (p : Lp F 2 μ) : 0≤yMass J₂ χ a δ ε k p :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have off : ∀ᵐ x ∂μ, x∉O → t.1 x=0 := by
    filter_upwards [test] with x hx out
    have hr : R<‖x‖ := lt_of_not_ge fun h => out (inside (mem_closedBall_zero_iff.mpr h))
    rw [hx,outside _ hr]
    simp
  have commG : ∀ f h, ∃ c : ℂ, ∀ x∈O, Gy.val x (J (J f)) h=Gy.val x (J f) (J₂ h)+c := by
    intro f h
    refine ⟨0,fun x hx => ?_⟩
    have e := comm x hx f h
    rw [split x hx,add_zero]
    simp only [add_apply] at e ⊢
    rw [comm₀ f h,e]
  have per : ∀ s∈ySources word, ‖C.graphTerm Gy Z s t‖ ≤
      (ySourceConst k Rb s*(C₀+Cq))*Real.sqrt Ht*Real.sqrt (yMass J₂ χ a δ ε k (C.column s.column)) := by
    intro s hs
    obtain ⟨hf,w,hk,hl⟩ := ySources_shape word s hs
    rcases s with ⟨cf,kind,col⟩
    simp only at hf hk hl
    subst hf hk
    set Hs := ∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J₂ (angularTail k (C.column col) x)‖^2
    set low := ∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*
      ‖χ ‖x‖ • J₂ (angularProj d.val (C.column col) x)‖^2
    have hHs : 0≤Hs := integral_nonneg fun _ => sq_nonneg _
    have hlow : 0≤low := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have eY : yMass J₂ χ a δ ε k (C.column col)=Hs+low := rfl
    have sS : Real.sqrt Hs≤Real.sqrt (Hs+low) := Real.sqrt_le_sqrt (by linarith)
    have sL : Real.sqrt low≤Real.sqrt (Hs+low) := Real.sqrt_le_sqrt (by linarith)
    have Dw0 := (graphTerm_coefficient_bound (sourceFormWord ⟨1,.coefficient w,col⟩) k Rb).choose_spec.1
    set Dw := (graphTerm_coefficient_bound (sourceFormWord ⟨1,.coefficient w,col⟩) k Rb).choose with hDw
    have cs : ySourceConst k Rb ⟨1,.coefficient w,col⟩=(Dw+1)*(1+2*Rb+2*k) := rfl
    rw [eY,cs]
    cases w with
    | nil =>
      have integrand : (fun x => conormalScalarWord [] (fun y => Gy.val y (t.1 x) (C.column col x)) x) =ᵐ[μ]
          fun x => (frozen+(S.val x+P.val x)) (t.1 x) (C.column col x) := by
        filter_upwards [off] with x h3
        by_cases hx : x∈O
        · simp only [conormalScalarWord]; rw [split x hx]
        · simp only [conormalScalarWord]; rw [h3 hx]; simp
      have b := angular_mixed_form_source₂ k openO hR inside ha he hδ stage hCq hCq hCq frozen cap S P J J₂
        (J.comp J) (fun f h => comm₀ f h) (fun x hx f h => comm x hx f h) χ hχ outside t.1 u (C.column col) test
      dsimp only at b
      change ‖(1:ℝ) • (∫ x : Phys, conormalScalarWord [] (fun y => Gy.val y (t.1 x) (C.column col x)) x)‖ ≤ _
      rw [one_smul,integral_congr_ae integrand]
      refine b.trans ?_
      apply two_term_le (by positivity) (by positivity) (Real.sqrt_nonneg _) sS sL _ (Real.sqrt_nonneg _)
      have hk0 : (0:ℝ)≤k := k.cast_nonneg
      nlinarith [mul_nonneg hCq hR, mul_nonneg hCq hk0, mul_nonneg Dw0 (mul_nonneg hCq (by positivity : (0:ℝ)≤1+2*Rb+2*k)),
        mul_nonneg hC₀ (by positivity : (0:ℝ)≤1+2*Rb+2*k), mul_nonneg (mul_nonneg Dw0 hC₀) (by positivity : (0:ℝ)≤1+2*Rb+2*k),
        mul_le_mul_of_nonneg_left hRR hCq]
    | cons g v =>
      have mono : max k 1+(g::v).length ≤ max k 1+word.length := by simp at hl ⊢; omega
      have b := (graphTerm_coefficient_bound (g::v) k Rb).choose_spec.2 E C openO convO OU zeroO ballO hR inside
        Gy Z hC₀ (fun j hj1 hj => Gjet j hj1 (hj.trans mono)) J J₂ commG ⟨1,.coefficient (g::v),col⟩ rfl
        (by simp) ha he hδ stage χ hχ outside u t test
      dsimp only at b
      refine b.trans ?_
      rw [abs_one,one_mul]
      have hk0 : (0:ℝ)≤k := k.cast_nonneg
      apply two_term_le (A := Dw*C₀*R) (B := (k:ℝ)*(Dw*C₀)) (mul_nonneg (mul_nonneg Dw0 hC₀) hR)
        (mul_nonneg hk0 (mul_nonneg Dw0 hC₀)) (Real.sqrt_nonneg _) sS sL _ (Real.sqrt_nonneg _)
      have e1 : Dw*C₀*R+k*(Dw*C₀) ≤ Dw*C₀*(1+2*Rb+2*k) := by
        have : R+k ≤ 1+2*Rb+2*k := by linarith
        have := mul_le_mul_of_nonneg_left this (mul_nonneg Dw0 hC₀)
        linarith
      have e2 : Dw*C₀*(1+2*Rb+2*k) ≤ (Dw+1)*(1+2*Rb+2*k)*(C₀+Cq) := by
        have h1 : 0≤1+2*Rb+2*k := by positivity
        nlinarith [mul_nonneg (mul_nonneg Dw0 hCq) h1, mul_nonneg hC₀ h1, mul_nonneg hCq h1]
      exact e1.trans e2
  refine (list_sum_norm_le _ _ _ per).trans ?_
  have hc : ∀ s∈ySources word, 0≤ySourceConst k Rb s*(C₀+Cq) :=
    fun s _ => mul_nonneg (ySourceConst_nonneg k hRb s) (add_nonneg hC₀ hCq)
  refine (list_sum_sqrt_le _ _ _ Ht hc (fun s _ => hYm _)).trans (le_of_eq ?_)
  rw [List.sum_map_mul_right]


end ConormalChartColumns

end ThermalCrystals.Ground.ColumnEngine
