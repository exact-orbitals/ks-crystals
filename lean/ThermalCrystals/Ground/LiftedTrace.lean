module

public import ThermalCrystals.Ground.LiftedMode
public import ThermalCrystals.Ground.TwoTagLiftedForms

/-! # The equation of the lifted mode on every slice

The equation of the lifted mode against a form vector (`LiftedLaw`) holds almost everywhere on a
product of balls. The traces of the jets are continuous in the first variable with values in `L²_y`,
and the radial derivative vanishes at the origin because the mode is even. So the equation holds for
every `X` in the ball and almost every `y` (`lifted_law_trace`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground

section Closed

variable {n m : ℕ}

/-- Continuous families in `L²` converge almost everywhere along a subsequence of a convergent
sequence. -/
theorem exists_ae_subseq {K ι : Type*} [NormedAddCommGroup K] {s : Set ι} (hs : s.Finite)
    {T : ι → EuclideanSpace ℝ (Fin n) → Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hT : ∀ i ∈ s, Continuous (T i)) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {X : EuclideanSpace ℝ (Fin n)} (hx : Tendsto x atTop (𝓝 X)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      Tendsto (fun k => T i (x (φ k)) y) atTop (𝓝 (T i X y)) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨id, strictMono_id, fun i hi => absurd hi (notMem_empty i)⟩
  | insert hi hs ih =>
    rename_i i s
    obtain ⟨φ, hφ, conv⟩ := ih fun j hj => hT j (mem_insert_of_mem _ hj)
    have lim : Tendsto (fun k => T i (x (φ k))) atTop (𝓝 (T i X)) :=
      ((hT i (mem_insert _ _)).tendsto X).comp (hx.comp hφ.tendsto_atTop)
    obtain ⟨ψ, hψ, conv'⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun j hj => ?_⟩
    obtain rfl | hj := mem_insert_iff.mp hj
    · exact conv'
    · exact (conv j hj).mono fun y hy => hy.comp hψ.tendsto_atTop

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
  [IsScalarTower ℝ ℂ K] [CompleteSpace K] {a b : ℕ}
  {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K}

/-- The trace of a derivative of a mixed jet is continuous when enough derivatives remain. -/
theorem IsMixedSobolevJet.continuous_trace (hJ : IsMixedSobolevJet a b J) {u : List (Fin n)}
    {v : List (Fin m)} (hu : n + 2 * u.length < 2 * a) (hv : v.length ≤ b) :
    Continuous (mixedTrace (fun w => J (w ++ u)) v) :=
  continuous_mixedTrace (a := a - u.length) (by omega) (hJ.shiftX u _ (by omega)) hv

/-- The trace of a derivative is the derivative almost everywhere. -/
theorem IsMixedSobolevJet.traceJet_ae (hJ : IsMixedSobolevJet a b J) {u : List (Fin n)}
    {v : List (Fin m)} (hu : n + 2 * u.length < 2 * a) (hv : v.length ≤ b) :
    ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
        traceJet J u v (X, y) = J u v (X, y) := by
  filter_upwards [mixedTrace_ae_eq_mixedSlice (a := a - u.length) (by omega)
    (hJ.shiftX u _ (by omega)) hv, ae_memLp_mixedSlice (hJ.memLp u v (by omega) hv)] with X h₁ h₂
  filter_upwards [coeFn_mixedSlice h₂] with y hy
  exact (congrArg (fun f : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) => f y) h₁).trans hy

/-- The direction of the first variable times a function that vanishes at the origin. -/
theorem tendsto_direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {X : EuclideanSpace ℝ (Fin n)} (hx : Tendsto x atTop (𝓝 X))
    {f : ℕ → V} {g : V} (hf : Tendsto f atTop (𝓝 g)) (zero : X = 0 → g = 0) (j : Fin n) :
    Tendsto (fun k => (x k j / ‖x k‖) • f k) atTop (𝓝 ((X j / ‖X‖) • g)) := by
  by_cases hX : X = 0
  · rw [zero hX, smul_zero]
    rw [zero hX] at hf
    refine squeeze_zero_norm (fun k => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hf)
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_div, abs_norm]
    exact div_le_one_of_le₀ (PiLp.norm_apply_le (x k) j) (norm_nonneg _)
  · exact (Tendsto.div (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto X).comp hx)
      hx.norm (norm_ne_zero_iff.mpr hX)).smul hf

/-- A property that holds for almost every `X` in a ball holds along a sequence to each point. -/
theorem exists_seq_of_ae {p : EuclideanSpace ℝ (Fin n) → Prop} {r : ℝ}
    (hp : ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r → p X)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, p (x k)) ∧ Tendsto x atTop (𝓝 X) := by
  have near : X ∈ closure ({x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r → p x} ∩
      ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
    (Measure.dense_of_ae hp).open_subset_closure_inter isOpen_ball hX |> fun h => by
      rwa [inter_comm] at h
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.mp near
  exact ⟨x, fun k => (hx k).1 (hx k).2, lim⟩

end Closed

namespace LiftRegularity

attribute [local instance] InnerProductSpace.complexToReal

variable {d : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I : F →L[ℝ] H} {A : Phys → H →L[ℝ] H} {κ ζ μ r : ℝ} {Θ : F}
  {L W : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
  {V : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F}

/-- A form-valued jet and its image have traces with the same relation. -/
theorem trace_image {n m a b a' b' : ℕ} {J : List (Fin n) → List (Fin m) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H}
    {V : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → F}
    (hJ : IsMixedSobolevJet a b J) (hV : IsMixedSobolevJet a' b' V) (ha : n < 2 * a)
    (ha' : n < 2 * a')
    (image : (fun z => I (V [] [] z)) =ᵐ[volume] J [] []) (X : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      I (traceJet V [] [] (X, y)) = traceJet J [] [] (X, y) := by
  have slices : ∀ᵐ X' ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), X' ∈ ball 0 (‖X‖ + 1) →
      ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
        I (traceJet V [] [] (X', y)) = traceJet J [] [] (X', y) := by
    filter_upwards [Measure.ae_ae_of_ae_prod image, hJ.traceJet_ae (u := []) (v := []) (by simpa)
      (by simp), hV.traceJet_ae (u := []) (v := []) (by simpa) (by simp)] with X h₁ h₂ h₃ _
    filter_upwards [h₁, h₂, h₃] with y h₁ h₂ h₃
    rw [h₂, h₃, ← h₁]
  obtain ⟨x, hx, lim⟩ := exists_seq_of_ae slices (mem_ball_zero_iff.mpr (lt_add_one ‖X‖))
  obtain ⟨φ, hφ, convJ⟩ := exists_ae_subseq (finite_singleton ())
    (T := fun _ => mixedTrace (fun w => J (w ++ [])) [])
    (fun _ _ => hJ.continuous_trace (by simpa) (by simp)) lim
  obtain ⟨ψ, hψ, convV⟩ := exists_ae_subseq (finite_singleton ())
    (T := fun _ => mixedTrace (fun w => V (w ++ [])) [])
    (fun _ _ => hV.continuous_trace (by simpa) (by simp)) (lim.comp hφ.tendsto_atTop)
  filter_upwards [convJ () rfl, convV () rfl, ae_all_iff.mpr hx] with y h₁ h₂ h₃
  exact tendsto_nhds_unique (((I.continuous.tendsto _).comp h₂).congr fun k => h₃ _)
    (h₁.comp hψ.tendsto_atTop)

/-- The equation at the limit of a sequence of slices, at one `y`. -/
private theorem law_limit {x : ℕ → MixedSobolev.PartialWaveSpace d} {X : MixedSobolev.PartialWaveSpace d}
    (hx : Tendsto x atTop (𝓝 X)) {y : Phys} (law : ∀ k, LiftedLaw I A κ ζ μ Θ L W V (x k, y))
    (hL : ∀ u v, u.length ≤ 2 → v.length ≤ 2 →
      Tendsto (fun k => L u v (x k, y)) atTop (𝓝 (L u v (X, y))))
    (hW : Tendsto (fun k => W [] [] (x k, y)) atTop (𝓝 (W [] [] (X, y))))
    (hV : Tendsto (fun k => V [] [] (x k, y)) atTop (𝓝 (V [] [] (X, y))))
    (zero : X = 0 → ∀ j, L [j] [] (X, y) = 0) : LiftedLaw I A κ ζ μ Θ L W V (X, y) := by
  have h₀ := hL [] [] (by simp) (by simp)
  have source : Tendsto (fun k => liftedSource A κ ζ μ L W (x k, y)) atTop
      (𝓝 (liftedSource A κ ζ μ L W (X, y))) :=
    (((hW.add (((A y).continuous.tendsto _).comp h₀)).add (h₀.const_smul _)).sub
      ((tendsto_finsetSum _ fun j _ => tendsto_direction hx (hL [j] [] (by simp) (by simp))
        (fun h => zero h j) j).const_smul μ)).sub
      ((tendsto_finsetSum _ fun k _ => (hL [] [k] (by simp) (by simp)).const_smul _).const_smul ζ)
  have laplace := (tendsto_finsetSum Finset.univ fun j _ => hL [j, j] [] (by simp) (by simp)).add
    (tendsto_finsetSum Finset.univ fun k _ => hL [] [k, k] (by simp) (by simp))
  exact tendsto_nhds_unique (((hV.inner tendsto_const_nhds).sub
    ((laplace.inner tendsto_const_nhds).const_mul _)).congr law) (source.inner tendsto_const_nhds)

/-- The equation uses derivatives of order at most two in each variable. -/
private theorem law_congr
    {L' W' : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
    {V' : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F}
    {z : MixedSobolev.PartialWaveSpace d × Phys} (law : LiftedLaw I A κ ζ μ Θ L W V z)
    (hL : ∀ u v, u.length ≤ 2 → v.length ≤ 2 → L' u v z = L u v z) (hW : W' [] [] z = W [] [] z)
    (hV : V' [] [] z = V [] [] z) : LiftedLaw I A κ ζ μ Θ L' W' V' z := by
  have h₀ := hL [] [] (by simp) (by simp)
  have h₁ (j) := hL [j] [] (by simp) (by simp)
  have h₂ (j) := hL [j, j] [] (by simp) (by simp)
  have h₃ (k) := hL [] [k] (by simp) (by simp)
  have h₄ (k) := hL [] [k, k] (by simp) (by simp)
  rw [LiftedLaw, liftedSource] at law ⊢
  simpa only [h₀, h₁, h₂, h₃, h₄, hW, hV] using law

/-- **The equation of the lifted mode for every `X`.** -/
theorem lifted_law_trace (hL : IsMixedSobolevJet (d + 4) 2 L) (hW : IsMixedSobolevJet (d + 2) 2 W)
    (hV : IsMixedSobolevJet (d + 3) 2 V)
    (even : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), L [] [] (-z.1, z.2) = L [] [] z)
    (law : ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 r →
      LiftedLaw I A κ ζ μ Θ L W V z) {X : MixedSobolev.PartialWaveSpace d} (hX : X ∈ ball 0 r) :
    ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
      LiftedLaw I A κ ζ μ Θ (traceJet L) (traceJet W) (traceJet V) (X, y) := by
  have slices : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), X ∈ ball 0 r →
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 r →
        LiftedLaw I A κ ζ μ Θ (traceJet L) (traceJet W) (traceJet V) (X, y) := by
    have hL' (u : List (Fin (2 * d + 3))) (v : List (Fin 3)) :
        ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), u.length ≤ 2 → v.length ≤ 2 →
          ∀ᵐ y ∂(volume : Measure Phys), traceJet L u v (X, y) = L u v (X, y) := by
      by_cases h : u.length ≤ 2 ∧ v.length ≤ 2
      · exact (hL.traceJet_ae (by omega) h.2).mono fun X hX _ _ => hX
      · exact .of_forall fun X hu hv => absurd ⟨hu, hv⟩ h
    filter_upwards [Measure.ae_ae_of_ae_prod law, hW.traceJet_ae (u := []) (v := [])
      (by simp; omega) (by simp), hV.traceJet_ae (u := []) (v := []) (by simp; omega) (by simp),
      ae_all_iff.mpr fun u => ae_all_iff.mpr (hL' u)] with X h₁ h₂ h₃ h₄ hX
    have h₄' : ∀ᵐ y ∂(volume : Measure Phys), ∀ u v, u.length ≤ 2 → v.length ≤ 2 →
        traceJet L u v (X, y) = L u v (X, y) := by
      refine ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ?_
      by_cases h : u.length ≤ 2 ∧ v.length ≤ 2
      · exact (h₄ u v h.1 h.2).mono fun y hy _ _ => hy
      · exact .of_forall fun y hu hv => absurd ⟨hu, hv⟩ h
    filter_upwards [h₁, h₂, h₃, h₄'] with y law hW hV hL hy using law_congr (law hX hy) hL hW hV
  obtain ⟨x, hx, lim⟩ := exists_seq_of_ae slices hX
  let s : Set (List (Fin (2 * d + 3)) × List (Fin 3)) := {i | i.1.length ≤ 2 ∧ i.2.length ≤ 2}
  have fin : s.Finite := (List.finite_length_le _ 2).prod (List.finite_length_le _ 2)
  obtain ⟨φ₁, h₁, convL⟩ := exists_ae_subseq fin
    (T := fun i => mixedTrace (fun w => L (w ++ i.1)) i.2)
    (fun i hi => hL.continuous_trace (by have := hi.1; omega) hi.2) lim
  obtain ⟨φ₂, h₂, convW⟩ := exists_ae_subseq (finite_singleton ())
    (T := fun _ => mixedTrace (fun w => W (w ++ [])) [])
    (fun _ _ => hW.continuous_trace (by simp; omega) (by simp)) (lim.comp h₁.tendsto_atTop)
  obtain ⟨φ₃, h₃, convV⟩ := exists_ae_subseq (finite_singleton ())
    (T := fun _ => mixedTrace (fun w => V (w ++ [])) [])
    (fun _ _ => hV.continuous_trace (by simp; omega) (by simp))
    ((lim.comp h₁.tendsto_atTop).comp h₂.tendsto_atTop)
  have zero : ∀ᵐ y ∂(volume : Measure Phys), X = 0 → ∀ j, traceJet L [j] [] (X, y) = 0 := by
    by_cases h : X = 0
    · subst h
      have odd (j) := mixed_even_trace (2 * d + 3) 3 (d + 4) 2 (by omega) H L hL even j [] (by simp)
      filter_upwards [Lp.coeFn_zero H 2 (volume : Measure Phys)] with y hy _ j
      exact (congrArg (fun f : Lp H 2 (volume : Measure Phys) => f y) (odd j)).trans hy
    · exact .of_forall fun y h' => absurd h' h
  have convL' : ∀ᵐ y ∂(volume : Measure Phys), ∀ i ∈ s, Tendsto
      (fun k => (mixedTrace (fun w => L (w ++ i.1)) i.2 (x (φ₁ k)) : Phys → H) y) atTop
        (𝓝 ((mixedTrace (fun w => L (w ++ i.1)) i.2 X : Phys → H) y)) :=
    (ae_ball_iff fin.countable).mpr convL
  filter_upwards [convL', convW () rfl, convV () rfl, zero, ae_all_iff.mpr hx]
    with y hL hW hV zero law hy
  refine law_limit (((lim.comp h₁.tendsto_atTop).comp h₂.tendsto_atTop).comp h₃.tendsto_atTop)
    (fun k => law _ hy) (fun u v hu hv => ?_) (hW.comp h₃.tendsto_atTop) hV zero
  exact ((hL (u, v) ⟨hu, hv⟩).comp h₂.tendsto_atTop).comp h₃.tendsto_atTop

section Tested

variable {P : ℂ} {C' : ℝ} {z : MixedSobolev.PartialWaveSpace d × Phys}

private theorem eq_of_re {a b : ℂ} (h : a.re = b.re)
    (h' : (Complex.I * a).re = (Complex.I * b).re) : a = b := by
  refine Complex.ext h ?_
  simpa using h'

/-- Two real equations, for `Θ` and `i Θ`, give the complex equation. -/
theorem complex_pairing {x : F} {y : H} (lin : I (Complex.I • Θ) = Complex.I • I Θ)
    (h : inner ℝ x Θ = inner ℝ y (I Θ))
    (h' : inner ℝ x (Complex.I • Θ) = inner ℝ y (I (Complex.I • Θ))) :
    inner ℂ Θ x = inner ℂ (I Θ) y := by
  rw [← inner_conj_symm, ← inner_conj_symm (I Θ) y]
  refine congrArg _ (eq_of_re h ?_)
  rw [lin] at h'
  have := h'
  rw [← inner_smul_right, ← inner_smul_right]
  exact this

/-- The real part of a form in the second vector, for `Θ` and `i Θ`, gives the form. -/
theorem complex_form {u : F} {a : H} {B : F → ℂ} (lin : I (Complex.I • Θ) = Complex.I • I Θ)
    (scale : B (Complex.I • Θ) = Complex.I * B Θ)
    (h : (B Θ).re = (inner ℂ u Θ).re - (inner ℂ a (I Θ)).re - C' * (inner ℂ (I u) (I Θ)).re)
    (h' : (B (Complex.I • Θ)).re = (inner ℂ u (Complex.I • Θ)).re -
      (inner ℂ a (I (Complex.I • Θ))).re - C' * (inner ℂ (I u) (I (Complex.I • Θ))).re) :
    starRingEnd ℂ (B Θ) = inner ℂ Θ u - inner ℂ (I Θ) a - C' * inner ℂ (I Θ) (I u) := by
  have eq : B Θ = inner ℂ u Θ - inner ℂ a (I Θ) - C' * inner ℂ (I u) (I Θ) := by
    refine eq_of_re ?_ ?_
    · rw [h, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul]
    · rw [← scale, h', lin, inner_smul_right, inner_smul_right, inner_smul_right,
        ← Complex.re_ofReal_mul, ← Complex.sub_re, ← Complex.sub_re]
      refine congrArg Complex.re ?_
      ring
  rw [eq, map_sub, map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm,
    inner_conj_symm]

/-- The equation of the lifts at one point, with the potential on the axis put back into the form:
`P` is the form at the tags `(0, y)` between `Θ` and the mode. -/
theorem LiftedLaw.pairing (lin : I (Complex.I • Θ) = Complex.I • I Θ)
    (law : LiftedLaw I A (C' + ζ ^ 2 / 2) ζ μ Θ L W V z)
    (law' : LiftedLaw I A (C' + ζ ^ 2 / 2) ζ μ (Complex.I • Θ) L W V z)
    (image : I (V [] [] z) = L [] [] z)
    (form : P = inner ℂ Θ (V [] [] z) - inner ℂ (I Θ) (A z.2 (I (V [] [] z))) -
      C' * inner ℂ (I Θ) (I (V [] [] z))) :
    inner ℂ (I Θ) (-(1/2:ℝ) • ∑ k, L [] [k, k] z + ζ • ∑ k, (z.2 k / ‖z.2‖) • L [] [k] z -
        (ζ ^ 2 / 2) • L [] [] z) =
      inner ℂ (I Θ) ((1/2:ℝ) • ∑ j, L [j, j] [] z - μ • ∑ j, (z.1 j / ‖z.1‖) • L [j] [] z +
        (μ ^ 2 / 2) • L [] [] z + W [] [] z) - P := by
  have move {Φ : F} (h : LiftedLaw I A (C' + ζ ^ 2 / 2) ζ μ Φ L W V z) : inner ℝ (V [] [] z) Φ =
      inner ℝ ((1/2:ℝ) • (∑ j, L [j, j] [] z + ∑ k, L [] [k, k] z) +
        liftedSource A (C' + ζ ^ 2 / 2) ζ μ L W z) (I Φ) := by
    rw [inner_add_left, ← h, real_inner_smul_left]
    ring
  have scale : (C' : ℂ) * inner ℂ (I Θ) (L [] [] z) = inner ℂ (I Θ) (C' • L [] [] z) :=
    (inner_smul_right (I Θ) (L [] [] z) (C' : ℂ)).symm
  rw [form, complex_pairing lin (move law) (move law'), image, scale, ← inner_sub_right,
    ← inner_sub_right, ← inner_sub_right]
  refine congrArg _ ?_
  rw [liftedSource]
  module

end Tested

end LiftRegularity

end ThermalCrystals.Ground
