import ThermalCrystals.Ground.OneHoleJetRowIMS
import ThermalCrystals.Ground.OneHoleJetRowMask

/-! # The one-hole chart form of the one-tag chart (row step R4)

On a realization of the shifted exterior form, the shifted one-hole pair at each small
displacement is a bounded sesquilinear form of the realization carrier. The frozen form
of the chart is twice the carrier inner product and the spectator increment is twice the
displacement increment of the shifted pair. The chart form then equals twice the regular
pair plus the realization shift.

The increments commute with a spectator gate, the gate localizes the form with the gate's
spectator gradients as IMS derivatives, and on a small ball the chart form is coercive with
unit coefficient. All jet constants of the increment are uniform.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open ColumnEngine GateKinetic PhysicalBoundary Transport

private theorem apply_add_null {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (G z : V →L⋆[ℂ] V →L[ℂ] ℂ) (hz : ∀ p q, z p q = 0) (p q : V) : (G + z) p q = G p q := by
  rw [add_apply, add_apply, hz, add_zero]

private theorem apply_add_add {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (F G z : V →L⋆[ℂ] V →L[ℂ] ℂ) (hz : ∀ p q, z p q = 0) (p q : V) :
    (F + (G + z)) p q = F p q + G p q := by
  rw [add_apply, add_apply, apply_add_null G z hz]

section OneTagChart

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A one-tag chart form from scalar data.** Let a mask of a one-tag chart act through an
operator `T` of an ambient space under an evaluation `ev`. Suppose the carrier inner product
is the pairing `R 0` plus `N` times the ambient inner product, the increment `spec` is twice
the displacement increment of `R`, and the increment commutes with `T`. Suppose also that
`R` is localized by `T` with gradient energy a quarter of the squared derivatives, and is
coercive at twice its value. Then the frozen form `2⟪·,·⟫` with this increment is a chart
form with no selected pair and no coercivity shift, and its full form is `2 (R + N⟪·,·⟫)`. -/
theorem exists_oneTag_chart_form {emb : V →L[ℂ] H} {inj : Function.Injective emb}
    (J : (AngularChartDomain.oneTag emb inj).Mask) (ev : V →L[ℂ] H) (T : H →L[ℂ] H)
    (hform : ∀ f, ev (J.form f) = T (ev f)) (hT : T.adjoint = T)
    {U : Set Phys} (hU : IsOpen U) {k m : ℕ} {C₁ : ℝ} (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hC₁ : ∀ j ≤ k, B j ≤ C₁)
    (R : Phys → H → H → ℂ) (N : ℝ) (spec : Phys → V →L⋆[ℂ] V →L[ℂ] ℂ)
    (smooth : ∀ f h, ContDiffOn ℝ ∞ (fun x => spec x f h) U)
    (bound : ∀ j, ∀ x ∈ U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => spec y f h) x‖ ≤ B j*‖f‖*‖h‖)
    (hrep : ∀ p q, ⟪p, q⟫_ℂ = R 0 (ev p) (ev q) + (N:ℂ) * ⟪ev p, ev q⟫_ℂ)
    (hspec : ∀ x ∈ U, ∀ p q, spec x p q = 2 * (R x (ev p) (ev q) - R 0 (ev p) (ev q)))
    (hcomm : ∀ x ∈ U, ∀ u w,
      R x (T (T u)) w - R 0 (T (T u)) w = R x (T u) (T w) - R 0 (T u) (T w))
    (der : Fin m → V →L[ℂ] H)
    (hims : ∀ x ∈ U, ∀ f, (R x (T (ev f)) (T (ev f))).re =
      (R x (T (T (ev f))) (ev f)).re + (∑ i, ‖der i f‖^2)/4)
    (hcoer : ∀ x ∈ U, ∀ f, ‖f‖^2 ≤ 2*((R x (ev f) (ev f)).re + N*‖ev f‖^2)) :
    ∃ A : J.ChartForm U k m 0 C₁ 0, A.derivative = der ∧ ∃ F₀ : ConormalChartForm V U,
      (∀ x ∈ U, F₀.val x = A.full x) ∧
      ∀ x ∈ U, ∀ p q, F₀.val x p q = 2 * (R x (ev p) (ev q) + (N:ℂ) * ⟪ev p, ev q⟫_ℂ) := by
  obtain ⟨z, hz⟩ : ∃ z : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ p q, z p q = 0 := ⟨0, fun _ _ => rfl⟩
  have act (x : Phys) (hx : x ∈ U) (p q : V) :
      ((2:ℂ) • innerSL ℂ (E := V) + (spec x + z)) p q =
        2 * (R x (ev p) (ev q) + (N:ℂ) * ⟪ev p, ev q⟫_ℂ) := by
    rw [apply_add_add _ _ z hz, smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hrep,
      hspec x hx]
    ring
  have key (a b : ℂ) : (2*(a + (N:ℂ)*b)).re = 2*(a.re + N*b.re) := by
    simp [Complex.mul_re]
  have mult (x : Phys) (hx : x ∈ U) (f h : V) :
      (spec x + z) (J.form (J.form f)) h = (spec x + z) (J.form f) (J.form h) := by
    rw [apply_add_null _ z hz, apply_add_null _ z hz, hspec x hx, hspec x hx, hform, hform, hform,
      hcomm x hx]
  have imsF (x : Phys) (hx : x ∈ U) (f : V) :
      (((2:ℂ) • innerSL ℂ (E := V) + (spec x + z)) (J.form f) (J.form f)).re =
        (((2:ℂ) • innerSL ℂ (E := V) + (spec x + z)) (J.form (J.form f)) f).re +
          (∑ i, ‖der i f‖^2)/2 := by
    rw [act x hx, act x hx, hform, hform, hform, key, key]
    have hin : ⟪T (ev f), T (ev f)⟫_ℂ = ⟪T (T (ev f)), ev f⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hT]
    rw [hin]
    linarith [hims x hx f]
  have coerF (x : Phys) (hx : x ∈ U) (f : V) :
      ‖f‖^2 ≤ (((2:ℂ) • innerSL ℂ (E := V) + (spec x + z)) f f).re +
        0 * ‖(AngularChartDomain.oneTag emb inj).embed f‖^2 := by
    rw [act x hx, key, zero_mul, add_zero]
    have hs : (⟪ev f, ev f⟫_ℂ).re = ‖ev f‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (ev f)
    rw [hs]
    exact hcoer x hx f
  let A : J.ChartForm U k m 0 C₁ 0 :=
    { frozen := (2:ℂ) • innerSL ℂ (E := V)
      spec := spec
      pair := fun _ => z
      spec_smooth := fun f h => (smooth f h).of_le (by simp)
      pair_smooth := fun f h => by simp only [hz]; exact contDiffOn_const
      spec_bound := fun j hj x hx f h => (bound j x hx f h).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC₁ j hj) (norm_nonneg f))
          (norm_nonneg h))
      pair_bound := fun j hj x hx f h => by simp [hz]
      multiply := mult
      derivative := der
      ims := imsF
      coercive := coerF }
  let specC : ConormalChartForm V U :=
    { val := spec
      smooth := smooth
      bound := fun m => ⟨∑ j ∈ Finset.range (m+1), B j, Finset.sum_nonneg fun j _ => hB j,
        fun j hj x hx f h => (bound j x hx f h).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
            (norm_nonneg f)) (norm_nonneg h))⟩ }
  let F₀ := specC.addConstant hU ((2:ℂ) • innerSL ℂ (E := V))
  have F₀_apply (x : Phys) (p q : V) :
      F₀.val x p q = ((2:ℂ) • innerSL ℂ (E := V) + (spec x + z)) p q := by
    change (spec x + (2:ℂ) • innerSL ℂ (E := V)) p q = _
    rw [apply_add_add _ _ z hz, add_apply, add_apply, add_comm]
  refine ⟨A, rfl, F₀, fun x _ => ?_, fun x hx p q => (F₀_apply x p q).trans (act x hx p q)⟩
  ext p q
  rw [F₀_apply]
  rfl

end OneTagChart

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n_spec" => spectators M l

omit E in
/-- The realization evaluation takes values in the form domain. -/
theorem OneHoleShiftedExteriorForm.evaluation_mem {E : GroundCell M l hl}
    {g : GreenLocalRepresentative S E.cell.green} {X : Cell} {δ' shift : ℝ}
    (Q : E.OneHoleShiftedExteriorForm g X δ' shift) (f : Q.Carrier) :
    OneHoleFormDomain X δ' (Q.evaluation f) :=
  (Set.ext_iff.mp Q.range_eq _).mp (Set.mem_range_self f)

/-- On a ball where the shifted pair is bounded by the carrier norms, it is a family of
bounded sesquilinear forms of the realization carrier. -/
theorem exists_oneHole_carrier_form (g : GreenLocalRepresentative S E.cell.green) {X : Cell}
    {δ' shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g X δ' shift) (C a K : ℝ)
    (bd : ∀ x : Phys, ‖x‖ ≤ a → ∀ f h : Q.Carrier,
      ‖E.oneHoleShiftedFormPair g X C x (Q.evaluation f) (Q.evaluation h)‖ ≤ K*‖f‖*‖h‖) :
    ∃ P : Phys → Q.Carrier →L⋆[ℂ] Q.Carrier →L[ℂ] ℂ, ∀ x, ‖x‖ ≤ a → ∀ f h,
      P x f h = E.oneHoleShiftedFormPair g X C x (Q.evaluation f) (Q.evaluation h) := by
  classical
  have chooseAt (x : Phys) (hx : ‖x‖ ≤ a) : ∃ A : Q.Carrier →L⋆[ℂ] Q.Carrier →L[ℂ] ℂ, ∀ f h,
      A f h = E.oneHoleShiftedFormPair g X C x (Q.evaluation f) (Q.evaluation h) := by
    let p (f h : Q.Carrier) := E.oneHoleShiftedFormPair g X C x (Q.evaluation f) (Q.evaluation h)
    have dom (f : Q.Carrier) := Q.evaluation_mem f
    have sym (f h : Q.Carrier) : p f h = conj (p h f) :=
      (E.oneHoleShiftedFormPair_conj g X C x _ _).symm
    have addR (f h₁ h₂ : Q.Carrier) : p f (h₁ + h₂) = p f h₁ + p f h₂ := by
      simp only [p, map_add]
      exact E.oneHoleShiftedFormPair_add_right g X δ' C x (dom f) (dom h₁) (dom h₂)
    have smulR (c : ℂ) (f h : Q.Carrier) : p f (c • h) = c * p f h := by
      simp only [p, map_smul]
      exact E.oneHoleShiftedFormPair_smul_right g X C x _ _ c
    let L : Q.Carrier →ₗ⋆[ℂ] Q.Carrier →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) p
      (fun f₁ f₂ h => by rw [sym, addR, map_add, ← sym, ← sym])
      (fun c f h => by rw [sym, smulR, map_mul, ← sym, smul_eq_mul])
      addR
      (fun c f h => by rw [smulR, RingHom.id_apply, smul_eq_mul])
    exact ⟨L.mkContinuous₂ K (bd x hx), fun _ _ => rfl⟩
  let A x := if hx : ‖x‖ ≤ a then (chooseAt x hx).choose else 0
  exact ⟨A, fun x hx f h => by simpa [A, hx] using (chooseAt x hx).choose_spec f h⟩

/-- **Half coercivity on a small ball.** If the first displacement derivative of the shifted
diagonal is bounded by `K₁` times its value at the centre, the shifted form at a displacement
`x` with `K₁ ‖x‖ ≤ 1/2` is at least half its value at the centre. -/
theorem oneHole_form_half (g : GreenLocalRepresentative S E.cell.green) {X : Cell} {δ' a C K₁ : ℝ}
    {v : ColumnSpace S n_spec} (hv : OneHoleFormDomain X δ' v)
    (nonneg : 0 ≤ E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) 0 v + C*‖v‖^2)
    (jet : ∀ y : Phys, ‖y‖ ≤ a →
      ContDiffAt ℝ ∞ (fun z => E.oneHoleShiftedFormPair g X C z v v) y ∧
      ‖iteratedFDeriv ℝ 1 (fun z => E.oneHoleShiftedFormPair g X C z v v) y‖ ≤
        K₁ * (E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) 0 v + C*‖v‖^2))
    {x : Phys} (hx : ‖x‖ ≤ a) (hxK : K₁ * ‖x‖ ≤ 1/2) :
    E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) 0 v + C*‖v‖^2 ≤
      2 * (E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) x v + C*‖v‖^2) := by
  let Z := twoHoleSiteCharge M l hl X
  let q (y : Phys) := E.oneHoleRegularForm g X Z y v + C*‖v‖^2
  let p (y : Phys) := E.oneHoleShiftedFormPair g X C y v v
  have hp (y : Phys) : p y = (q y : ℂ) := E.oneHoleShiftedFormPair_diag g X δ' C y hv
  have h0 : ‖(0 : Phys)‖ ≤ a := by simpa using (norm_nonneg x).trans hx
  have mvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := p) (C := K₁ * q 0)
    (s := closedBall (0 : Phys) a)
    (fun y hy => ((jet y (mem_closedBall_zero_iff.mp hy)).1.differentiableAt (by simp)))
    (fun y hy => by
      rw [← norm_iteratedFDeriv_one]
      exact (jet y (mem_closedBall_zero_iff.mp hy)).2)
    (convex_closedBall 0 a) (mem_closedBall_zero_iff.mpr h0) (mem_closedBall_zero_iff.mpr hx)
  rw [hp, hp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_zero] at mvt
  have step : K₁ * q 0 * ‖x‖ ≤ q 0 / 2 := by
    calc K₁ * q 0 * ‖x‖ = q 0 * (K₁ * ‖x‖) := by ring
         _ ≤ q 0 * (1/2) := mul_le_mul_of_nonneg_left hxK nonneg
         _ = q 0 / 2 := by ring
  have := (abs_le.mp (mvt.trans step)).1
  change q 0 ≤ 2 * q x
  linarith

/-- The displacement increment of the shifted pair is the increment of the regular pair. -/
theorem oneHoleShiftedFormPair_sub (g : GreenLocalRepresentative S E.cell.green) (X : Cell)
    (C : ℝ) (x y : Phys) (u v : ColumnSpace S n_spec) :
    E.oneHoleShiftedFormPair g X C x u v - E.oneHoleShiftedFormPair g X C y u v =
      E.oneHoleRegularFormPair g X (twoHoleSiteCharge M l hl X) x u v -
        E.oneHoleRegularFormPair g X (twoHoleSiteCharge M l hl X) y u v := by
  simp only [oneHoleShiftedFormPair]
  ring

set_option maxHeartbeats 400000 in
/-- **The one-hole chart form (R4).** On a realization of the shifted exterior form, a
spectator gate and a ball of radius `r` on which the first jet constant is at most `1/(2r)`,
the frozen form `2⟪·,·⟫` with spectator increment twice the displacement increment of the
shifted pair is a chart form of order `k` with no selected pair and no coercivity shift. Its
IMS derivatives are `√2` times the gate's spectator gradients. Its full form is twice the
regular pair plus the realization shift. -/
theorem exists_oneHole_chart_form (g : GreenLocalRepresentative S E.cell.green) {X : Cell}
    {δ' shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g X δ' shift)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation))
    {gate : Rep n_spec} (d : FirstDerivatives S gate)
    (sym : ∀ (π : Equiv.Perm (Fin n_spec)) q, gate (q ∘ π) = gate q)
    {a C r : ℝ} (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j) (hr : 0 < r) (hra : r ≤ a)
    (hrK : K 1 * r ≤ 1/2) (hC : C ≤ shift + oneHoleNuclearPart M l hl g X 0)
    (coer : ∀ w, OneHoleFormDomain X δ' w →
      ‖w‖^2 ≤ E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) 0 w + C*‖w‖^2)
    (jet : ∀ u v, OneHoleFormDomain X δ' u → OneHoleFormDomain X δ' v → ∀ x : Phys, ‖x‖ ≤ a →
      ContDiffAt ℝ ∞ (fun y => E.oneHoleShiftedFormPair g X C y u v) x ∧ ∀ j,
      ‖iteratedFDeriv ℝ j (fun y => E.oneHoleShiftedFormPair g X C y u v) x‖ ≤
        K j * (Real.sqrt (E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) 0 u + C*‖u‖^2) *
          Real.sqrt (E.oneHoleRegularForm g X (twoHoleSiteCharge M l hl X) 0 v + C*‖v‖^2)))
    (k : ℕ) :
    ∃ (A : (gateMask Q inj d sym).ChartForm (ball (0:Phys) r) k (n_spec * 3) 0
        (2*(∑ j ∈ Finset.range (k+1), K j) + 2*K 0) 0)
      (F₀ : ConormalChartForm Q.Carrier (ball (0:Phys) r)),
      (∀ x ∈ ball (0:Phys) r, F₀.val x = A.full x) ∧
      (∀ i, ∃ c : ℝ, 0 ≤ c ∧ ∀ f, ‖A.derivative i f‖ ≤
        c * ‖(AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).embed f‖) ∧
      (∀ f, ∑ i, ‖A.derivative i f‖ ^ 2 =
        2 * ∑ i, ∑ j, ‖columnMult S (d.d i j) (Q.evaluation f)‖ ^ 2) ∧
      ∀ x ∈ ball (0:Phys) r, ∀ p q, F₀.val x p q =
        2 * (E.oneHoleRegularFormPair g X (twoHoleSiteCharge M l hl X) x (Q.evaluation p)
            (Q.evaluation q) +
          ((shift + oneHoleNuclearPart M l hl g X 0 : ℝ) : ℂ) *
            ⟪Q.evaluation p, Q.evaluation q⟫_ℂ) := by
  classical
  set Z := twoHoleSiteCharge M l hl X with hZ
  set N := shift + oneHoleNuclearPart M l hl g X 0 with hN
  let ev := Q.evaluation
  let Q₀ (w : ColumnSpace S n_spec) := E.oneHoleRegularForm g X Z 0 w + C*‖w‖^2
  have dom (f : Q.Carrier) : OneHoleFormDomain X δ' (ev f) := Q.evaluation_mem f
  have Q₀nn (w) (hw : OneHoleFormDomain X δ' w) : 0 ≤ Q₀ w := (sq_nonneg _).trans (coer w hw)
  have normsq (f : Q.Carrier) : ‖f‖^2 = E.oneHoleRegularForm g X Z 0 (ev f) + N*‖ev f‖^2 := by
    rw [← E.re_oneHoleShiftedFormPair g X δ' N 0 (dom f), ← Q.represents f f]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  have Q₀le (f : Q.Carrier) : Q₀ (ev f) ≤ ‖f‖^2 := by
    rw [normsq]
    have : C*‖ev f‖^2 ≤ N*‖ev f‖^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
    simp only [Q₀]
    linarith
  have sqrtle (f : Q.Carrier) : Real.sqrt (Q₀ (ev f)) ≤ ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f)]
    exact Real.sqrt_le_sqrt (Q₀le f)
  have jb (j : ℕ) (x : Phys) (hx : ‖x‖ ≤ a) (f h : Q.Carrier) :
      ‖iteratedFDeriv ℝ j (fun y => E.oneHoleShiftedFormPair g X C y (ev f) (ev h)) x‖ ≤
        K j*‖f‖*‖h‖ := by
    refine ((jet _ _ (dom f) (dom h) x hx).2 j).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (sqrtle f) (sqrtle h) (Real.sqrt_nonneg _) (norm_nonneg _)) (hK j)
  obtain ⟨P, hP⟩ := E.exists_oneHole_carrier_form g Q C a (K 0) (fun x hx f h => by
    simpa only [norm_iteratedFDeriv_zero] using jb 0 x hx f h)
  have h0 : ‖(0:Phys)‖ ≤ a := by simpa using hr.le.trans hra
  have inU (x : Phys) (hx : x ∈ ball (0:Phys) r) : ‖x‖ ≤ a :=
    (mem_ball_zero_iff.mp hx).le.trans hra
  let pf (f h : Q.Carrier) (y : Phys) := E.oneHoleShiftedFormPair g X C y (ev f) (ev h)
  obtain ⟨spec, spec_apply⟩ : ∃ spec : Phys → Q.Carrier →L⋆[ℂ] Q.Carrier →L[ℂ] ℂ,
      ∀ x : Phys, ‖x‖ ≤ a → ∀ f h : Q.Carrier, spec x f h = 2 * (pf f h x - pf f h 0) :=
    ⟨fun x => (2:ℂ) • (P x - P 0), fun x hx f h => by
      simp only [smul_apply, sub_apply, smul_eq_mul, hP x hx, hP 0 h0, pf, ev]⟩
  have near (x : Phys) (hx : x ∈ ball (0:Phys) r) (f h : Q.Carrier) :
      (fun y => spec y f h) =ᶠ[𝓝 x] (fun y => (2:ℂ) • (pf f h y - pf f h 0)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [spec_apply y (inU y hy), smul_eq_mul]
  have smooth (f h : Q.Carrier) : ContDiffOn ℝ ∞ (fun y => spec y f h) (ball (0:Phys) r) :=
    fun x hx => ((((jet _ _ (dom f) (dom h) x (inU x hx)).1.sub contDiffAt_const).const_smul
      (2:ℂ)).congr_of_eventuallyEq (near x hx f h)).contDiffWithinAt
  have bound (j : ℕ) (x : Phys) (hx : x ∈ ball (0:Phys) r) (f h : Q.Carrier) :
      ‖iteratedFDeriv ℝ j (fun y => spec y f h) x‖ ≤ (2*K j + 2*K 0)*‖f‖*‖h‖ := by
    rw [((near x hx f h).iteratedFDeriv ℝ j).eq_of_nhds]
    have sm := (jet _ _ (dom f) (dom h) x (inU x hx)).1
    rw [iteratedFDeriv_const_smul_apply' ((sm.sub contDiffAt_const).of_le (by simp)), norm_smul,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    cases j with
    | zero =>
      simp only [norm_iteratedFDeriv_zero]
      have b1 := jb 0 x (inU x hx) f h
      have b2 := jb 0 0 h0 f h
      simp only [norm_iteratedFDeriv_zero] at b1 b2
      calc 2 * ‖pf f h x - pf f h 0‖ ≤ 2 * (K 0*‖f‖*‖h‖ + K 0*‖f‖*‖h‖) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add b1 b2)) (by norm_num)
        _ = _ := by ring
    | succ j =>
      rw [show (fun y => pf f h y - pf f h 0) = pf f h - fun _ => pf f h 0 from rfl,
        iteratedFDeriv_sub_apply (sm.of_le (by simp)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      have b := jb (j+1) x (inU x hx) f h
      have : 0 ≤ 2*K 0*‖f‖*‖h‖ := by have := hK 0; positivity
      calc 2 * ‖iteratedFDeriv ℝ (j+1) (pf f h) x‖ ≤ 2 * (K (j+1)*‖f‖*‖h‖) :=
            mul_le_mul_of_nonneg_left b (by norm_num)
        _ ≤ _ := by nlinarith
  -- the gate and its IMS derivatives
  let T := gateCLM S n_spec gate
  have hTv (v : ColumnSpace S n_spec) : T v = columnMult S gate v := gateCLM_apply gate v
  let e : Fin n_spec × Fin 3 ≃ Fin (n_spec * 3) := finProdFinEquiv
  let der (i : Fin (n_spec*3)) : Q.Carrier →L[ℂ] ColumnSpace S n_spec :=
    (Real.sqrt 2 : ℂ) • (gateCLM S n_spec (d.d (e.symm i).1 (e.symm i).2)).comp Q.evaluation
  have der_apply (i : Fin (n_spec*3)) (f : Q.Carrier) :
      der i f = (Real.sqrt 2 : ℂ) • columnMult S (d.d (e.symm i).1 (e.symm i).2) (ev f) := by
    simp only [der, smul_apply, ContinuousLinearMap.comp_apply, gateCLM_apply]
    rfl
  have sq2 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have dersum (f : Q.Carrier) :
      ∑ i, ‖der i f‖^2 = 2 * ∑ i, ∑ j, ‖columnMult S (d.d i j) (ev f)‖^2 := by
    simp only [der_apply, norm_smul, sq2, mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
      ← Finset.mul_sum]
    congr 1
    rw [← Fintype.sum_prod_type']
    exact e.symm.sum_comp (fun p : Fin n_spec × Fin 3 => ‖columnMult S (d.d p.1 p.2) (ev f)‖ ^ 2)
  let R (x : Phys) (u w : ColumnSpace S n_spec) := E.oneHoleRegularFormPair g X Z x u w
  have hKx (x : Phys) (hx : x ∈ ball (0:Phys) r) : K 1 * ‖x‖ ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (hK 1)).trans hrK
  have hgen := exists_oneTag_chart_form (gateMask Q inj d sym) ev T
    (fun f => (gateMask_form Q inj d sym f).trans (hTv _).symm) (gateCLM_adjoint gate)
    (U := ball (0:Phys) r) (k := k) (C₁ := 2*(∑ j ∈ Finset.range (k+1), K j) + 2*K 0)
    isOpen_ball (fun j => 2*K j + 2*K 0) (fun j => by have := hK j; have := hK 0; positivity)
    (fun j hj => by
      have := Finset.single_le_sum (fun i _ => hK i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      linarith)
    R N spec smooth bound
    (fun p q => by rw [Q.represents]; rfl)
    (fun x hx p q => by
      rw [spec_apply x (inU x hx) p q]
      exact congrArg (2 * ·) (E.oneHoleShiftedFormPair_sub g X C x 0 (ev p) (ev q)))
    (fun x _ u w => by
      simp only [R, hTv]
      exact E.oneHoleRegularFormPair_sub_gate' g X Z x 0 gate u w)
    der
    (fun x _ f => by
      have ims := E.oneHoleRegularFormPair_gate_ims g X δ' Z x d sym (dom f)
      simp only [R, hTv]
      rw [dersum]
      linarith)
    (fun x hx f => by
      have hre := E.re_oneHoleRegularFormPair g X δ' Z x (dom f)
      have hn := normsq f
      simp only [R]
      have hxK := hKx x hx
      have half := E.oneHole_form_half g (dom f) (Q₀nn _ (dom f))
        (fun y hy => ⟨(jet _ _ (dom f) (dom f) y hy).1, by
          have := (jet _ _ (dom f) (dom f) y hy).2 1
          rwa [Real.mul_self_sqrt (Q₀nn _ (dom f))] at this⟩) (inU x hx) hxK
      have : C*‖ev f‖^2 ≤ N*‖ev f‖^2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)
      have : 0 ≤ (N - C)*‖ev f‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith)
  have hR (x : Phys) (u w : ColumnSpace S n_spec) : R x u w = E.oneHoleRegularFormPair g X Z x u w :=
    rfl
  clear_value T der R pf Q₀
  obtain ⟨A, hder, F₀, same, val⟩ := hgen
  refine ⟨A, F₀, same, fun i => ⟨‖d.d (e.symm i).1 (e.symm i).2‖, norm_nonneg _, fun f => ?_⟩,
    fun f => by rw [hder]; exact dersum f, fun x hx p q => by rw [val x hx p q, hR]⟩
  rw [hder]
  change ‖der i f‖ ≤ _ * ‖(Real.sqrt 2 : ℂ) • ev f‖
  rw [der_apply, norm_smul, norm_smul, sq2]
  calc Real.sqrt 2 * ‖columnMult S (d.d (e.symm i).1 (e.symm i).2) (ev f)‖ ≤
        Real.sqrt 2 * (‖d.d (e.symm i).1 (e.symm i).2‖ * ‖ev f‖) :=
        mul_le_mul_of_nonneg_left (norm_columnMult_le _ _) (Real.sqrt_nonneg 2)
    _ = _ := by ring

end GroundCell

end ThermalCrystals.Ground
