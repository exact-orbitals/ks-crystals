import ThermalCrystals.Ground.TwoHoleTailPhysicalChartNorming
import ThermalCrystals.Ground.PhysicalConormalNorming

/-!
# Full graph-norm domination of a shifted mask by a wider mask

`physical_yMass_le_wider_sections` needs `‖χ r • J₂ f‖² ≤ B ‖ψ r • J.full f‖²` in the full graph
norm of the chart (spectator coordinate and all transverse derivatives). The value-only domination
is not enough because the graph norm of `J₂ f` contains the transverse Leibniz term.

The route is a factorization: if `J₂ = M ∘ J.full` for a bounded operator `M` on the graph and
`|χ| ≤ ψ`, the domination holds with `B = ‖M‖²`. On the physical transverse
chart a mask with cutoff `f_a` factors through a mask with cutoff `f_b` with `f_a f_b = f_a`
(`mask_full_factor`): the spectator actions compose. The factor is again a mask, and its operator norm is
bounded by the sup norms of its cutoff, of the cutoff's first derivatives and of the two spectator
actions (`mask_full_norm_le`). These bounds do not change under translation of the cutoff, so the
constant is uniform in the shift.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

section generic

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- **Factorization from the spectator action.** The spectator coordinate determines a graph
vector, so masks compose on the graph as soon as their spectator actions compose. -/
theorem full_factor_of_form {G : AngularChartDomain F Q H n} (Ja Jb J₂ : G.Mask)
    (hform : ∀ q, J₂.form q = Ja.form (Jb.form q)) (f : F) :
    J₂.full f = Ja.full (Jb.full f) := by
  apply G.spec_inj
  rw [J₂.spec, Ja.spec, Jb.spec, hform]

/-- **Operator bound of a mask from bounds on its three actions.** If the graph norm splits into
the spectator norm and the transverse derivative norms, the form, value and derivative actions are
bounded by `a`, `b`, `c` and the kinetic coordinate by `e` times the spectator coordinate, then
`‖J f‖² ≤ (a² + 2 n (c e)² + 2 b²) ‖f‖²`. -/
theorem full_norm_sq_le_of_bounds {G : AngularChartDomain F Q H n} (J : G.Mask)
    (norming : ∀ f, ‖f‖ ^ 2 = ‖G.spectator f‖ ^ 2 + ∑ i, ‖G.dy i f‖ ^ 2)
    {a b c e : ℝ} (c0 : 0 ≤ c)
    (hform : ∀ q, ‖J.form q‖ ≤ a * ‖q‖) (hvalue : ∀ v, ‖J.value v‖ ≤ b * ‖v‖)
    (hderiv : ∀ i v, ‖J.derivative i v‖ ≤ c * ‖v‖)
    (hkin : ∀ f, ‖G.kinetic f‖ ≤ e * ‖G.spectator f‖) (f : F) :
    ‖J.full f‖ ^ 2 ≤ (a ^ 2 + 2 * (n : ℝ) * (c * e) ^ 2 + 2 * b ^ 2) * ‖f‖ ^ 2 := by
  have nf := norming f
  have nJ := norming (J.full f)
  have hs : ‖G.spectator (J.full f)‖ ≤ a * ‖G.spectator f‖ := by
    rw [J.spec]
    exact hform _
  have hd (i : Fin n) : ‖G.dy i (J.full f)‖ ^ 2 ≤
      2 * b ^ 2 * ‖G.dy i f‖ ^ 2 + 2 * (c * e) ^ 2 * ‖G.spectator f‖ ^ 2 := by
    rw [J.leibniz]
    have v1 := hvalue (G.dy i f)
    have v2 : ‖J.derivative i (G.kinetic f)‖ ≤ c * e * ‖G.spectator f‖ :=
      ((hderiv i _).trans (mul_le_mul_of_nonneg_left (hkin f) c0)).trans (le_of_eq (by ring))
    have tri := (norm_add_le (J.value (G.dy i f)) (J.derivative i (G.kinetic f))).trans
      (add_le_add v1 v2)
    refine (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans ?_
    nlinarith [sq_nonneg (b * ‖G.dy i f‖ - c * e * ‖G.spectator f‖)]
  have hsum : (∑ i, ‖G.dy i (J.full f)‖ ^ 2) ≤
      2 * b ^ 2 * (∑ i, ‖G.dy i f‖ ^ 2) + 2 * (n : ℝ) * (c * e) ^ 2 * ‖G.spectator f‖ ^ 2 := by
    calc (∑ i, ‖G.dy i (J.full f)‖ ^ 2) ≤
          ∑ i : Fin n, (2 * b ^ 2 * ‖G.dy i f‖ ^ 2 + 2 * (c * e) ^ 2 * ‖G.spectator f‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hd i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
  have hs2 : ‖G.spectator (J.full f)‖ ^ 2 ≤ a ^ 2 * ‖G.spectator f‖ ^ 2 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans (le_of_eq (by ring))
  have hD : 0 ≤ ∑ i, ‖G.dy i f‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  rw [nJ, nf]
  nlinarith [sq_nonneg ‖G.spectator f‖, mul_nonneg (sq_nonneg a) hD,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn) (sq_nonneg (c * e))) hD,
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg b)) (sq_nonneg ‖G.spectator f‖)]

end generic

namespace TransverseDomain

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "volY" => (volume : Measure Phys)

section factor

variable (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

set_option maxHeartbeats 800000 in
omit [CompleteSpace Q] in
/-- The form identity for three masks kept opaque: only their a.e. form readouts are used, so no
mask definition is unfolded. -/
theorem form_factor_of_ae (Ja Jb J₂ : (supportedChart E inj mY).Mask)
    (TQa TQb TQ₂ : Q →L[ℂ] Q) (fa fb : Phys → ℝ)
    (ha : ∀ u : supported Q mY, ⇑((Ja.form u).val) =ᵐ[volY] fun y => fa y • TQa (u.val y))
    (hb : ∀ u : supported Q mY, ⇑((Jb.form u).val) =ᵐ[volY] fun y => fb y • TQb (u.val y))
    (h₂ : ∀ u : supported Q mY, ⇑((J₂.form u).val) =ᵐ[volY] fun y => fa y • TQ₂ (u.val y))
    (compQ : ∀ q, TQa (TQb q) = TQ₂ q) (flat : ∀ y, fa y * fb y = fa y) (q : supported Q mY) :
    J₂.form q = Ja.form (Jb.form q) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h₂ q, ha (Jb.form q), hb q] with y h1 h2 h3
  rw [h1, h2, h3, TQa.map_smul_of_tower, smul_smul, flat, compQ]

set_option maxHeartbeats 800000 in
omit [CompleteSpace Q] in
/-- The spectator actions of plateau masks compose: the form of the mask of `(T₂, f_a)` is the
form of the mask of `(Tₐ, f_a)` after the form of the mask of `(T_b, f_b)`. -/
theorem mask_form_factor
    (TQa : Q →L[ℂ] Q) (TKa : K →L[ℂ] K) (sa : ∀ q, E (TQa q) = TKa (E q)) (selfa : TKa.adjoint = TKa)
    (fa : Phys → ℝ) (sfa : ContDiff ℝ ∞ fa) (cfa : HasCompactSupport fa)
    (TQb : Q →L[ℂ] Q) (TKb : K →L[ℂ] K) (sb : ∀ q, E (TQb q) = TKb (E q)) (selfb : TKb.adjoint = TKb)
    (fb : Phys → ℝ) (sfb : ContDiff ℝ ∞ fb) (cfb : HasCompactSupport fb)
    (TQ₂ : Q →L[ℂ] Q) (TK₂ : K →L[ℂ] K) (s₂ : ∀ q, E (TQ₂ q) = TK₂ (E q)) (self₂ : TK₂.adjoint = TK₂)
    (compQ : ∀ q, TQa (TQb q) = TQ₂ q) (flat : ∀ y, fa y * fb y = fa y)
    (q : supported Q mY) :
    (mask E inj mY TQ₂ TK₂ s₂ self₂ fa sfa cfa).form q =
      (mask E inj mY TQa TKa sa selfa fa sfa cfa).form
        ((mask E inj mY TQb TKb sb selfb fb sfb cfb).form q) := by
  have h := form_factor_of_ae E inj mY (mask E inj mY TQa TKa sa selfa fa sfa cfa)
    (mask E inj mY TQb TKb sb selfb fb sfb cfb) (mask E inj mY TQ₂ TK₂ s₂ self₂ fa sfa cfa)
    TQa TQb TQ₂ fa fb (mask_form_ae E inj mY TQa TKa sa selfa fa sfa cfa)
    (mask_form_ae E inj mY TQb TKb sb selfb fb sfb cfb)
    (mask_form_ae E inj mY TQ₂ TK₂ s₂ self₂ fa sfa cfa) compQ flat q
  exact h

/-- **Plateau factorization of masks.** Let `f_b` equal one on the support of `f_a`, with
`f_a ∂_i f_b = 0` and `(∂_i f_a) f_b = ∂_i f_a`, and let the spectator actions compose:
`T₂ = Tₐ ∘ T_b`. Then the mask of `(T₂, f_a)` is the mask of `(Tₐ, f_a)` after the mask of
`(T_b, f_b)`. -/
theorem mask_full_factor
    (TQa : Q →L[ℂ] Q) (TKa : K →L[ℂ] K) (sa : ∀ q, E (TQa q) = TKa (E q)) (selfa : TKa.adjoint = TKa)
    (fa : Phys → ℝ) (sfa : ContDiff ℝ ∞ fa) (cfa : HasCompactSupport fa)
    (TQb : Q →L[ℂ] Q) (TKb : K →L[ℂ] K) (sb : ∀ q, E (TQb q) = TKb (E q)) (selfb : TKb.adjoint = TKb)
    (fb : Phys → ℝ) (sfb : ContDiff ℝ ∞ fb) (cfb : HasCompactSupport fb)
    (TQ₂ : Q →L[ℂ] Q) (TK₂ : K →L[ℂ] K) (s₂ : ∀ q, E (TQ₂ q) = TK₂ (E q)) (self₂ : TK₂.adjoint = TK₂)
    (compQ : ∀ q, TQa (TQb q) = TQ₂ q) (flat : ∀ y, fa y * fb y = fa y)
    (w : graph (embed E mY)) :
    (mask E inj mY TQ₂ TK₂ s₂ self₂ fa sfa cfa).full w =
      (mask E inj mY TQa TKa sa selfa fa sfa cfa).full ((mask E inj mY TQb TKb sb selfb fb sfb cfb).full w) := by
  have hform := mask_form_factor E inj mY TQa TKa sa selfa fa sfa cfa TQb TKb sb selfb fb sfb cfb
    TQ₂ TK₂ s₂ self₂ compQ flat
  have h := full_factor_of_form (G := supportedChart E inj mY)
    (mask E inj mY TQa TKa sa selfa fa sfa cfa) (mask E inj mY TQb TKb sb selfb fb sfb cfb)
    (mask E inj mY TQ₂ TK₂ s₂ self₂ fa sfa cfa) hform w
  exact h

omit [CompleteSpace Q] [CompleteSpace K] in
/-- The supported embedding is bounded by the spectator embedding. -/
theorem norm_embed_le (s : supported Q mY) : ‖embed E mY s‖ ≤ ‖E‖ * ‖s‖ := by
  change ‖embed E mY s‖ ≤ ‖E‖ * ‖s.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [embed_ae E mY s] with y hy
  rw [hy]
  exact E.le_opNorm _

/-- The kinetic coordinate of the supported chart is bounded by `‖E‖` times the spectator
coordinate. -/
theorem supportedChart_kinetic_le (w : graph (embed E mY)) :
    ‖(supportedChart E inj mY).kinetic w‖ ≤ ‖E‖ * ‖(supportedChart E inj mY).spectator w‖ :=
  norm_embed_le E mY _

/-- **Operator bound of a mask on the graph.** With `|f| ≤ A`, `|∂_i f| ≤ A'` and the spectator
actions bounded by `τQ`, `τK`, the full mask satisfies
`‖J w‖² ≤ (A² τQ² + 6 A'² τK² ‖E‖² + 2 A² τK²) ‖w‖²`. The constant depends only on these sup
norms, so it does not change under translation of the cutoff. -/
theorem mask_full_norm_sq_le (TQ : Q →L[ℂ] Q) (TK : K →L[ℂ] K) (same : ∀ q, E (TQ q) = TK (E q))
    (self : TK.adjoint = TK) (f : Phys → ℝ) (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    {A A' : ℝ} (hA : ∀ y, |f y| ≤ A) (hA' : ∀ y i, |cutoffPartial f i y| ≤ A')
    (w : graph (embed E mY)) :
    ‖(mask E inj mY TQ TK same self f sf cf).full w‖ ^ 2 ≤
      (A ^ 2 * ‖TQ‖ ^ 2 + 6 * (A' ^ 2 * ‖TK‖ ^ 2 * ‖E‖ ^ 2) + 2 * (A ^ 2 * ‖TK‖ ^ 2)) * ‖w‖ ^ 2 := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have A0' : 0 ≤ A' := (abs_nonneg _).trans (hA' 0 0)
  have hform : ∀ q, ‖(mask E inj mY TQ TK same self f sf cf).form q‖ ≤ (A * ‖TQ‖) * ‖q‖ := by
    intro q
    change ‖((mask E inj mY TQ TK same self f sf cf).form q).val‖ ≤ (A * ‖TQ‖) * ‖q.val‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mask_form_ae E inj mY TQ TK same self f sf cf q] with y hy
    rw [hy, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hA y) (TQ.le_opNorm _) (norm_nonneg _) A0
  have hvalue : ∀ v, ‖(mask E inj mY TQ TK same self f sf cf).value v‖ ≤ (A * ‖TK‖) * ‖v‖ := by
    intro v
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mask_value_ae E inj mY TQ TK same self f sf cf v] with y hy
    rw [hy, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hA y) (TK.le_opNorm _) (norm_nonneg _) A0
  have hderiv : ∀ i v, ‖(mask E inj mY TQ TK same self f sf cf).derivative i v‖ ≤
      (A' * ‖TK‖) * ‖v‖ := by
    intro i v
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mask_derivative_ae E inj mY TQ TK same self f sf cf i v] with y hy
    rw [hy, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hA' y i) (TK.le_opNorm _) (norm_nonneg _) A0'
  have g := full_norm_sq_le_of_bounds (mask E inj mY TQ TK same self f sf cf)
    (supportedChart_norming E inj mY) (mul_nonneg A0' (norm_nonneg TK)) hform hvalue hderiv (supportedChart_kinetic_le E inj mY) w
  refine g.trans (le_of_eq ?_)
  push_cast
  ring

end factor

end TransverseDomain

end ThermalCrystals.Ground.ColumnEngine
