module

public import ThermalCrystals.ForceBalanceFoldedSobolevRow
public import ThermalCrystals.Uniqueness.Fourier

/-! # The density summed over the lattice translates is in `L³`

The Fourier coefficients of a many-electron function are divided into rows. In one row the
frequency of one electron varies in a residue class, and everything else is fixed. Each row is an
`H¹` function on the unit cell, whose square is in `L³` by Sobolev's inequality, and the density
is the sum of these squares. -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

private theorem cubic_coefficient (n : Mode) :
    ∃ T : Lp ℂ 3 μcell →L[ℂ] ℂ, ∀ f, T f = coeff f n := by
  let p := ENNReal.ofReal (3/2:ℝ)
  let : Fact (1≤p) := ⟨by norm_num [p]⟩
  let : ENNReal.HolderConjugate p (3:ℝ≥0∞) := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).mp
    norm_num [p,ENNReal.toReal_add,ENNReal.toReal_inv,ENNReal.toReal_ofReal]
  let w := UnitAddTorus.mFourier (-n)
  have hw : MemLp w p μcell := w.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let T := B.lpPairing μcell p 3 (hw.toLp w)
  refine ⟨T,fun f => ?_⟩
  rw [show T f = ∫ x, B (hw.toLp w x) (f x) ∂μcell from B.lpPairing_eq_integral (hw.toLp w) f]
  exact integral_congr_ae (hw.coeFn_toLp.mono fun x hx => by simp [hx,B,w])

private def rowKet (W : Cell → ℝ) (h : MemLp W 3 μcell) : Lp ℂ 3 μcell :=
  h.ofReal.toLp (fun x => (W x:ℂ))

private theorem rowKet_coeff (W : Cell → ℝ) (h : MemLp W 3 μcell) (k : Mode) :
    coeff (rowKet W h) k = coeff (fun x => (W x:ℂ)) k :=
  coeff_congr_ae (MemLp.coeFn_toLp (f:=fun x => (W x:ℂ)) h.ofReal) k

private theorem sum_rows {R : Type*} [Countable R] (a : R → Mode → ℂ) (D : Cell → ℂ)
    (hD : Integrable D μcell) (E : R × Mode → ℝ) (C : ℝ)
    (hE : Summable E) (rs : ∀ r, Summable (fun n => E (r,n)))
    (st : Summable fun r => ∑' n, E (r,n)) (W : R → Cell → ℝ) (mem : ∀ r, MemLp (W r) 3 μcell)
    (cost : ∀ r, lpNorm (W r) 3 μcell ≤ C*∑' n, E (r,n))
    (read : ∀ r k, HasSum (fun n => conj (a r (n+k))*a r n) (coeff (fun x => (W r x:ℂ)) (-k)))
    (raw : ∀ k, HasSum (fun p : R × Mode => conj (a p.1 (p.2+k))*a p.1 p.2) (coeff D (-k))) :
    MemLp D 3 μcell ∧ lpNorm D 3 μcell ≤ C*∑' p, E p := by
  classical
  let U r := rowKet (W r) (mem r)
  have UN r : ‖U r‖ = lpNorm (W r) 3 μcell := by
    change ‖(mem r).ofReal.toLp (fun x => (W r x:ℂ))‖ = _
    rw [Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (mem r).ofReal.aestronglyMeasurable (mem r).aestronglyMeasurable
      (ae_of_all _ fun x => Complex.norm_real _))
  have bd r : ‖U r‖ ≤ C*∑' n, E (r,n) := (UN r).le.trans (cost r)
  have sums := Summable.of_nonneg_of_le (fun r => norm_nonneg (U r)) bd (st.mul_left C)
  let F : Lp ℂ 3 μcell := ∑' r, U r
  have Fc (k : Mode) : coeff F (-k) = coeff D (-k) := by
    obtain ⟨T,ht⟩ := cubic_coefficient (-k)
    have hU (r) : T (U r) = ∑' n, conj (a r (n+k))*a r n := by
      exact ((ht (U r)).trans (rowKet_coeff (W r) (mem r) (-k))).trans (read r k).tsum_eq.symm
    calc
      _ = ∑' r, T (U r) := (ht F).symm.trans (sums.of_norm.hasSum.mapL T).tsum_eq.symm
      _ = ∑' r, ∑' n, conj (a r (n+k))*a r n := tsum_congr hU
      _ = _ := ((raw k).summable.tsum_prod' fun r => (read r k).summable).symm.trans (raw k).tsum_eq
  have FI : Integrable (fun x => F x) μcell := (Lp.memLp F).integrable (by norm_num)
  have probe (f : Cell → ℂ) (hf : Integrable f μcell) (n : Mode) :
      Integrable (fun x => UnitAddTorus.mFourier (-n) x * f x) μcell := by
    exact hf.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable (ae_of_all _ fun x => (norm_mFourier_apply _ x).le)
  have eqn : D =ᵐ[μcell] F := by
    have eq0 := Uniqueness.ae_zero_of_coeff_zero (hD.sub FI) (fun n => by
      have h := Fc (-n)
      rw [neg_neg] at h
      unfold coeff at h ⊢
      simp_rw [Pi.sub_apply,mul_sub]
      rw [integral_sub (probe D hD _) (probe _ FI _),h,sub_self])
    exact eq0.mono fun x hx => sub_eq_zero.mp hx
  refine ⟨(Lp.memLp F).ae_eq eqn.symm,?_⟩
  have nf : lpNorm D 3 μcell = ‖F‖ := congrArg ENNReal.toReal (eLpNorm_congr_ae eqn)
  rw [nf,hE.tsum_prod' rs,←tsum_mul_left]
  exact (norm_tsum_le_tsum_norm sums).trans (sums.tsum_le_tsum bd (st.mul_left C))

/-- Let the Fourier coefficients of `D` be the correlations of the rows `a r`. Then the `L³` norm
of `D` is at most a constant times `∑ (1 + |n|²) |a_r(n)|²`. -/
theorem folded_square_cubic :
    ∃ C > (0:ℝ), ∀ {R : Type*} [Countable R] (a : R → Mode → ℂ) (D : Cell → ℂ) (_hD : Integrable D μcell),
      let E := fun p : R × Mode => (1+∑ i,(p.2 i:ℝ)^2)*‖a p.1 p.2‖^2
      Summable E →
      (∀ k : Mode, HasSum (fun p : R × Mode => conj (a p.1 (p.2+k))*a p.1 p.2) (coeff D (-k))) →
      MemLp D 3 μcell ∧ lpNorm D 3 μcell ≤ C*∑' p, E p := by
  classical
  obtain ⟨C,Cpos,row⟩ := exists_square_row_bound
  refine ⟨C,Cpos,?_⟩
  intro R _ a D hD E hE raw
  have pos (p : R × Mode) : 0 ≤ E p := by dsimp [E]; positivity
  obtain ⟨rs,st⟩ := (summable_prod_of_nonneg pos).mp hE
  choose W meas nn mem cost read using fun r => row (a r) (rs r)
  exact sum_rows a D hD E C hE rs st W mem cost read raw

end ThermalCrystals.ForceBalance
