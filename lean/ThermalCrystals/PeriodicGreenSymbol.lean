import ThermalCrystals.SupercellGeometry
import ThermalCrystals.Rellich
import ThermalCrystals.LatticeSums
import ThermalCrystals.NeutralMotif
import ThermalCrystals.Uniqueness.FourierPhysical
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The periodic Green distribution

In reduced torus coordinates physical volume is `Λ.vol • μcell`. Thus a point source of
strength `4π` against the uniform compensating background has normalized action
`(4π / Λ.vol) * (φ 0 - ∫ φ)`. The test Laplacian is the Fourier multiplier of
`ThermalCrystals.Defs`. We allow every continuous test with a continuous distributional
Laplacian, which includes the smooth test class. No value of the Green function at its pole
is used.
-/

open MeasureTheory Filter Complex Topology
open scoped ENNReal ComplexConjugate ContDiff Laplacian

noncomputable section

namespace ThermalCrystals

/-- The mean-zero weak Green equation on a physical lattice, pulled back to reduced Haar
coordinates. The multiplier condition identifies `g = -Δφ` independently of the kernel. -/
def IsPeriodicGreen (Λ : Lattice) (G : Cell → ℝ) : Prop :=
  Integrable G μcell ∧ (∫ θ, G θ ∂μcell) = 0 ∧
  ∀ φ g : C(Cell, ℂ),
    (∀ n, coeff g n = ((-Λ.lapSymbol n : ℝ) : ℂ) * coeff φ n) →
    (∫ θ, (G θ : ℂ) * g θ ∂μcell) =
      ((4 * Real.pi / Λ.vol : ℝ) : ℂ) * (φ 0 - (∫ θ, φ θ ∂μcell))

private lemma green_quotient : IsOpenQuotientMap toCell :=
  IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
    (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))))

lemma green_proj_add (Λ : Lattice) (x y : Phys) :
    toCell (toCoord Λ (x + y)) = toCell (toCoord Λ x) + toCell (toCoord Λ y) := by
  change toCell (Λ.A⁻¹.mulVec ((fun i => x i) + (fun i => y i))) = _
  rw [Matrix.mulVec_add]
  rfl

lemma green_proj_surj (Λ : Lattice) : Function.Surjective (fun x => toCell (toCoord Λ x)) := by
  intro θ
  obtain ⟨z, rfl⟩ := green_quotient.surjective θ
  exact ⟨fromCoord Λ z, by simp only [toCoord_fromCoord]⟩

private lemma smooth_phys (Λ : Lattice) {φ : Cell → ℂ} (hφ : IsSmoothCell φ) :
    ContDiff ℝ ∞ (Λ.lift φ) := by
  let M := (Matrix.mulVecLin Λ.A⁻¹).toContinuousLinearMap
  have hp : ContDiff ℝ ∞ (fun x : Phys => fun i => x i) :=
    contDiff_pi.mpr fun i => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Phys →L[ℝ] ℝ).contDiff
  exact hφ.comp (M.contDiff.comp hp)

private lemma descend_derivative (Λ : Lattice) (v : Phys) (φ : C(Cell, ℂ))
    (hφ : ContDiff ℝ ∞ (Λ.lift φ)) :
    ∃ d : C(Cell, ℂ), ContDiff ℝ ∞ (Λ.lift d) ∧
      ∀ x, Λ.lift d x = fderiv ℝ (Λ.lift φ) x v := by
  let D : Phys → ℂ := fun x => fderiv ℝ (Λ.lift φ) x v
  have hd : ContDiff ℝ ∞ D := (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let p : C((Fin 3 → ℝ), ℂ) := ⟨fun z => D (fromCoord Λ z), hd.continuous.comp (continuous_fromCoord Λ)⟩
  have hfac : Function.FactorsThrough p toCell := by
    intro z w hz
    let x := fromCoord Λ z
    let y := fromCoord Λ w
    have hshift : (fun t => Λ.lift φ (t + x)) = (fun t => Λ.lift φ (t + y)) := by
      funext t
      change φ (toCell (toCoord Λ (t+x))) = φ (toCell (toCoord Λ (t+y)))
      rw [green_proj_add, green_proj_add]
      simp only [x, y, toCoord_fromCoord, hz]
    have hder := congrArg (fun f : Phys → ℂ => fderiv ℝ f 0 v) hshift
    change fderiv ℝ (Λ.lift φ) x v = fderiv ℝ (Λ.lift φ) y v
    simpa only [fderiv_comp_add_right, zero_add] using hder
  let Q : C((Fin 3 → ℝ), Cell) := ⟨toCell, green_quotient.continuous⟩
  have q : IsQuotientMap (⇑Q) := green_quotient.isQuotientMap
  change Function.FactorsThrough (⇑p) (⇑Q) at hfac
  let d := q.lift p hfac
  have hrep (x : Phys) : Λ.lift d x = D x := by
    have he := congrArg (fun f : C((Fin 3 → ℝ), ℂ) => f (toCoord Λ x)) (q.lift_comp p hfac)
    change d (toCell (toCoord Λ x)) = D (fromCoord Λ (toCoord Λ x)) at he
    change d (toCell (toCoord Λ x)) = D x
    rwa [fromCoord_toCoord] at he
  exact ⟨d, (funext hrep).symm ▸ hd, hrep⟩

lemma mean_derivative_zero (Λ : Lattice) (v : Phys) (φ d : C(Cell, ℂ))
    (hφ : Differentiable ℝ (Λ.lift φ))
    (hd : ∀ x, fderiv ℝ (Λ.lift φ) x v = Λ.lift d x) :
    (∫ θ, d θ ∂μcell) = 0 := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let b (t : ℝ) := toCell (toCoord Λ (t • v))
  have hb : b 0 = 0 := by ext i; simp [b, toCell, toCoord, Matrix.mulVec, dotProduct]
  have hline (θ : Cell) (t : ℝ) :
      HasDerivAt (fun s => φ (θ + b s)) (d (θ + b t)) t := by
    obtain ⟨x, rfl⟩ := green_proj_surj Λ θ
    have hpath : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hh := (hφ (x+t•v)).hasFDerivAt.comp_hasDerivAt t hpath
    rw [hd] at hh
    change HasDerivAt (fun s => φ (toCell (toCoord Λ (x+s•v)))) (d (toCell (toCoord Λ (x+t•v)))) t at hh
    simpa only [green_proj_add, b] using hh
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μcell) (F := fun t θ => φ (θ + b t)) (F' := fun t θ => d (θ + b t))
    (bound := fun _ => ‖d‖) (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => (φ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (by simpa [hb] using (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _) :
      Integrable (⇑φ) μcell))
    ((d.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun θ t _ => d.norm_coe_le_norm _) (integrable_const _)
    (ae_of_all _ fun θ t _ => hline θ t)
  have hconst : (fun t : ℝ => ∫ θ, φ (θ + b t) ∂μcell) = fun _ => (∫ θ, φ θ ∂μcell) :=
    funext fun t => integral_add_right_eq_self (μ := μcell) (⇑φ) (b t)
  have hder := hi.2
  rw [hconst] at hder
  simpa [hb] using hder.unique (hasDerivAt_const 0 _)


private lemma direction_coeff (Λ : Lattice) (j : Fin 3) (φ d : C(Cell, ℂ))
    (hφ : ContDiff ℝ ∞ (Λ.lift φ))
    (hd : ∀ x, Λ.lift d x = fderiv ℝ (Λ.lift φ) x (EuclideanSpace.single j 1))
    (n : Fin 3 → ℤ) :
    coeff d n = (Complex.I * (Λ.momentum 0 n j : ℂ)) * coeff φ n := by
  let χ := UnitAddTorus.mFourier (-n)
  let a : ℂ := Complex.I * (Λ.momentum 0 (-n) j : ℂ)
  have hχ : ContDiff ℝ ∞ (Λ.lift (⇑χ)) := Uniqueness.contDiff_lift_mFourier Λ (-n)
  let T : C(Cell, ℂ) := a • (χ * φ) + χ * d
  have h0 := mean_derivative_zero Λ (EuclideanSpace.single j 1) (χ * φ) T
    ((hχ.mul hφ).differentiable (by simp)) (by
      intro x
      change fderiv ℝ ((Λ.lift (⇑χ)) * (Λ.lift (⇑φ))) x _ = _
      rw [fderiv_mul (hχ.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [← hd x]
      have hchar := Uniqueness.fderiv_lift_mFourier Λ (-n) x j
      change fderiv ℝ (Λ.lift (⇑χ)) x (EuclideanSpace.single j 1) = a * Λ.lift (⇑χ) x at hchar
      rw [hchar]
      change _ = a * (Λ.lift χ x * Λ.lift φ x) + Λ.lift χ x * Λ.lift d x
      dsimp only [a, χ]
      ring)
  have hf : Integrable (fun x => a * (χ x * φ x)) μcell :=
    ((a • (χ * φ) : C(Cell, ℂ)).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable (fun x => χ x * d x) μcell :=
    (χ * d).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ x, a * (χ x * φ x) + χ x * d x ∂μcell) = 0 at h0
  rw [integral_add hf hg, integral_const_mul] at h0
  change a * coeff φ n + coeff d n = 0 at h0
  have hp : Λ.momentum 0 (-n) = -Λ.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  dsimp only [a] at h0
  rw [hp] at h0
  simp only [Pi.neg_apply, Complex.ofReal_neg] at h0
  linear_combination h0

/-- Every smooth test admits a continuous negative physical Laplacian. Its reduced Fourier
multiplier follows by integrating the physical derivatives of a character times the test. -/
theorem periodicGreen_smooth_laplacian (Λ : Lattice) (φ : C(Cell, ℂ)) (hφ : IsSmoothCell (⇑φ)) :
    ∃ g : C(Cell, ℂ), (∀ x, Λ.lift g x = -((Δ (Λ.lift φ)) x)) ∧
      ∀ n, coeff g n = ((-Λ.lapSymbol n : ℝ) : ℂ) * coeff φ n := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hP := smooth_phys Λ hφ
  choose d hds hd using fun j : Fin 3 => descend_derivative Λ (e j) φ hP
  choose D hDs hD using fun j : Fin 3 => descend_derivative Λ (e j) (d j) (hds j)
  let g : C(Cell, ℂ) := -(∑ j, D j)
  refine ⟨g, fun x => ?_, fun n => ?_⟩
  · change -(∑ j, D j) (toCell (toCoord Λ x)) = _
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (Λ.lift φ) e]
    simp only [ContinuousMap.sum_apply, neg_inj]
    apply Finset.sum_congr rfl
    intro j _
    change Λ.lift (D j) x = _
    rw [hD, show Λ.lift (⇑(d j)) = (fun y => fderiv ℝ (Λ.lift φ) y (e j)) from funext (hd j)]
    have hdiff := (hP.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp [iteratedFDeriv_two_apply]
  · have hsum : coeff (⇑g) n = -(∑ j, coeff (D j) n) := by
      unfold coeff
      simp only [g, ContinuousMap.neg_apply, ContinuousMap.sum_apply, mul_neg,
        Finset.mul_sum, integral_neg]
      rw [integral_finsetSum]
      exact fun i _ => ((UnitAddTorus.mFourier (-n)) * (D i)).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hsum]
    have hh (j : Fin 3) : coeff (D j) n = -((Λ.momentum 0 n j : ℂ) ^ 2) * coeff φ n := by
      rw [direction_coeff Λ j (d j) (D j) (hds j) (by simpa [e] using hD j),
        direction_coeff Λ j φ (d j) hP (by simpa [e] using hd j)]
      have hI := Complex.I_sq
      linear_combination (Λ.momentum 0 n j : ℂ) ^ 2 * coeff φ n * hI
    simp_rw [hh]
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul]
    unfold Lattice.lapSymbol Lattice.kin
    push_cast
    ring


/-- Weak equality for an arbitrary smooth test. The test's negative Laplacian is
the classical physical Laplacian on its periodic lift. -/
theorem periodicGreen_smooth_test {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (φ : Cell → ℂ) (hφ : IsSmoothCell φ) :
    ∃ g : C(Cell, ℂ), (∀ x, Λ.lift g x = -((Δ (Λ.lift φ)) x)) ∧
      (∫ θ, (G θ : ℂ) * g θ ∂μcell) =
        ((4 * Real.pi / Λ.vol : ℝ) : ℂ) * (φ 0 - (∫ θ, φ θ ∂μcell)) := by
  let Φ : C(Cell, ℂ) := ⟨φ, continuous_of_isSmoothCell hφ⟩
  obtain ⟨g, hphys, hcoeff⟩ := periodicGreen_smooth_laplacian Λ Φ hφ
  exact ⟨g, hphys, hG.2.2 Φ g hcoeff⟩

private lemma symbol_zero (Λ : Lattice) : Λ.lapSymbol 0 = 0 := by
  simp [Lattice.lapSymbol, Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]

lemma symbol_neg (Λ : Lattice) (n : Fin 3 → ℤ) : Λ.lapSymbol (-n) = Λ.lapSymbol n := by
  have hm : Λ.momentum 0 (-n) = -Λ.momentum 0 n := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  simp [Lattice.lapSymbol, Lattice.kin, hm]

lemma symbol_ne (Λ : Lattice) {n : Fin 3 → ℤ} (hn : n ≠ 0) : Λ.lapSymbol n ≠ 0 := by
  intro h
  have hs : (∑ i, (Λ.momentum 0 n i) ^ 2) = 0 := by
    unfold Lattice.lapSymbol Lattice.kin at h
    linarith
  have hm : Λ.momentum 0 n = 0 := by
    funext i
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (Λ.momentum 0 n j))).mp hs i (Finset.mem_univ i))
  have hw : (Matrix.transpose Λ.A⁻¹).mulVec (fun i => (n i : ℝ)) = 0 := by
    simpa [Lattice.momentum, Real.pi_ne_zero] using hm
  have hu := congrArg (Matrix.transpose Λ.A).mulVec hw
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ Λ.det_ne_zero.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at hu
  apply hn
  funext i
  change n i = 0
  have hi : (n i : ℝ) = 0 := congrFun hu i
  exact_mod_cast hi

private lemma coeff_mul_left (a : ℂ) (f : Cell → ℂ) (n : Fin 3 → ℤ) :
    coeff (fun x => a * f x) n = a * coeff f n := by
  unfold coeff
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private lemma coeff_at_zero (f : Cell → ℂ) : coeff f 0 = (∫ θ, f θ ∂μcell) := by
  simp [coeff, UnitAddTorus.mFourier_zero]

private lemma char_at_zero (n : Fin 3 → ℤ) : UnitAddTorus.mFourier n 0 = 1 := by
  simp [UnitAddTorus.mFourier]

/-- Testing the weak equation against a character forces every reduced Haar coefficient.
The zero frequency is fixed by the zero mean. -/
theorem periodicGreen_coeff {Λ : Lattice} {G : Cell → ℝ} (h : IsPeriodicGreen Λ G)
    (n : Fin 3 → ℤ) :
    coeff (fun θ => (G θ : ℂ)) n =
      if n = 0 then 0 else ((4 * Real.pi / (Λ.vol * (-Λ.lapSymbol n)) : ℝ) : ℂ) := by
  classical
  by_cases hn : n = 0
  · subst n
    rw [coeff_at_zero, integral_complex_ofReal, h.2.1]
    simp
  simp only [hn, ite_false]
  let φ := UnitAddTorus.mFourier (-n)
  let a : ℂ := (-Λ.lapSymbol n : ℝ)
  have htest := h.2.2 φ (a • φ) (by
    intro m
    change coeff (fun x => a * φ x) m = _
    rw [coeff_mul_left]
    change a * coeff (fun x => UnitAddTorus.mFourier (-n) x) m = _
    rw [coeff_mFourier]
    by_cases hm : m = -n
    · subst m
      simp [a, symbol_neg]
    · simp [hm])
  have hmean : (∫ θ, φ θ ∂μcell) = 0 := by
    rw [← coeff_at_zero]
    change coeff (fun x => UnitAddTorus.mFourier (-n) x) 0 = 0
    simp [coeff_mFourier, hn]
  have heq : a * coeff (fun θ => (G θ : ℂ)) n = ((4 * Real.pi / Λ.vol : ℝ) : ℂ) := by
    calc
      _ = (∫ θ, (G θ : ℂ) * (a • φ) θ ∂μcell) := by
        unfold coeff
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        change a * (φ x * (G x : ℂ)) = (G x : ℂ) * (a * φ x)
        ring
      _ = _ := by simpa [hmean, φ, char_at_zero] using htest
  have ha : a ≠ 0 := by simp [a, symbol_ne Λ hn]
  calc
    _ = ((4 * Real.pi / Λ.vol : ℝ) : ℂ) / a :=
      (eq_div_iff ha).mpr ((mul_comm _ _).trans heq)
    _ = _ := by dsimp only [a]; push_cast; ring

private lemma super_symbol (Λ : Lattice) (L : ℕ) (hL : 1 ≤ L) (n : Fin 3 → ℤ) :
    (Λ.supercell L hL).lapSymbol n = (L : ℝ)⁻¹ ^ 2 * Λ.lapSymbol n := by
  have hne : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  let : Invertible (L : ℝ) := invertibleOfNonzero hne
  have hm : (Λ.supercell L hL).momentum 0 n = (L : ℝ)⁻¹ • Λ.momentum 0 n := by
    unfold Lattice.momentum Lattice.supercell
    rw [Matrix.inv_smul _ _ Λ.det_ne_zero.isUnit, invOf_eq_inv, Matrix.transpose_smul,
      Matrix.smul_mulVec, smul_comm]
  simp only [Lattice.lapSymbol, Lattice.kin, hm, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  ring


/-- Pullback by the physical dilation `x = L y`. Reduced coordinates agree, the
volume grows by `L³` and the negative Laplacian scales by `L⁻²`. -/
theorem periodicGreen_scale {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (L : ℕ) (hL : 1 ≤ L) :
    IsPeriodicGreen (Λ.supercell L hL) (fun θ => (L : ℝ)⁻¹ * G θ) := by
  have hne : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  refine ⟨hG.1.const_mul _, ?_, fun φ g hg => ?_⟩
  · rw [integral_const_mul, hG.2.1, mul_zero]
  let a : ℂ := (L : ℂ) ^ 2
  have ht := hG.2.2 φ (a • g) (by
    intro n
    change coeff (fun x => a * g x) n = _
    rw [coeff_mul_left, hg n, super_symbol]
    dsimp only [a]
    push_cast
    field_simp)
  calc
    _ = (L : ℂ)⁻¹ ^ 3 * (∫ θ, (G θ : ℂ) * (((L : ℂ) ^ 2) • g) θ ∂μcell) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      change _ = _ * (_ * ((L : ℂ) ^ 2 * g x))
      push_cast
      field_simp
    _ = _ := by
      rw [ht, supercell_volume]
      push_cast
      ring_nf

private lemma reciprocal_sq_summable (Λ : Lattice) :
    Summable (fun n : Fin 3 → ℤ => ((-Λ.lapSymbol n)⁻¹) ^ 2) := by
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by intro i hi; simp
  obtain ⟨_, hsub⟩ := card_kin_le Λ
  have hfin := (hsub 0 h0 1 zero_le_one).1
  obtain ⟨_, hr⟩ := tsum_rpow_kin_le Λ (s := 2) (by norm_num)
  have hs : Summable (fun n => ((1 + Λ.kin 0 n) ^ 2)⁻¹) := by
    refine (hr 0 h0).1.congr fun n => ?_
    rw [Real.rpow_neg (by linarith [kin_nonneg Λ 0 n]), Real.rpow_two]
  apply hfin.summable_compl_iff.mp
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _ ) _ (hs.subtype _)
  intro n
  have hk : 1 < Λ.kin 0 n.val := lt_of_not_ge n.property
  change ((-Λ.lapSymbol n.val)⁻¹) ^ 2 ≤ ((1 + Λ.kin 0 n.val) ^ 2)⁻¹
  rw [Lattice.lapSymbol, neg_neg, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)


local instance : μcell.IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq

private lemma coeff_reflect (f : Cell → ℂ) (n : Fin 3 → ℤ) :
    coeff (fun x => f (-x)) n = coeff f (-n) := by
  unfold coeff
  rw [← integral_neg_eq_self (fun x => UnitAddTorus.mFourier (-n) x * f (-x)) μcell]
  simp only [neg_neg]
  congr 1
  funext x
  simp [UnitAddTorus.mFourier, fourier_apply, neg_smul, smul_neg]

private lemma coeff_conjugate (f : Cell → ℂ) (n : Fin 3 → ℤ) :
    coeff (fun x => conj (f x)) n = conj (coeff f (-n)) := by
  unfold coeff
  rw [← integral_conj]
  simp only [neg_neg, map_mul, UnitAddTorus.mFourier_neg]

private lemma eq_ae_of_coeff {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (hc : ∀ n, coeff f n = coeff g n) : f =ᵐ[μcell] g := by
  have heq : cellToLp hf = cellToLp hg := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    simpa only [← coeff_eq_repr] using hc n
  exact hf.coeFn_toLp.symm.trans (heq ▸ hg.coeFn_toLp : (cellToLp hf : Cell → ℂ) =ᵐ[μcell] g)

private lemma real_even_witness (Λ : Lattice) :
    ∃ G : Cell → ℝ, MemLp G 2 μcell ∧ (∀ᵐ x ∂μcell, G (-x) = G x) ∧
      ∀ n, coeff (fun x => (G x : ℂ)) n =
        ((4 * Real.pi / Λ.vol * (-Λ.lapSymbol n)⁻¹ : ℝ) : ℂ) := by
  let k := 4 * Real.pi / Λ.vol
  let b : (Fin 3 → ℤ) → ℂ := fun n => ((k * (-Λ.lapSymbol n)⁻¹ : ℝ) : ℂ)
  have hb : Memℓp b 2 := by
    refine memℓp_gen ?_
    have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simp_rw [he, Real.rpow_natCast]
    exact ((reciprocal_sq_summable Λ).mul_left (k ^ 2)).congr fun n => by
      simp [b, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  let B : lp (fun _ : Fin 3 → ℤ => ℂ) 2 := ⟨b, hb⟩
  let F : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm B
  have hF : ∀ n, coeff (F : Cell → ℂ) n = b n := by
    intro n
    rw [coeff_coeFn_eq_repr]
    change ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm B) : _ → ℂ) n = b n
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hstar : (fun x => conj (F x)) =ᵐ[μcell] (F : Cell → ℂ) := by
    apply eq_ae_of_coeff (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp F)) (Lp.memLp F)
    intro n
    change coeff (fun x => conj (F x)) n = coeff (F : Cell → ℂ) n
    rw [coeff_conjugate, hF, hF]
    simp [b, symbol_neg]
  have href : (fun x => F (-x)) =ᵐ[μcell] (F : Cell → ℂ) := by
    apply eq_ae_of_coeff ((Lp.memLp F).comp_measurePreserving (Measure.measurePreserving_neg μcell))
      (Lp.memLp F)
    intro n
    change coeff (fun x => F (-x)) n = coeff (F : Cell → ℂ) n
    rw [coeff_reflect, hF, hF]
    simp [b, symbol_neg]
  refine ⟨fun x => (F x).re, (Lp.memLp F).re, ?_, fun n => ?_⟩
  · filter_upwards [href] with x hx using congrArg Complex.re hx
  · apply Eq.trans (coeff_congr_ae (g := (F : Cell → ℂ)) _ n) (hF n)
    filter_upwards [hstar] with x hx
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im hx
      simp at hi ⊢
      linarith

private lemma green_invert_mode (r l : ℝ) (c : ℂ) (hr : r ≠ 0) (hl : l ≠ 0) :
    (r : ℂ)⁻¹ * (conj ((r * l⁻¹ : ℝ) : ℂ) * ((l : ℂ) * c)) = c := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  rw [Complex.conj_ofReal]
  push_cast
  field_simp [hrC, hlC]

/-- Riesz–Fischer produces an even real `L²` witness. For a test pair the finite-mode
pairings converge by Parseval. The same estimate gives absolute convergence of the test's
Fourier series, so it can be evaluated at the source without evaluating the kernel there. -/
theorem periodicGreen_exists (Λ : Lattice) :
    ∃ G : Cell → ℝ, IsPeriodicGreen Λ G ∧ MemLp G 2 μcell ∧ (∀ᵐ x ∂μcell, G (-x) = G x) := by
  obtain ⟨G, hG, heven, hc⟩ := real_even_witness Λ
  let k : ℂ := ((4 * Real.pi / Λ.vol : ℝ) : ℂ)
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero, Lattice.vol, Λ.det_ne_zero]
  have hzero := hc 0
  rw [coeff_at_zero, integral_complex_ofReal, symbol_zero] at hzero
  have hmean : (∫ x, G x ∂μcell) = 0 := by simpa using hzero
  refine ⟨G, ⟨hG.integrable (by norm_num), hmean, fun φ g hg => ?_⟩, hG, heven⟩
  have hGC : MemLp (fun x => (G x : ℂ)) 2 μcell := hG.ofReal
  let F := cellToLp hGC
  let D := cellToLp (g.memLp (p := 2) μcell ℂ)
  have hparse := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 3) F D
  have hD : ∀ n, UnitAddTorus.mFourierCoeff (D : Cell → ℂ) n = coeff g n := fun n => by
    rw [mFourierCoeff_eq_coeff]
    exact coeff_congr_ae (g.memLp (p := 2) μcell ℂ).coeFn_toLp n
  have hF : ∀ n, UnitAddTorus.mFourierCoeff (F : Cell → ℂ) n = coeff (fun x => (G x : ℂ)) n :=
    fun n => (mFourierCoeff_eq_coeff F n).trans (coeff_congr_ae hGC.coeFn_toLp n)
  have hpair : (∫ x, conj (F x) * D x ∂μcell) = (∫ x, (G x : ℂ) * g x ∂μcell) := by
    apply integral_congr_ae
    filter_upwards [hGC.coeFn_toLp, (g.memLp (p := 2) μcell ℂ).coeFn_toLp] with x h1 h2
    change conj ((hGC.toLp _) x) * (((g.memLp (p := 2) μcell ℂ).toLp _) x) = _
    rw [h1, h2]
    simp
  change HasSum (fun n => conj (UnitAddTorus.mFourierCoeff (F : Cell → ℂ) n) *
    UnitAddTorus.mFourierCoeff (D : Cell → ℂ) n) (∫ x, conj (F x) * D x ∂μcell) at hparse
  rw [hpair] at hparse
  let I := (∫ x, (G x : ℂ) * g x ∂μcell)
  have hmodes : HasSum (fun n => coeff φ n - (if n = 0 then coeff φ 0 else 0)) (k⁻¹ * I) := by
    apply (hparse.mul_left k⁻¹).congr_fun
    intro n
    symm
    rw [hF n, hD n, hg n, hc n]
    by_cases hn : n = 0
    · subst n
      simp [symbol_zero]
    · simp only [hn, ite_false, sub_zero]
      exact green_invert_mode _ _ _ (div_ne_zero (by positivity) (abs_ne_zero.mpr Λ.det_ne_zero))
        (neg_ne_zero.mpr (symbol_ne Λ hn))
  have hsum : HasSum (coeff φ) (k⁻¹ * I + coeff φ 0) := by
    apply (hmodes.add (hasSum_ite_eq 0 (coeff φ 0))).congr_fun
    intro n
    simp
  have hcoef : UnitAddTorus.mFourierCoeff (⇑φ) = coeff φ := by
    funext n
    change (∫ t, UnitAddTorus.mFourier (-n) t • φ t ∂μcell) = _
    simp [coeff, smul_eq_mul]
  have hpoint := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := φ) (hcoef.symm ▸ hsum.summable) (0 : Cell)
  simp only [hcoef, char_at_zero, smul_eq_mul, mul_one] at hpoint
  have hvalue := hsum.unique hpoint
  rw [coeff_at_zero] at hvalue
  change I = k * _
  exact (show ∀ a b c : ℂ, k⁻¹ * a + b = c → a = k * (c - b) by
    intro a b c h
    rw [← h, add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]) _ _ _ hvalue

/-- The pairing in the distributional definition is absolutely integrable for each test. -/
theorem periodicGreen_pair_integrable {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (g : C(Cell, ℂ)) : Integrable (fun θ => (G θ : ℂ) * g θ) μcell :=
  hG.1.ofReal.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)

end ThermalCrystals
