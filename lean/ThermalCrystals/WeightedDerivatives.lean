module

public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.ElectronCount
public import Mathlib.MeasureTheory.Function.Holder

/-!
# The kinetic energy near a point, weighted by a power of the electron count

Let `χ` and `η` be cutoffs supported in a set `U`. The kinetic energy with the weight `η(x_i) (1 +
Σ_l χ(x_l))^m` is bounded by the second derivatives of the state in `U` and by the moment of order
`2m + 1` of the number of electrons in `U`. The proof is an integration by parts in the position
of one electron, followed by Young's inequality. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

namespace ThermalCrystals.WeightedDerivatives
open Interacting (electronCount electronCount_le measurable_electronCount)

variable {N : ℕ}

/-- Continuous complex functions of the configuration. -/
private abbrev Rep (N : ℕ) := C(SectorConfig N, ℂ)

/-- The state whose Fourier coefficients are those of `u` multiplied by `a`. -/
def jet (S : Lattice) (u : SpaceSpinL2 S N) (a : SectorFreq N → ℂ) : SpaceSpinL2 S N :=
  ∑ s, ∑' n, (a n * sectorCoeff S u s n) • sectorMode S s n

/-- The part of `jet S u a` with frequencies in `sectorCutoff N M`, as a continuous function. -/
private def poly (S : Lattice) (u : SpaceSpinL2 S N) (a : SectorFreq N → ℂ) (M : ℕ) : Rep N :=
  ∑ s, ∑ n ∈ sectorCutoff N M, (a n * sectorCoeff S u s n) • sectorModeContinuous S s n

private lemma poly_lp (S : Lattice) (u : SpaceSpinL2 S N) (a : SectorFreq N → ℂ) (M : ℕ) :
    continuousSectorLp S (poly S u a M) =
      ∑ s, ∑ n ∈ sectorCutoff N M, (a n * sectorCoeff S u s n) • sectorMode S s n := by
  have hm (s : SectorSpin N) (n : SectorFreq N) :
      continuousSectorLp S (sectorModeContinuous S s n) = sectorMode S s n := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) _).trans
      (sectorMode_apply_ae S s n).symm
  simp only [poly, continuousSectorLp, map_sum, map_smul]
  simp only [continuousSectorLp] at hm
  simp_rw [hm]

private lemma poly_tendsto (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (a : SectorFreq N → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1 + 2 * sectorSymbol S n) :
    Tendsto (fun M => continuousSectorLp S (poly S u a M)) atTop (𝓝 (jet S u a)) := by
  simp_rw [poly_lp]
  apply tendsto_finsetSum
  intro s _
  have h : Summable fun n => (a n * sectorCoeff S u s n) • sectorMode S s n := by
    apply ((sectorMode_orthonormal S s).orthogonalFamily.summable_iff_norm_sq_summable _).mpr
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hu s)
    intro n
    change ‖a n * sectorCoeff S u s n‖ ^ 2 ≤ _
    rw [norm_mul, mul_pow]; gcongr; exact ha n
  exact h.hasSum.comp (sectorCutoff_tendsto N)

private theorem jet_one (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    jet S u (fun _ => 1) = u := by
  have h := poly_tendsto S u hu (fun _ => (1 : ℂ)) (fun n => by
    rw [norm_one]; linarith [sectorSymbol_nonneg S n])
  simp only [poly_lp, one_mul] at h
  exact tendsto_nhds_unique h (sectorTruncate_tendsto_L2 S u)

/-- The translation of electron `i` by `t` along the axis `j`. -/
def displaceElectron (S : Lattice) (i : Fin N) (j : Fin 3) (t : ℝ) :=
  sectorDisplace S (sectorAxis i j t)

/-- The function `du` is the derivative of `u` in the coordinate `j` of electron `i`, at every
point. -/
def Along (S : Lattice) (i : Fin N) (j : Fin 3) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u du : SectorConfig N → E) : Prop :=
  ∀ q t, HasDerivAt (fun r => u (displaceElectron S i j r q)) (du (displaceElectron S i j t q)) t

private lemma poly_along (S : Lattice) (u : SpaceSpinL2 S N) (a : SectorFreq N → ℂ)
    (M : ℕ) (i : Fin N) (j : Fin 3) :
    Along S i j (poly S u a M) (poly S u (fun n => sectorGradFactor S i j n * a n) M) := by
  intro q t
  simp only [poly, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro s _
  apply HasDerivAt.fun_sum
  intro n _
  have h := ((sectorMode_classicalGradient S s n) i j q t).const_mul (a n * sectorCoeff S u s n)
  convert h using 1 <;> simp [sectorGradFactor, displaceElectron, mul_assoc, mul_left_comm, mul_comm]

/-- The integral of a partial derivative of a continuous periodic function vanishes. -/
theorem integral_along_zero (S : Lattice) (i : Fin N) (j : Fin 3)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f df : C(SectorConfig N, E)) (h : Along S i j f df) :
    (∫ q, df q ∂fermionConfigMeasure S N) = 0 := by
  let μ := fermionConfigMeasure S N
  have hp (t : ℝ) := sectorDisplace_preserving S (sectorAxis i j t)
  have hc (t : ℝ) : Continuous (displaceElectron S i j t) := by unfold displaceElectron sectorDisplace; fun_prop
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t q => f (displaceElectron S i j t q)) (F' := fun t q => df (displaceElectron S i j t q))
    (bound := fun _ => ‖df‖) (x₀ := (0 : ℝ)) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => (f.continuous.comp (hc t)).aestronglyMeasurable)
    ((f.continuous.comp (hc 0)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((df.continuous.comp (hc 0)).aestronglyMeasurable)
    (ae_of_all _ fun q t _ => df.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun q t _ => h q t)
  have hv (t : ℝ) : (∫ q, f (displaceElectron S i j t q) ∂μ) = ∫ q, f q ∂μ :=
    by
      have he := integral_map (μ := μ) (hp t).measurable.aemeasurable
        (f.continuous.aestronglyMeasurable (μ := Measure.map (displaceElectron S i j t) μ))
      rw [show Measure.map (sectorDisplace S (sectorAxis i j t)) μ = μ from (hp t).map_eq] at he
      exact he.symm
  have hh := hi.2
  simp_rw [hv] at hh
  simpa only [displaceElectron, sectorDisplace_axis_zero] using hh.unique (hasDerivAt_const _ _)

/-- Continuous real functions of the configuration. -/
abbrev RealRep (N : ℕ) := C(SectorConfig N, ℝ)

/-- The real part of the inner product of two states with the weight `w`. -/
def pair (S : Lattice) (w : RealRep N) (u v : SpaceSpinL2 S N) : ℝ :=
  (inner ℂ u (((ContinuousLinearMap.mul ℂ ℂ).holderL (fermionConfigMeasure S N) ∞ 2 2
    (ContinuousMap.toLp (E := ℂ) ∞ (fermionConfigMeasure S N) ℂ
      ⟨fun q => (w q : ℂ), Complex.continuous_ofReal.comp w.continuous⟩)) v)).re

private lemma pair_tendsto (S : Lattice) (w : RealRep N) {U V : ℕ → SpaceSpinL2 S N}
    {u v : SpaceSpinL2 S N} (hU : Tendsto U atTop (𝓝 u)) (hV : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => pair S w (U n) (V n)) atTop (𝓝 (pair S w u v)) :=
  by
    let μ := fermionConfigMeasure S N
    let wc : Rep N := ⟨fun q => (w q : ℂ), Complex.continuous_ofReal.comp w.continuous⟩
    let W : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
      (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ wc)
    have hW : Tendsto (fun n => W (V n)) atTop (𝓝 (W v)) := (W.continuous.tendsto v).comp hV
    exact (Complex.continuous_re.tendsto (inner ℂ u (W v))).comp (hU.inner (𝕜 := ℂ) hW)

/-- The real inner product of two complex numbers. -/
private def dot (a b : ℂ) : ℝ := (conj a * b).re

private lemma dot_self (u : ℂ) : dot u u = ‖u‖ ^ 2 := by rw [dot, Complex.conj_mul']; norm_cast
private lemma dot_comm (a b : ℂ) : dot a b = dot b a := by simp [dot, Complex.mul_re]; ring
private lemma dot_le (a b : ℂ) : |dot a b| ≤ ‖a‖ * ‖b‖ := by
  simpa [dot] using Complex.abs_re_le_norm (conj a * b)

private lemma deriv_dot {a b : ℝ → ℂ} {da db : ℂ} {t : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun r => dot (a r) (b r)) (dot da (b t) + dot (a t) db) t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ha).mul hb)
  change HasDerivAt (fun r => dot (a r) (b r)) ((conj da * b t + conj (a t) * db).re) t at h
  simpa only [dot, Complex.add_re] using h

private lemma pair_eq (S : Lattice) (w : RealRep N) (u v : SpaceSpinL2 S N) :
    pair S w u v = ∫ q, w q * dot (u q) (v q) ∂fermionConfigMeasure S N := by
  let μ := fermionConfigMeasure S N
  let wc : Rep N := ⟨fun q => (w q : ℂ), Complex.continuous_ofReal.comp w.continuous⟩
  let W := ContinuousMap.toLp (E := ℂ) ∞ μ ℂ wc
  let M := (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 W
  change (inner ℂ u (M v)).re = _
  rw [L2.inner_def]
  calc
    _ = ∫ q, (inner ℂ (u q) (M v q)).re ∂μ := (integral_re (L2.integrable_inner (𝕜 := ℂ) u (M v))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) W v,
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ wc] with q hm hw
      change (M v) q = W q * v q at hm
      rw [RCLike.inner_apply', hm, hw]
      change (conj (u q) * ((w q : ℂ) * v q)).re = _
      rw [mul_left_comm]; simp [Complex.mul_re,dot]

private lemma pair_rep (S : Lattice) (w : RealRep N) (u v : Rep N) :
    pair S w (continuousSectorLp S u) (continuousSectorLp S v) =
    ∫ q, w q * dot (u q) (v q) ∂fermionConfigMeasure S N := by
  rw [pair_eq]; apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) u,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (fermionConfigMeasure S N) v] with q hu hv
  rw [hu,hv]

private lemma classical_ibp (S : Lattice) (i : Fin N) (j : Fin 3)
    (w dw ddw : RealRep N) (f g h : Rep N)
    (hw : Along S i j w dw) (hdw : Along S i j dw ddw)
    (hf : Along S i j f g) (hg : Along S i j g h) :
    2 * pair S w (continuousSectorLp S g) (continuousSectorLp S g) =
      pair S ddw (continuousSectorLp S f) (continuousSectorLp S f) -
      2 * pair S w (continuousSectorLp S f) (continuousSectorLp S h) := by
  let F : RealRep N := ⟨fun q => 2 * w q * dot (f q) (g q) - dw q * dot (f q) (f q),
    by dsimp [dot]; fun_prop⟩
  let D : RealRep N := ⟨fun q => 2 * (w q * dot (g q) (g q)) +
    2 * (w q * dot (f q) (h q)) - ddw q * dot (f q) (f q), by dsimp [dot]; fun_prop⟩
  have hFD : Along S i j F D := by
    intro q t
    have A := ((hw q t).const_mul 2).mul (deriv_dot (hf q t) (hg q t))
    have B := (hdw q t).mul (deriv_dot (hf q t) (hf q t))
    convert A.sub B using 1
    dsimp [D]; rw [dot_comm (g _) (f _)]; ring
  have hz := integral_along_zero S i j F D hFD
  let μ := fermionConfigMeasure S N
  have integ (a : RealRep N) (b c : Rep N) : Integrable (fun q => a q * dot (b q) (c q)) μ :=
    (show Continuous _ from a.continuous.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp b.continuous).mul c.continuous))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  change (∫ q, 2 * (w q * dot (g q) (g q)) + 2 * (w q * dot (f q) (h q)) -
    ddw q * dot (f q) (f q) ∂μ) = 0 at hz
  rw [integral_sub (f := fun q => 2*(w q*dot (g q) (g q)) + 2*(w q*dot (f q) (h q)))
    (((integ w g g).const_mul 2).add ((integ w f h).const_mul 2)) (integ ddw f f),
    integral_add ((integ w g g).const_mul 2) ((integ w f h).const_mul 2),
    integral_const_mul, integral_const_mul] at hz
  simp only [pair_rep]; linarith

/-- The first derivative of an H² state in the coordinate `j` of electron `i`. -/
def first (S : Lattice) (u : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3) := jet S u (sectorGradFactor S i j)
/-- The second derivative of an H² state in the coordinate `j` of electron `i`. -/
def second (S : Lattice) (u : SpaceSpinL2 S N) (i : Fin N) (j : Fin 3) :=
  jet S u (fun n => sectorGradFactor S i j n * sectorGradFactor S i j n)

/-- On smooth states the derivative given by the Fourier coefficients is the derivative under
translations. -/
theorem first_eq_sectorGradient (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (hs : SectorSmooth S u) (i : Fin N) (j : Fin 3) :
    first S u i j = sectorGradient S u i j := by
  have hc := poly_tendsto S u hu (sectorGradFactor S i j) (fun n => (sectorGradFactor_bounds S i j n).1)
  have he (M : ℕ) : continuousSectorLp S (poly S u (sectorGradFactor S i j) M) =
      sectorTruncate S M (sectorGradient S u i j) := by
    rw [poly_lp, sectorTruncate]; simp only [sectorCoeff_gradient S u hs, sectorGradFactor]
  simp_rw [he] at hc
  exact tendsto_nhds_unique hc (sectorTruncate_tendsto_L2 S _)

/-- Integration by parts in one coordinate of one electron, with a weight with continuous second
derivatives. -/
theorem weighted_ibp (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (j : Fin 3) (w dw ddw : RealRep N)
    (hw : Along S i j w dw) (hdw : Along S i j dw ddw) :
    2 * pair S w (first S u i j) (first S u i j) =
      pair S ddw u u - 2 * pair S w u (second S u i j) := by
  let a := sectorGradFactor S i j
  let f := poly S u (fun _ => 1)
  let g := poly S u a
  let h := poly S u (fun n => a n * a n)
  have hf : Tendsto (fun M => continuousSectorLp S (f M)) atTop (𝓝 u) := by
    simpa only [f, jet_one S u hu] using poly_tendsto S u hu (fun _ => 1)
      (fun n => by rw [norm_one]; linarith [sectorSymbol_nonneg S n])
  have hg : Tendsto (fun M => continuousSectorLp S (g M)) atTop (𝓝 (first S u i j)) :=
    poly_tendsto S u hu a (fun n => (sectorGradFactor_bounds S i j n).1)
  have hh : Tendsto (fun M => continuousSectorLp S (h M)) atTop (𝓝 (second S u i j)) :=
    poly_tendsto S u hu (fun n => a n * a n) (fun n => (sectorGradFactor_bounds S i j n).2)
  have eqM (M : ℕ) := classical_ibp S i j w dw ddw (f M) (g M) (h M) hw hdw
    (by simpa [f,g,a] using poly_along S u (fun _ => 1) M i j) (poly_along S u a M i j)
  have hl := (pair_tendsto S w hg hg).const_mul (2:ℝ)
  have hr := (pair_tendsto S ddw hf hf).sub ((pair_tendsto S w hf hh).const_mul (2:ℝ))
  exact tendsto_nhds_unique (hl.congr eqM) hr

/-- A function on the cell, evaluated at the position of electron `k`. -/
def electronValue (F : C(Cell, ℝ)) (k : Fin N) : RealRep N :=
  ⟨fun q => F (q k).1, F.continuous.comp (continuous_fst.comp (continuous_apply k))⟩

/-- A continuous function on the cell with its first and second partial derivatives along the axes
of `ℝ³`. -/
structure Profile (S : Lattice) where
  val : C(Cell, ℝ)
  d : Fin 3 → C(Cell, ℝ)
  dd : Fin 3 → C(Cell, ℝ)
  deriv : ∀ (j : Fin 3) (x : Cell) (t : ℝ), HasDerivAt (fun (r : ℝ) => val (toCell (toCoord S (r • EuclideanSpace.single j 1)) + x))
    (d j (toCell (toCoord S (t • EuclideanSpace.single j 1)) + x)) t
  deriv₂ : ∀ (j : Fin 3) (x : Cell) (t : ℝ), HasDerivAt (fun (r : ℝ) => d j (toCell (toCoord S (r • EuclideanSpace.single j 1)) + x))
    (dd j (toCell (toCoord S (t • EuclideanSpace.single j 1)) + x)) t

private lemma tagged_along (S : Lattice) (i : Fin N) (j : Fin 3) (F G : C(Cell, ℝ))
    (der : ∀ (x : Cell) (t : ℝ), HasDerivAt (fun (r : ℝ) => F (toCell (toCoord S (r • EuclideanSpace.single j 1)) + x))
      (G (toCell (toCoord S (t • EuclideanSpace.single j 1)) + x)) t) :
    Along S i j (electronValue F i) (electronValue G i) := by
  intro q t
  simpa only [electronValue, ContinuousMap.coe_mk, displaceElectron, sectorDisplace, sectorAxis, Pi.single_eq_same]
    using der (q i).1 t

/-- The weight `1 + Σ_l χ(x_l)`. -/
def countBase (χ : C(Cell, ℝ)) : RealRep N := 1 + ∑ k, electronValue χ k

private theorem count_along (S : Lattice) (χ : Profile S) (i : Fin N) (j : Fin 3) :
    Along S i j (countBase χ.val) (electronValue (χ.d j) i) := by
  classical
  intro q t
  have der (k : Fin N) : HasDerivAt (fun r => electronValue χ.val k (displaceElectron S i j r q))
      (if k=i then electronValue (χ.d j) i (displaceElectron S i j t q) else 0) t := by
    by_cases hk : k=i
    · subst k; simpa using tagged_along S i j χ.val (χ.d j) (χ.deriv j) q t
    · simpa [electronValue, displaceElectron, sectorDisplace, sectorAxis, Pi.single_eq_of_ne hk, hk] using
        (hasDerivAt_const t (χ.val (toCell (toCoord S (0 : Phys)) + (q k).1)))
  simpa [countBase, ContinuousMap.sum_apply] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => der k)).const_add 1

/-- The weight `η(x_i) (1 + Σ_l χ(x_l))^{k+2}`. -/
def weight (η χ : C(Cell, ℝ)) (k : ℕ) (i : Fin N) : RealRep N :=
  electronValue η i * countBase χ ^ (k+2)

/-- The first derivative of the weight in the coordinate `j` of electron `i`. -/
private def weightD (S : Lattice) (η χ : Profile S) (k : ℕ) (i : Fin N) (j : Fin 3) : RealRep N :=
  electronValue (η.d j) i * countBase χ.val ^ (k+2) +
    ContinuousMap.const _ (k+2 : ℝ) * electronValue η.val i * countBase χ.val ^ (k+1) * electronValue (χ.d j) i

/-- The second derivative of this weight in the coordinate `j` of electron `i`. -/
def weightDD (S : Lattice) (η χ : Profile S) (k : ℕ) (i : Fin N) (j : Fin 3) : RealRep N :=
  electronValue (η.dd j) i * countBase χ.val ^ (k+2) +
  ContinuousMap.const _ (2*(k+2) : ℝ) * electronValue (η.d j) i * countBase χ.val ^ (k+1) * electronValue (χ.d j) i +
  ContinuousMap.const _ ((k+2)*(k+1) : ℝ) * electronValue η.val i * countBase χ.val ^ k * (electronValue (χ.d j) i)^2 +
  ContinuousMap.const _ (k+2 : ℝ) * electronValue η.val i * countBase χ.val ^ (k+1) * electronValue (χ.dd j) i

private lemma weight_derivs (S : Lattice) (η χ : Profile S) (k : ℕ) (i : Fin N) (j : Fin 3) :
    Along S i j (weight η.val χ.val k i) (weightD S η χ k i j) ∧
    Along S i j (weightD S η χ k i j) (weightDD S η χ k i j) := by
  have e := tagged_along S i j η.val (η.d j) (η.deriv j)
  have de := tagged_along S i j (η.d j) (η.dd j) (η.deriv₂ j)
  have c := count_along S χ i j
  have dc := tagged_along S i j (χ.d j) (χ.dd j) (χ.deriv₂ j)
  constructor
  · intro q t
    convert (e q t).mul ((c q t).pow (k+2)) using 1
    · rfl
    · simp [weightD, Nat.cast_add]; ring
  · intro q t
    have h := ((de q t).mul ((c q t).pow (k+2))).add
      (((((e q t).const_mul (k+2 : ℝ)).mul ((c q t).pow (k+1))).mul (dc q t)))
    convert h using 1
    · rfl
    · simp [weightDD, Nat.cast_add]; ring

/-- Integration by parts with the weight `η(x_i) (1 + Σ_l χ(x_l))^{k+2}`. -/
theorem count_ibp (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (η χ : Profile S) (k : ℕ) (i : Fin N) (j : Fin 3) :
    2 * pair S (weight η.val χ.val k i) (first S u i j) (first S u i j) =
      pair S (weightDD S η χ k i j) u u -
      2 * pair S (weight η.val χ.val k i) u (second S u i j) := by
  exact weighted_ibp S u hu i j _ _ _ (weight_derivs S η χ k i j).1 (weight_derivs S η χ k i j).2

/-- One if electron `i` lies in `U` and zero otherwise. -/
def electronIndicator (U : Set Cell) (i : Fin N) (q : SectorConfig N) : ℝ := by
  classical exact if (q i).1 ∈ U then 1 else 0

private lemma patch_sum (U : Set Cell) (q : SectorConfig N) : ∑ i, electronIndicator U i q = electronCount U q := by
  classical simp [electronIndicator, electronCount, Finset.sum_boole]

private lemma active_meas (U : Set Cell) (hU : MeasurableSet U) (i : Fin N) :
    Measurable (electronIndicator U i : SectorConfig N → ℝ) := by
  classical
  have hc : Continuous (fun q : SectorConfig N => (q i).1) := continuous_fst.comp (continuous_apply i)
  exact Measurable.ite (hc.measurable hU) measurable_const measurable_const

/-- Two cutoffs supported in `U`, with first and second partial derivatives bounded by `B`. -/
structure LocalProfiles (S : Lattice) (U : Set Cell) (B : ℝ) where
  η : Profile S
  χ : Profile S
  hU : MeasurableSet U
  hB : 1 ≤ B
  range_η : ∀ x, η.val x ∈ Set.Icc (0 : ℝ) 1
  range_χ : ∀ x, χ.val x ∈ Set.Icc (0 : ℝ) 1
  bound : ∀ j x, |η.d j x| ≤ B ∧ |η.dd j x| ≤ B ∧ |χ.d j x| ≤ B ∧ |χ.dd j x| ≤ B
  outside : ∀ x ∉ U, η.val x = 0 ∧ χ.val x = 0 ∧ ∀ j, η.d j x = 0 ∧ η.dd j x = 0

private lemma base_bounds {S : Lattice} {U : Set Cell} {B : ℝ} (P : LocalProfiles S U B)
    (q : SectorConfig N) : 1 ≤ countBase P.χ.val q ∧ countBase P.χ.val q ≤ 1 + electronCount U q := by
  classical
  simp only [countBase, ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.sum_apply, electronValue, ContinuousMap.coe_mk]
  rw [← patch_sum]
  constructor
  · linarith [Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin N) _ => (P.range_χ (q i).1).1)]
  · gcongr with i
    by_cases hi : (q i).1 ∈ U
    · simpa [electronIndicator,hi] using (P.range_χ (q i).1).2
    · simp [electronIndicator,hi,(P.outside _ hi).2.1]

/-- The constant in the bound of the second derivative of the weight. -/
def cutoffCost (k : ℕ) (B : ℝ) : ℝ :=
  B + 2*(k+2)*B*B + (k+2)*(k+1)*B^2 + (k+2)*B

private lemma weight_bounds {S : Lattice} {U : Set Cell} {B : ℝ} (P : LocalProfiles S U B)
    (k : ℕ) (q : SectorConfig N) (i : Fin N) (j : Fin 3) :
    |weight P.η.val P.χ.val k i q| ≤ electronIndicator U i q * (1+electronCount U q)^(k+2) ∧
    |weightDD S P.η P.χ k i j q| ≤ electronIndicator U i q * cutoffCost k B * (1+electronCount U q)^(k+2) := by
  classical
  obtain ⟨hl,hh⟩ := base_bounds P q
  have h0 := zero_le_one.trans hl
  have hPatch : 0 ≤ 1 + electronCount U q := h0.trans hh
  have hB := zero_le_one.trans P.hB
  let t := (q i).1
  obtain ⟨hed,hedd,hcd,hcdd⟩ := P.bound j t
  have he : |P.η.val t| ≤ 1 := by rw [abs_of_nonneg (P.range_η t).1]; exact (P.range_η t).2
  have powLe (v : ℕ) (hv : v ≤ k+2) : (countBase P.χ.val q)^v ≤ (1+electronCount U q)^(k+2) :=
    (pow_le_pow_right₀ hl hv).trans (pow_le_pow_left₀ h0 hh _)
  by_cases h : t ∈ U
  · simp only [electronIndicator, show (q i).1 ∈ U from h, ite_true, one_mul]
    constructor
    · change |P.η.val t * (countBase P.χ.val q)^(k+2)| ≤ _
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      simpa using mul_le_mul he (powLe _ le_rfl) (pow_nonneg h0 _) zero_le_one
    · simp only [weightDD, ContinuousMap.add_apply, ContinuousMap.mul_apply,
        ContinuousMap.pow_apply, ContinuousMap.const_apply]
      apply (abs_add_le ..).trans
      apply le_trans (add_le_add_left (abs_add_le ..) _)
      apply le_trans (add_le_add_left (add_le_add_left (abs_add_le ..) _) _)
      simp only [abs_mul, abs_pow, abs_of_nonneg h0, electronValue, ContinuousMap.coe_mk]
      have hk : 0 ≤ (k:ℝ)+2 := by positivity
      have hk' : 0 ≤ (k:ℝ)+1 := by positivity
      simp only [abs_of_nonneg hk, abs_of_nonneg hk', abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      change _ ≤ cutoffCost k B * _
      unfold cutoffCost
      conv_rhs => rw [add_mul, add_mul, add_mul]
      apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · exact mul_le_mul hedd (powLe _ le_rfl) (pow_nonneg h0 _) hB
          · calc
              _ ≤ 2 * ((k:ℝ)+2) * B * ((1+electronCount U q)^(k+2)) * B := by
                exact mul_le_mul
                  (mul_le_mul (mul_le_mul_of_nonneg_left hed (by positivity))
                    (powLe (k+1) (by omega)) (pow_nonneg h0 _) (by positivity))
                  hcd (abs_nonneg _) (by positivity)
              _ = _ := by ring
        · calc
            _ ≤ ((k:ℝ)+2)*((k:ℝ)+1)*1 * ((1+electronCount U q)^(k+2)) * B^2 := by
              exact mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
                  (powLe k (by omega)) (pow_nonneg h0 _) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg _) hcd 2) (sq_nonneg _) (by positivity)
            _ = _ := by ring
      · calc
          _ ≤ ((k:ℝ)+2)*1 * ((1+electronCount U q)^(k+2)) * B := by
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
                (powLe (k+1) (by omega)) (pow_nonneg h0 _) (by positivity))
              hcdd (abs_nonneg _) (by positivity)
          _ = _ := by ring
  · obtain ⟨hz,_,hd⟩ := P.outside t h
    dsimp [t] at hz hd h
    simp [electronIndicator,h,weight,weightDD,electronValue,hz,(hd j).1,(hd j).2]

private lemma integrable_test (S : Lattice) (w : RealRep N) (u v : SpaceSpinL2 S N) :
    Integrable (fun q => w q * dot (u q) (v q)) (fermionConfigMeasure S N) := by
  have hd : Integrable (fun q => dot (u q) (v q)) (fermionConfigMeasure S N) := by
    simpa [dot, RCLike.inner_apply',mul_comm] using (L2.integrable_inner (𝕜 := ℂ) u v).re
  exact hd.bdd_mul w.continuous.aestronglyMeasurable (ae_of_all _ w.norm_coe_le_norm)

/-- The moment of order `m` of one plus the number of electrons in `U`. -/
def moment (S : Lattice) (U : Set Cell) (m : ℕ) (u : SpaceSpinL2 S N) : ℝ :=
  ∫ q, (1 + electronCount U q)^m * ‖u q‖^2 ∂fermionConfigMeasure S N

/-- The squared second derivatives of a state in the electrons in `U`. -/
def localHess (S : Lattice) (U : Set Cell) (u : SpaceSpinL2 S N) : ℝ :=
  ∑ i, ∑ j, ∫ q, electronIndicator U i q * ‖second S u i j q‖^2 ∂fermionConfigMeasure S N

/-- The kinetic energy with the weight `η(x_i) (1 + Σ_l χ(x_l))^{k+2}`. -/
def weightedKinetic (S : Lattice) (η χ : C(Cell,ℝ)) (k : ℕ) (u : SpaceSpinL2 S N) : ℝ :=
  ∑ i, ∑ j, pair S (weight η χ k i) (first S u i j) (first S u i j)

private lemma sq_integrable (S : Lattice) (u : SpaceSpinL2 S N) :
    Integrable (fun q => ‖u q‖^2) (fermionConfigMeasure S N) :=
  (Lp.memLp u).norm.integrable_sq

theorem moment_integrable (S : Lattice) {U : Set Cell} (hU : MeasurableSet U) (m : ℕ)
    (u : SpaceSpinL2 S N) :
    Integrable (fun q => (1 + electronCount U q) ^ m * ‖u q‖ ^ 2) (fermionConfigMeasure S N) :=
  ((Lp.memLp u).norm.integrable_sq).bdd_mul
    (((measurable_electronCount hU).const_add 1).pow_const m).aestronglyMeasurable
    (c := (1 + N) ^ m) (.of_forall fun q => by
      have h := electronCount_le U q
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _)

private lemma active_integrable {S : Lattice} {U : Set Cell} (hU : MeasurableSet U) (i : Fin N)
    {g : SectorConfig N → ℝ} (hg : Integrable g (fermionConfigMeasure S N)) :
    Integrable (fun q => electronIndicator U i q * g q) (fermionConfigMeasure S N) := by
  apply hg.bdd_mul (active_meas U hU i).aestronglyMeasurable (c := 1)
  apply ae_of_all; intro q; unfold electronIndicator; split <;> simp

private lemma young_on_tag {S : Lattice} {U : Set Cell} {B : ℝ}
    (P : LocalProfiles S U B) (k : ℕ) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (j : Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    2*t*pair S (weight P.η.val P.χ.val k i) (first S u i j) (first S u i j) ≤
      (t*cutoffCost k B+t^2) * (∫ q, electronIndicator U i q * ((1+electronCount U q)^(2*(k+2)) * ‖u q‖^2)
        ∂fermionConfigMeasure S N) +
      ∫ q, electronIndicator U i q * ‖second S u i j q‖^2 ∂fermionConfigMeasure S N := by
  classical
  let μ := fermionConfigMeasure S N
  let w := weight P.η.val P.χ.val k i
  let dd := weightDD S P.η P.χ k i j
  let v := second S u i j
  have h := count_ibp S u hu P.η P.χ k i j
  rw [show 2*t*pair S w _ _ = t*(2*pair S w (first S u i j) (first S u i j)) by ring, h,
    pair_eq, pair_eq, ← integral_const_mul (t*cutoffCost k B+t^2), ← integral_add
      ((active_integrable P.hU i (moment_integrable S P.hU _ u)).const_mul _)
      (active_integrable P.hU i (sq_integrable S v)),
    ← integral_const_mul (2:ℝ), ← integral_sub (integrable_test S dd u u) ((integrable_test S w u v).const_mul _),
    ← integral_const_mul]
  apply integral_mono (( (integrable_test S dd u u).sub ((integrable_test S w u v).const_mul _)).const_mul _)
    (((active_integrable P.hU i (moment_integrable S P.hU _ u)).const_mul _).add
      (active_integrable P.hU i (sq_integrable S v)))
  intro q
  obtain ⟨hw,hd⟩ := weight_bounds P k q i j
  change |w q| ≤ _ at hw
  change |dd q| ≤ _ at hd
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [dot_self]
  by_cases hx : (q i).1 ∈ U
  · have ha : electronIndicator U i q = 1 := by simp [electronIndicator,hx]
    rw [ha, one_mul] at hw hd
    simp only [ha,one_mul]
    let z := 1+electronCount U q
    let p := z^(k+2)
    have hz : 1 ≤ z := by dsimp [z]; linarith [electronCount_le U q |>.1]
    have hp : 1 ≤ p := one_le_pow₀ hz
    have hc : 0 ≤ cutoffCost k B := by have := P.hB; unfold cutoffCost; positivity
    have h1 : dd q * dot (u q) (u q) ≤ cutoffCost k B*p^2*‖u q‖^2 := by
      rw [dot_self]; gcongr
      exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc))
    rw [dot_self] at h1
    have h2 : -(w q * dot (u q) (v q)) ≤ p * (‖u q‖ * ‖v q‖) :=
      (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul hw (dot_le ..) (abs_nonneg _) (by linarith)))
    have h1' := mul_le_mul_of_nonneg_left h1 ht
    have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*t by positivity)
    have hzpow : z^(2*(k+2)) = p^2 := by simp [p, ← pow_mul, Nat.mul_comm]
    change _ ≤ (t*cutoffCost k B + t^2) * (z^(2*(k+2))*‖u q‖^2) + ‖v q‖^2
    rw [hzpow]; nlinarith [sq_nonneg (t*p*‖u q‖ - ‖v q‖)]
  · have ha : electronIndicator U i q = 0 := by simp [electronIndicator,hx]
    simp only [ha,zero_mul] at hw hd
    have hw0 := abs_nonpos_iff.mp hw
    have hd0 := abs_nonpos_iff.mp hd
    change t*(dd q * ‖u q‖^2 - 2*(w q * dot (u q) (v q))) ≤ _
    simp [hw0,hd0,ha]

/-- The weighted kinetic energy is bounded by the moment of order `2(k+2)+1` of the electron count
in `U` and by the second derivatives in `U`. The parameter `t` does not depend on the state, so
the bound can be summed over the Gibbs weights. -/
theorem count_energy_parameter {S : Lattice} {U : Set Cell} {B : ℝ}
    (P : LocalProfiles S U B) (k : ℕ) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (t : ℝ) (ht : 0 ≤ t) :
    2*t*weightedKinetic S P.η.val P.χ.val k u ≤
      3*(t*cutoffCost k B + t^2)*moment S U (2*(k+2)+1) u + localHess S U u := by
  classical
  let μ := fermionConfigMeasure S N
  let Q := fun q : SectorConfig N => (1+electronCount U q)^(2*(k+2))*‖u q‖^2
  let M := fun i : Fin N => ∫ q, electronIndicator U i q * Q q ∂μ
  have hM : ∑ i, M i ≤ moment S U (2*(k+2)+1) u := by
    change (∑ i, ∫ q, electronIndicator U i q * Q q ∂μ) ≤ _
    rw [← integral_finsetSum _ (fun i _ => active_integrable P.hU i (moment_integrable S P.hU _ u))]
    apply integral_mono (integrable_finsetSum _ fun i _ => active_integrable P.hU i
      (moment_integrable S P.hU _ u)) (moment_integrable S P.hU _ u)
    intro q
    dsimp only
    rw [← Finset.sum_mul, patch_sum, pow_succ (1+electronCount U q) (2*(k+2))]
    have := electronCount_le U q
    nlinarith [mul_nonneg (pow_nonneg (show 0 ≤ 1+electronCount U q by linarith) (2*(k+2))) (sq_nonneg ‖u q‖)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin N) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (j : Fin 3) _ => young_on_tag P k u hu i j t ht
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hc : 0 ≤ cutoffCost k B := by have := P.hB; unfold cutoffCost; positivity
  have hm := mul_le_mul_of_nonneg_left hM (show 0 ≤ 3*(t*cutoffCost k B+t^2) by positivity)
  unfold weightedKinetic localHess
  dsimp [M,Q,μ] at hm
  norm_num only [Nat.cast_ofNat] at hsum
  linarith

end ThermalCrystals.WeightedDerivatives
