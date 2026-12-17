import ThermalCrystals.WardAbsorptionPilot
/-! # Smooth multipliers in the Fourier kinetic graph of the physical spin sector -/
noncomputable section
open MeasureTheory Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace ThermalCrystals.GateKinetic
variable {N : ℕ}
abbrev Rep (N : ℕ) := C(SectorConfig N, ℝ)

/-- Multiplication by a real continuous configuration gate in physical L². -/
def mult (S : Lattice) (g : Rep N) : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (fermionConfigMeasure S N) ∞ 2 2
    (ContinuousMap.toLp (E := ℂ) ∞ (fermionConfigMeasure S N) ℂ
      ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩)

lemma mult_ae (S : Lattice) (g : Rep N) (u : SpaceSpinL2 S N) :
    ⇑(mult S g u) =ᵐ[fermionConfigMeasure S N] fun x => (g x : ℂ) * u x := by
  let μ := fermionConfigMeasure S N
  let gc : C(SectorConfig N,ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  let w := ContinuousMap.toLp (E := ℂ) ∞ μ ℂ gc
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) w u,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ gc] with x h₁ h₂
  exact h₁.trans (congrArg (fun z : ℂ => z * u x) h₂)

lemma mult_symm (S : Lattice) (g : Rep N) (u v : SpaceSpinL2 S N) :
    inner ℂ (mult S g u) v = inner ℂ u (mult S g v) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae S g u,mult_ae S g v] with x hu hv
  simp only [hu,hv,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

private def freq (S : Lattice) (i : Fin N) (j : Fin 3) (n : SectorFreq N) : ℂ :=
  I * (S.momentum 0 (n i) j : ℂ)

private lemma matrix_integral (S : Lattice) (g : Rep N) (s t : SectorSpin N) (n m : SectorFreq N) :
    inner ℂ (sectorMode S s n) (mult S g (sectorMode S t m)) =
      ∫ x, conj (sectorModeContinuous S s n x) * (g x : ℂ) * sectorModeContinuous S t m x
        ∂fermionConfigMeasure S N := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult_ae S g (sectorMode S t m),sectorMode_apply_ae S s n,sectorMode_apply_ae S t m]
    with x hx hs ht
  simp only [RCLike.inner_apply',hx,hs,ht]
  change _ = conj (sectorModeValue S s n x) * (g x : ℂ) * sectorModeValue S t m x
  ring

/-- The derivative of the gate transfers precisely the difference of the two
physical momenta across a matrix element, for each spin and frequency. -/
private lemma matrix_derivative (S : Lattice) (i : Fin N) (j : Fin 3) (g d : Rep N)
    (hd : WardPilot.Along S i j g d) (s t : SectorSpin N) (n m : SectorFreq N) :
    inner ℂ (sectorMode S s n) (mult S d (sectorMode S t m)) =
      (freq S i j n - freq S i j m) * inner ℂ (sectorMode S s n) (mult S g (sectorMode S t m)) := by
  let a := sectorModeContinuous S s n
  let b := sectorModeContinuous S t m
  let A := freq S i j n
  let B := freq S i j m
  let f (w : Rep N) : C(SectorConfig N,ℂ) :=
    ⟨fun x => conj (a x) * (w x : ℂ) * b x, by fun_prop⟩
  have der : WardPilot.Along S i j (f g) (f d + (B-A) • f g) := by
    intro x τ
    have ha := sectorMode_classicalGradient S s n i j x τ
    have hb := sectorMode_classicalGradient S t m i j x τ
    have h₁ := Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ ha
    have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hd x τ)
    have h := (h₁.mul h₂).mul hb
    let y := sectorDisplace S (sectorAxis i j τ) x
    change HasDerivAt _ ((conj (A*a y) * (g y:ℂ) + conj (a y) * (d y:ℂ)) * b y +
        conj (a y) * (g y:ℂ) * (B*b y)) τ at h
    change HasDerivAt _ (conj (a y) * (d y:ℂ) * b y + (B-A)*(conj (a y) * (g y:ℂ) * b y)) τ
    convert h using 1
    · rfl
    rw [map_mul,show conj A = -A by simp [A,freq]]
    ring
  have hi (w : Rep N) : Integrable (f w) (fermionConfigMeasure S N) :=
    (f w).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz := WardPilot.integral_along_zero S i j (f g) (f d + (B-A) • f g) der
  change (∫ x, f d x + (B-A) * f g x ∂fermionConfigMeasure S N) = 0 at hz
  rw [integral_add (hi d) ((hi g).const_mul _),integral_const_mul] at hz
  simp only [matrix_integral]
  change (∫ x, f d x ∂fermionConfigMeasure S N) = (A-B) * ∫ x, f g x ∂fermionConfigMeasure S N
  linear_combination hz

private def WeakD (S : Lattice) (i : Fin N) (j : Fin 3) (u du : SpaceSpinL2 S N) : Prop :=
  ∀ s n, sectorCoeff S du s n = freq S i j n * sectorCoeff S u s n

private lemma weakD_mult (S : Lattice) (i : Fin N) (j : Fin 3) (g d : Rep N)
    (hg : WardPilot.Along S i j g d) (u du : SpaceSpinL2 S N) (hu : WeakD S i j u du) :
    WeakD S i j (mult S g u) (mult S d u + mult S g du) := by
  intro s n
  let test := innerSL ℂ (sectorMode S s n)
  let read (w : Rep N) := test.comp (mult S w)
  have row (k : ℕ) : read d (sectorTruncate S k u) + read g (sectorTruncate S k du) =
      freq S i j n * read g (sectorTruncate S k u) := by
    simp only [sectorTruncate,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro m _
    change sectorCoeff S u t m * inner ℂ _ (mult S d _) +
      sectorCoeff S du t m * inner ℂ _ (mult S g _) = _
    rw [matrix_derivative S i j g d hg s t n m, hu]
    change _ = freq S i j n * (sectorCoeff S u t m * inner ℂ _ (mult S g _))
    ring
  have limit (w : Rep N) (v : SpaceSpinL2 S N) :
      Tendsto (fun k => read w (sectorTruncate S k v)) atTop (𝓝 (read w v)) :=
    ((read w).continuous.tendsto v).comp (sectorTruncate_tendsto_L2 S v)
  change test (mult S d u + mult S g du) = _
  rw [map_add]
  exact tendsto_nhds_unique (((limit d u).add (limit g du)).congr row) ((limit g u).const_mul _)

private lemma weakD_add (S : Lattice) (i : Fin N) (j : Fin 3) {u du v dv : SpaceSpinL2 S N}
    (hu : WeakD S i j u du) (hv : WeakD S i j v dv) : WeakD S i j (u+v) (du+dv) := by
  intro s n
  simp only [sectorCoeff,inner_add_right]
  change sectorCoeff S du s n + sectorCoeff S dv s n = _
  rw [hu,hv,mul_add]
  rfl

private lemma jet_coeff (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (a : SectorFreq N → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1 + 2*sectorSymbol S n)
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S (WardPilot.jet S u a) s n = a n * sectorCoeff S u s n := by
  have sums (t : SectorSpin N) : Summable fun m => (a m * sectorCoeff S u t m) • sectorMode S t m := by
    apply ((sectorMode_orthonormal S t).orthogonalFamily.summable_iff_norm_sq_summable _).mpr
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hu t)
    intro m
    change ‖a m * sectorCoeff S u t m‖ ^ 2 ≤ _
    rw [norm_mul,mul_pow]
    gcongr
    exact ha m
  change (innerSL ℂ (sectorMode S s n)) (∑ t, ∑' m, (a m * sectorCoeff S u t m) • sectorMode S t m) = _
  simp only [map_sum]
  simp_rw [ContinuousLinearMap.map_tsum _ (sums _)]
  have orth (t : SectorSpin N) (m : SectorFreq N) : inner ℂ (sectorMode S s n) (sectorMode S t m) =
      (if s=t then 1 else 0)*(if n=m then 1 else 0) := sectorCoeff_mode S s t n m
  simp [innerSL_apply_apply,orth,mul_ite]

private lemma freq_bounds (S : Lattice) (i : Fin N) (j : Fin 3) (n : SectorFreq N) :
    ‖freq S i j n‖ ≤ 1+2*sectorSymbol S n ∧ ‖freq S i j n * freq S i j n‖ ≤ 1+2*sectorSymbol S n := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun k => S.kin 0 (n k))
    (fun k _ => by unfold Lattice.kin; positivity) (Finset.mem_univ i)
  have hh := Finset.single_le_sum (s := Finset.univ) (f := fun a => S.momentum 0 (n i) a ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  change _ ≤ sectorSymbol S n at h
  unfold Lattice.kin at h
  simp only [freq,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  constructor
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (S.momentum 0 (n i) j + 1)],
      by nlinarith [sq_nonneg (S.momentum 0 (n i) j - 1)]⟩
  · rw [← sq,sq_abs]; linarith

private lemma weak_jets (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (j : Fin 3) :
    WeakD S i j u (WardPilot.first S u i j) ∧
    WeakD S i j (WardPilot.first S u i j) (WardPilot.second S u i j) := by
  have first (s n) := jet_coeff S u hu (freq S i j) (fun m => (freq_bounds S i j m).1) s n
  refine ⟨first, fun s n => ?_⟩
  have second := jet_coeff S u hu (fun m => freq S i j m * freq S i j m) (fun m => (freq_bounds S i j m).2) s n
  change sectorCoeff S (WardPilot.jet S u (fun m => freq S i j m * freq S i j m)) s n = _ * sectorCoeff S (WardPilot.jet S u (freq S i j)) s n
  rw [second,first,mul_assoc]

/-- Continuous first and diagonal second physical derivatives for a real
configuration gate, with periodic translations through the cell seams. -/
structure Derivatives (S : Lattice) (g : Rep N) where
  d : Fin N → Fin 3 → Rep N
  dd : Fin N → Fin 3 → Rep N
  first : ∀ i j, WardPilot.Along S i j g (d i j)
  second : ∀ i j, WardPilot.Along S i j (d i j) (dd i j)

private lemma weak_symbol (S : Lattice) (n : SectorFreq N) :
    (-(1/2 : ℂ)) * (∑ i, ∑ j, freq S i j n * freq S i j n) = (sectorSymbol S n : ℂ) := by
  simp only [freq,sectorSymbol,Lattice.kin,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring_nf
  simp
  <;> ring

private lemma coeff_ext (S : Lattice) {u v : SpaceSpinL2 S N}
    (h : ∀ s n, sectorCoeff S u s n = sectorCoeff S v s n) : u = v := by
  apply tendsto_nhds_unique _ (sectorTruncate_tendsto_L2 S v)
  exact (sectorTruncate_tendsto_L2 S u).congr fun k => by simp only [sectorTruncate,h]

lemma graph_of_coeff (S : Lattice) (v H : SpaceSpinL2 S N)
    (h : ∀ s n, sectorCoeff S H s n = (sectorSymbol S n : ℂ) * sectorCoeff S v s n) :
    ∃ hv : sectorMemH2 S v, sectorKinOp S v hv = H := by
  have hv : sectorMemH2 S v := by
    intro s
    have hs := (sectorMode_orthonormal S s).inner_products_summable (v + (2:ℂ) • H)
    apply hs.congr
    intro n
    change ‖inner ℂ (sectorMode S s n) (v + (2:ℂ) • H)‖^2 = _
    rw [inner_add_right,inner_smul_right]
    change ‖sectorCoeff S v s n + 2*sectorCoeff S H s n‖^2 = _
    rw [h,show sectorCoeff S v s n + 2 * ((sectorSymbol S n:ℂ) * sectorCoeff S v s n) =
      ((1+2*sectorSymbol S n : ℝ):ℂ) * sectorCoeff S v s n by push_cast; ring]
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact ⟨hv,coeff_ext S fun s n => (sectorCoeff_kinOp S v hv s n).trans (h s n).symm⟩

/-- The first-order commutator vector in the actual configuration Hilbert space. -/
def correction (S : Lattice) {g : Rep N} (G : Derivatives S g) (u : SpaceSpinL2 S N) :
    SpaceSpinL2 S N :=
  (-(1/2 : ℂ)) • ∑ i, ∑ j, (mult S (G.dd i j) u + (2:ℂ) • mult S (G.d i j) (WardPilot.first S u i j))

private lemma coeff_sum_second (S : Lattice) (u : SpaceSpinL2 S N) (D : Fin N → Fin 3 → SpaceSpinL2 S N)
    (h : ∀ i j s n, sectorCoeff S (D i j) s n = freq S i j n * (freq S i j n * sectorCoeff S u s n))
    (s : SectorSpin N) (n : SectorFreq N) :
    sectorCoeff S ((-(1/2 : ℂ)) • ∑ i, ∑ j, D i j) s n = (sectorSymbol S n : ℂ)*sectorCoeff S u s n := by
  change (innerSL ℂ (sectorMode S s n)) _ = _
  simp only [map_smul,map_sum,smul_eq_mul]
  change -(1/2:ℂ) * (∑ i, ∑ j, sectorCoeff S (D i j) s n) = _
  simp only [h,← mul_assoc,← Finset.sum_mul,← weak_symbol S n]

/-- A C² real gate preserves the physical Fourier graph domain, with the exact
first-order correction. No multiplier bound or gated-domain assumption is needed. -/
theorem graph_mult (S : Lattice) {g : Rep N} (G : Derivatives S g)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    ∃ hv : sectorMemH2 S (mult S g u),
      sectorKinOp S (mult S g u) hv = mult S g (sectorKinOp S u hu) + correction S G u := by
  let f := WardPilot.first S u
  let h := WardPilot.second S u
  let D := fun i j => mult S (G.dd i j) u + (2:ℂ) • mult S (G.d i j) (f i j) + mult S g (h i j)
  have hd (i j s n) : sectorCoeff S (D i j) s n =
      freq S i j n * (freq S i j n * sectorCoeff S (mult S g u) s n) := by
    obtain ⟨h₁,h₂⟩ := weak_jets S u hu i j
    have d₀ := weakD_mult S i j g _ (G.first i j) u _ h₁
    have d₁ := weakD_mult S i j _ _ (G.second i j) u _ h₁
    have d₂ := weakD_mult S i j _ _ (G.first i j) _ _ h₂
    have d₃ := weakD_add S i j d₁ d₂ s n
    rw [d₀] at d₃
    convert d₃ using 2
    dsimp only [D,f,h]
    module
  have hK : (-(1/2:ℂ)) • ∑ i, ∑ j, h i j = sectorKinOp S u hu := by
    apply coeff_ext S
    intro s n
    rw [sectorCoeff_kinOp]
    exact coeff_sum_second S u h (fun i j s n => ((weak_jets S u hu i j).2 s n).trans
      (congrArg _ ((weak_jets S u hu i j).1 s n))) s n
  have combine : (-(1/2 : ℂ)) • ∑ i, ∑ j, D i j =
      mult S g (sectorKinOp S u hu) + correction S G u := by
    rw [← hK]
    simp only [D,correction,f,map_smul,map_sum,Finset.sum_add_distrib,smul_add]
    abel
  apply graph_of_coeff
  intro s n
  rw [← combine]
  exact coeff_sum_second S _ D hd s n

/-- The physical second derivative of a Fourier graph vector is the square of
its Cartesian multiplier. -/
theorem second_coefficient (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u)
    (i : Fin N) (j : Fin 3) (s : SectorSpin N) (n : SectorFreq N) :
    let m := I*(S.momentum 0 (n i) j:ℂ)
    sectorCoeff S (WardPilot.second S u i j) s n = (m*m)*sectorCoeff S u s n := by
  intro m
  obtain ⟨h₁,h₂⟩ := weak_jets S u hu i j
  rw [h₂ s n,h₁ s n]
  exact (mul_assoc _ _ _).symm

/-- Both Cartesian product rules on the same physical graph vector. The second
line retains the direction, before summing the kinetic energy over particles. -/
theorem directional_product (S : Lattice) {g : Rep N} (G : Derivatives S g)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (i : Fin N) (j : Fin 3) :
    WardPilot.first S (mult S g u) i j = mult S (G.d i j) u + mult S g (WardPilot.first S u i j) ∧
    WardPilot.second S (mult S g u) i j = mult S (G.dd i j) u +
      (2:ℂ) • mult S (G.d i j) (WardPilot.first S u i j) + mult S g (WardPilot.second S u i j) := by
  obtain ⟨hv,_⟩ := graph_mult S G u hu
  obtain ⟨h₁,h₂⟩ := weak_jets S u hu i j
  obtain ⟨k₁,k₂⟩ := weak_jets S (mult S g u) hv i j
  have d₀ := weakD_mult S i j g _ (G.first i j) u _ h₁
  have first := coeff_ext S fun s n => (k₁ s n).trans (d₀ s n).symm
  refine ⟨first,coeff_ext S fun s n => ?_⟩
  have dq := weakD_add S i j (weakD_mult S i j _ _ (G.second i j) u _ h₁)
    (weakD_mult S i j _ _ (G.first i j) _ _ h₂) s n
  rw [k₂ s n,first,← dq]
  congr 1
  module

private lemma weak_skew (S : Lattice) (i : Fin N) (j : Fin 3) {u du v dv : SpaceSpinL2 S N}
    (hu : WeakD S i j u du) (hv : WeakD S i j v dv) :
    inner ℂ du v + inner ℂ u dv = 0 := by
  have each (k : ℕ) : inner ℂ du (sectorTruncate S k v) + inner ℂ u (sectorTruncate S k dv) = 0 := by
    simp only [sectorTruncate,inner_sum,inner_smul_right,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro n _
    have hd := congrArg conj (hu s n)
    have hc : conj (freq S i j n) = - freq S i j n := by simp [freq]
    change conj (inner ℂ (sectorMode S s n) du) = conj (freq S i j n * inner ℂ (sectorMode S s n) u) at hd
    rw [map_mul,hc,inner_conj_symm,inner_conj_symm] at hd
    rw [hd,hv]
    ring
  have lim (a b : SpaceSpinL2 S N) := ((innerSL ℂ a).continuous.tendsto b).comp (sectorTruncate_tendsto_L2 S b)
  exact tendsto_nhds_unique (((lim du v).add (lim u dv)).congr each) tendsto_const_nhds

private lemma mult_comm (S : Lattice) (g d : Rep N) (u : SpaceSpinL2 S N) :
    mult S g (mult S d u) = mult S d (mult S g u) := by
  apply Lp.ext
  filter_upwards [mult_ae S g (mult S d u),mult_ae S d (mult S g u),
    mult_ae S d u,mult_ae S g u] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,mul_left_comm]

/-- Pairing the commutator with the gated column leaves exactly the positive
first-derivative cost, summed over physical Cartesian directions and all tags. -/
theorem correction_pair (S : Lattice) {g : Rep N} (G : Derivatives S g)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    (inner ℂ (mult S g u) (correction S G u)).re =
      (1/2 : ℝ) * ∑ i, ∑ j, ‖mult S (G.d i j) u‖^2 := by
  let v := mult S g u
  have row (i j) :
      (inner ℂ v (mult S (G.dd i j) u + (2:ℂ) • mult S (G.d i j) (WardPilot.first S u i j))).re =
        -‖mult S (G.d i j) u‖^2 := by
    let f := WardPilot.first S u i j
    let d := G.d i j
    let w := mult S d u
    have h₁ := (weak_jets S u hu i j).1
    have eqn := weak_skew S i j (weakD_mult S i j g d (G.first i j) u f h₁)
      (weakD_mult S i j d _ (G.second i j) u f h₁)
    change inner ℂ (w + mult S g f) w + inner ℂ v (mult S (G.dd i j) u + mult S d f) = 0 at eqn
    have cross : (inner ℂ (mult S g f) w).re = (inner ℂ v (mult S d f)).re := by
      rw [mult_symm,show mult S g w = mult S d v from mult_comm S g d u,← mult_symm]
      exact congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) _ _) |>.symm
    simp only [inner_add_left,inner_add_right] at eqn
    have h := congrArg Complex.re eqn
    have hs : (inner ℂ w w).re = ‖w‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) w
    simp only [Complex.add_re,Complex.zero_re,hs,cross] at h
    change (inner ℂ v (mult S (G.dd i j) u + (2:ℂ) • mult S d f)).re = -‖w‖^2
    simp only [inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,
      show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,zero_mul,sub_zero]
    linarith
  change (inner ℂ v _).re = _
  simp only [correction,inner_smul_right,inner_sum]
  rw [Complex.mul_re, show (-(1/2:ℂ)).re = -(1/2:ℝ) by norm_num,
    show (-(1/2:ℂ)).im = 0 by norm_num,zero_mul,sub_zero]
  simp only [Complex.re_sum,row,Finset.sum_neg_distrib]
  ring

end ThermalCrystals.GateKinetic
