module

public import ThermalCrystals.Ground.ColumnGraph
public import ThermalCrystals.ForceBalanceKineticStress
public import ThermalCrystals.FourierCoefficients

/-! # The Rellich identity of the column

Let `F` be the column of a ground state, `n = ‖F‖²` its density, `T = ‖∇F‖²`, and `S` the real part
of `⟪F, (K + V_x - E₀) F⟫`, where `K` is the kinetic energy of the spectators and `V_x` the Coulomb
energy with the tag at `x`. The equation for the column gives `Δn = 2 T + 4 S`
(`GroundCell.rellich_isLaplacian`) and `∂ₐn = 2 Re ⟪F, ∂ₐF⟫` (`GroundCell.current_coeff`), both on
the Fourier side. -/

@[expose] public noncomputable section

open MeasureTheory Complex
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals.Ground

open ForceBalance Interacting

variable {N : ℕ}

/-- The Fourier form of `Δ|u|² = 2 |∇u|² + 2 Re ⟪u, Δu⟫` in the position of the tag. -/
theorem tag_rellich_mode (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ) {u : SpaceSpinL2 S N}
    (hu : sectorMemH2 S u) :
    ∑ a : Fin 3, tagCross S i k (hardySectorGradient S u i a) (hardySectorGradient S u i a)
      - tagCross S i k u (tagKinOp S i u) - tagCross S i k (tagKinOp S i u) u
      = -(S.kin 0 k : ℂ) * tagCross S i k u u := by
  have h := tagCross_hasSum S i k
  have A := hasSum_sum (s := Finset.univ) fun a _ =>
    h (hardySectorGradient S u i a) (hardySectorGradient S u i a)
  have B := (A.sub (h u (tagKinOp S i u))).sub (h (tagKinOp S i u) u)
  apply B.unique
  refine ((h u u).mul_left (-(S.kin 0 k : ℂ))).congr_fun ?_
  intro ⟨s, n⟩
  simp only [sectorCoeff_hardySectorGradient S u hu.memH1, sectorCoeff_tagKinOp S i hu,
    Pi.add_apply, Pi.single_eq_same, sectorGradFactor, momentum_zero_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Lattice.kin, Fin.sum_univ_three]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Fourier form of `∂ₐ |u|² = 2 Re ⟪u, ∂ₐ u⟫` in the tagged electron. -/
theorem tag_current_mode (L : Lattice) (i : Fin N) (k : Fin 3 → ℤ) (a : Fin 3)
    {u : SpaceSpinL2 L N} (hu : sectorMemH1 L u) :
    tagCross L i k u (hardySectorGradient L u i a) + tagCross L i k (hardySectorGradient L u i a) u
      = -(I * (L.momentum 0 k a : ℂ)) * tagCross L i k u u := by
  have h := tagCross_hasSum L i k
  apply ((h u (hardySectorGradient L u i a)).add (h (hardySectorGradient L u i a) u)).unique
  refine ((h u u).mul_left (-(I * (L.momentum 0 k a : ℂ)))).congr_fun ?_
  intro ⟨s, n⟩
  simp only [sectorCoeff_hardySectorGradient L u hu, Pi.add_apply, Pi.single_eq_same,
    sectorGradFactor, momentum_zero_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-! ## Weighted inner products of columns -/

section Curry

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]

/-- A bounded weight against the pointwise inner product of two `L²(μ × ν)` columns is the
product integral of the entries. -/
theorem integral_mul_inner_curryL2 {f f' : X → Y → ℂ} (hf : StronglyMeasurable (Function.uncurry f))
    (hf' : StronglyMeasurable (Function.uncurry f'))
    (hfin : ∫⁻ p, ‖Function.uncurry f p‖ₑ ^ 2 ∂(μ.prod ν) < ∞)
    (hfin' : ∫⁻ p, ‖Function.uncurry f' p‖ₑ ^ 2 ∂(μ.prod ν) < ∞)
    {φ : X → ℂ} (hφ : Measurable φ) {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C) :
    ∫ x, φ x * inner ℂ (curryL2 ν f x) (curryL2 ν f' x) ∂μ =
      ∫ p, φ p.1 * (conj (f p.1 p.2) * f' p.1 p.2) ∂(μ.prod ν) := by
  have h2 : MemLp (Function.uncurry f) 2 (μ.prod ν) :=
    (memLp_two_iff_lintegral hf.aestronglyMeasurable).2 hfin
  have h2' : MemLp (Function.uncurry f') 2 (μ.prod ν) :=
    (memLp_two_iff_lintegral hf'.aestronglyMeasurable).2 hfin'
  have hint : Integrable (fun p : X × Y => conj (f p.1 p.2) * f' p.1 p.2) (μ.prod ν) :=
    h2.star.integrable_mul h2'
  have hG : Integrable (fun p : X × Y => φ p.1 * (conj (f p.1 p.2) * f' p.1 p.2)) (μ.prod ν) :=
    hint.bdd_mul (hφ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => hb p.1)
  rw [integral_prod _ hG]
  refine integral_congr_ae ?_
  filter_upwards [ae_memLp_slice hf hfin, ae_memLp_slice hf' hfin'] with x hx hx'
  rw [inner_curryL2 _ hx', ← integral_const_mul]
  refine integral_congr_ae ((coeFn_curryL2 hx).mono fun y hy => ?_)
  simp only [hy]

end Curry

section Slices

variable {S : Lattice} {N n : ℕ} (hN : N = n + 1)

/-- Tag position, then tag spin and spectators, as one measurable equivalence onto
`N`-electron configurations. -/
def sliceEquiv (hN : N = n + 1) :
    (Cell × (Fin 2 × (Fin n → Cell × Fin 2))) ≃ᵐ (Fin N → Cell × Fin 2) :=
  MeasurableEquiv.prodAssoc.symm.trans (tagJoin hN)

theorem sliceEquiv_apply (p : Cell × (Fin 2 × (Fin n → Cell × Fin 2))) :
    sliceEquiv hN p = tagJoin hN ((p.1, p.2.1), p.2.2) := rfl

theorem measurePreserving_sliceEquiv (S : Lattice) :
    MeasurePreserving (sliceEquiv hN)
      ((cellMeasure S).prod ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n)))
      (fermionConfigMeasure S N) := by
  have hassoc := (measurePreserving_prodAssoc (cellMeasure S) (Measure.count : Measure (Fin 2))
    (fermionConfigMeasure S n)).symm
  exact (measurePreserving_tagJoin S hN).comp hassoc

/-- A bounded tag weight against a product of two `N`-electron vectors, read on tagged
slices. -/
theorem integral_tagSlices (u v : SpaceSpinL2 S N) (φ : Cell → ℂ) :
    ∫ p, φ p.1 * (conj (u (tagJoin hN ((p.1, p.2.1), p.2.2))) * v (tagJoin hN ((p.1, p.2.1), p.2.2)))
        ∂((cellMeasure S).prod ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))) =
      ∫ c, φ (c (tagIndex hN)).1 * (conj (u c) * v c) ∂fermionConfigMeasure S N := by
  refine Eq.trans ?_ ((measurePreserving_sliceEquiv hN S).integral_comp'
    (fun c => φ (c (tagIndex hN)).1 * (conj (u c) * v c)))
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [sliceEquiv_apply, tagJoin_tagIndex]

theorem integrable_tagSlices (u v : SpaceSpinL2 S N) {φ : Cell → ℂ} (hφ : Measurable φ) {C : ℝ}
    (hb : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun p : Cell × (Fin 2 × (Fin n → Cell × Fin 2)) =>
      φ p.1 * (conj (u (tagJoin hN ((p.1, p.2.1), p.2.2))) * v (tagJoin hN ((p.1, p.2.1), p.2.2))))
        ((cellMeasure S).prod ((Measure.count : Measure (Fin 2)).prod (fermionConfigMeasure S n))) := by
  have hmp := measurePreserving_sliceEquiv hN S
  have hu : MemLp (fun p => u (sliceEquiv hN p)) 2 _ := (Lp.memLp u).comp_measurePreserving hmp
  have hv : MemLp (fun p => v (sliceEquiv hN p)) 2 _ := (Lp.memLp v).comp_measurePreserving hmp
  exact (hu.star.integrable_mul hv).bdd_mul (hφ.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => hb p.1)

end Slices

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

namespace GroundCell

section Columns

variable (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "hN" => particles_succ M hl
local notation "n" => spectators M l
local notation "NN" => M.q * l ^ 3

private theorem levelColumnFun_pair (h h' : ℕ → SpaceSpinL2 S NN) (φ : Cell → ℂ) (x : Cell)
    (k : ℕ) (z : Fin 2 × (Fin n → Cell × Fin 2)) :
    φ x * (conj (E.levelColumnFun h x (k, z)) * E.levelColumnFun h' x (k, z)) =
      ((E.weight k * (NN : ℕ) : ℝ) : ℂ) *
        (φ x * (conj (h k (tagJoin hN ((x, z.1), z.2))) * h' k (tagJoin hN ((x, z.1), z.2)))) := by
  simp only [levelColumnFun, map_mul, Complex.conj_ofReal]
  have hw : ((Real.sqrt (E.weight k * (NN : ℕ)) : ℝ) : ℂ) * (Real.sqrt (E.weight k * (NN : ℕ)) : ℝ) =
      ((E.weight k * (NN : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (E.weight_nonneg _) (Nat.cast_nonneg _))]
  rw [← hw]
  ring

/-- **Weighted column pairing.** A bounded weight of the tag position against the pointwise
inner product of two level columns is the weighted sum over levels of the same weight against
the `N`-electron products, read at the tagged electron. -/
theorem integral_mul_inner_levelColumn (h h' : ℕ → SpaceSpinL2 S NN) {φ : Cell → ℂ}
    (hφ : Measurable φ) {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C) :
    ∫ x, φ x * inner ℂ (E.levelColumn h x) (E.levelColumn h' x) ∂cellMeasure S =
      ∑' k, ((E.weight k * (NN : ℕ) : ℝ) : ℂ) *
        ∫ c, φ (c (tagIndex hN)).1 * (conj (h k c) * h' k c) ∂fermionConfigMeasure S NN := by
  rw [levelColumn, levelColumn, integral_mul_inner_curryL2 (E.levelColumnFun_stronglyMeasurable h)
    (E.levelColumnFun_stronglyMeasurable h') (E.levelColumnFun_lintegral_lt_top h)
    (E.levelColumnFun_lintegral_lt_top h') hφ hb]
  have h2 : MemLp (Function.uncurry (E.levelColumnFun h)) 2 ((cellMeasure S).prod (columnMeasure S n)) :=
    (memLp_two_iff_lintegral (E.levelColumnFun_stronglyMeasurable h).aestronglyMeasurable).2
      (E.levelColumnFun_lintegral_lt_top h)
  have h2' : MemLp (Function.uncurry (E.levelColumnFun h')) 2 ((cellMeasure S).prod (columnMeasure S n)) :=
    (memLp_two_iff_lintegral (E.levelColumnFun_stronglyMeasurable h').aestronglyMeasurable).2
      (E.levelColumnFun_lintegral_lt_top h')
  have hG : Integrable (fun p : Cell × ColumnIndex n => φ p.1 *
      (conj (E.levelColumnFun h p.1 p.2) * E.levelColumnFun h' p.1 p.2))
      ((cellMeasure S).prod (columnMeasure S n)) :=
    (h2.star.integrable_mul h2').bdd_mul (hφ.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hb p.1)
  rw [integral_prod_symm _ hG]
  have hG2 := hG.integral_prod_right
  rw [columnMeasure, integral_prod _ hG2, integral_countable hG2.integral_prod_left]
  refine tsum_congr fun k => ?_
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hk := (integrable_tagSlices hN (h k) (h' k) hφ hb).const_mul
    ((E.weight k * (NN : ℕ) : ℝ) : ℂ)
  simp_rw [← levelColumnFun_pair] at hk
  rw [← integral_prod_symm _ hk, ← integral_tagSlices hN, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact E.levelColumnFun_pair h h' φ p.1 k p.2

/-! ## The Rellich densities and the distributional identity `Δn = 2T + 4S` -/

/-- The column density `n(x) = ‖F x‖²`. -/
def rellichDensity (x : Cell) : ℝ := ‖E.column x‖ ^ 2

/-- The tag kinetic density `T(x) = ∑ₐ ‖∂ₐ F x‖²`. -/
def rellichKinetic (x : Cell) : ℝ := ∑ a : Fin 3, ‖E.columnGrad a x‖ ^ 2

/-- The density `S(x) = Re ⟪F x, (K + V_x - E₀) F x⟫`: the kinetic energy of the spectators plus the
Coulomb energy with the tag at `x`, minus the ground energy. -/
def rellichStress (x : Cell) : ℝ :=
  (inner ℂ (E.column x) (E.restKinColumn x + E.potentialColumn x)).re -
    E.groundEnergy * ‖E.column x‖ ^ 2

private theorem re_inner_self' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : (inner ℂ v v).re = ‖v‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- By the column graph equation, `S = -Re ⟪F, -½Δ_x F⟫` almost everywhere. -/
theorem rellichStress_ae :
    ∀ᵐ x ∂cellMeasure S, E.rellichStress x = -(inner ℂ (E.column x) (E.tagKinColumn x)).re := by
  filter_upwards [E.column_graph] with x hx
  have hRP : E.restKinColumn x + E.potentialColumn x =
      (E.groundEnergy : ℂ) • E.column x - E.tagKinColumn x := by
    rw [← hx]; abel
  rw [rellichStress, hRP, inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.re_ofReal_mul, re_inner_self']
  ring

theorem integrable_inner_of_memLp {μ : Measure Cell} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : Cell → H} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => inner ℂ (u x) (v x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
  rw [h1, h2]

private theorem integrable_mul_inner {μ : Measure Cell} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : Cell → H} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) {φ : Cell → ℂ}
    (hφ : Measurable φ) {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun x => φ x * inner ℂ (u x) (v x)) μ :=
  (integrable_inner_of_memLp hu hv).bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hb)

theorem tagKinColumn_memLp : MemLp E.tagKinColumn 2 (cellMeasure S) := E.levelColumn_memLp _

theorem integrable_rellichDensity : Integrable E.rellichDensity (cellMeasure S) := by
  refine (integrable_inner_of_memLp E.column_memLp E.column_memLp).re.congr
    (ae_of_all _ fun x => ?_)
  simp only [rellichDensity, inner_self_eq_norm_sq]

theorem integrable_rellichKinetic : Integrable E.rellichKinetic (cellMeasure S) := by
  refine (integrable_finsetSum Finset.univ fun a _ =>
    (integrable_inner_of_memLp (E.columnGrad_memLp a) (E.columnGrad_memLp a)).re).congr
    (ae_of_all _ fun x => ?_)
  simp only [rellichKinetic, inner_self_eq_norm_sq]

theorem integrable_rellichStress : Integrable E.rellichStress (cellMeasure S) := by
  refine (integrable_inner_of_memLp E.column_memLp E.tagKinColumn_memLp).re.neg.congr ?_
  filter_upwards [E.rellichStress_ae] with x hx
  rw [hx]
  rfl

private theorem summable_weighted (g : ℕ → ℂ) :
    Summable fun k => ((E.weight k * (NN : ℕ) : ℝ) : ℂ) * g k := by
  refine summable_of_ne_finset_zero (s := E.weight_support_finite.toFinset) fun k hk => ?_
  have hw : E.weight k = 0 := by simpa using hk
  simp [hw]

private theorem mFourier_norm_le (m : Fin 3 → ℤ) (x : Cell) : ‖UnitAddTorus.mFourier m x‖ ≤ 1 :=
  ((UnitAddTorus.mFourier m).norm_coe_le_norm x).trans (le_of_eq UnitAddTorus.mFourier_norm)

private theorem mFourier_measurable (m : Fin 3 → ℤ) :
    Measurable fun x : Cell => UnitAddTorus.mFourier m x :=
  (UnitAddTorus.mFourier m).continuous.measurable

/-- A Fourier mode of the tag position against two level columns is the weighted sum of the
tagged cross coefficients `tagCross`. -/
theorem integral_mode_levelColumn (m : Fin 3 → ℤ) (h h' : ℕ → SpaceSpinL2 S NN) :
    ∫ x, UnitAddTorus.mFourier m x * inner ℂ (E.levelColumn h x) (E.levelColumn h' x)
        ∂cellMeasure S =
      ∑' k, ((E.weight k * (NN : ℕ) : ℝ) : ℂ) * tagCross S (tagIndex hN) m (h k) (h' k) := by
  rw [E.integral_mul_inner_levelColumn h h' (mFourier_measurable m) (mFourier_norm_le m)]
  simp_rw [tagCross_integral]
  rfl

theorem integrable_mode_levelColumn (m : Fin 3 → ℤ) (h h' : ℕ → SpaceSpinL2 S NN) :
    Integrable (fun x => UnitAddTorus.mFourier m x *
      inner ℂ (E.levelColumn h x) (E.levelColumn h' x)) (cellMeasure S) :=
  integrable_mul_inner (E.levelColumn_memLp h) (E.levelColumn_memLp h') (mFourier_measurable m)
    (mFourier_norm_le m)

private theorem rellich_pointwise {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F K : H) (G : Fin 3 → H) :
    (((∑ a, ‖G a‖ ^ 2) + 2 * -(inner ℂ F K).re : ℝ) : ℂ) =
      (∑ a, inner ℂ (G a) (G a)) - inner ℂ F K - inner ℂ K F := by
  have hc : inner ℂ K F = conj (inner ℂ F K) := (inner_conj_symm K F).symm
  rw [hc]
  simp_rw [inner_self_eq_norm_sq_to_K]
  apply Complex.ext <;> simp [← Complex.ofReal_pow, -inner_conj_symm, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **Fourier form of the Rellich identity.** For every Fourier mode `m` of the tag position,
`∫ e_m (T + 2S) = -kin(m) ∫ e_m n` on the supercell: `T + 2S = ½ Δ n` in the sense of
periodic distributions. -/
theorem rellich_mode (m : Fin 3 → ℤ) :
    ∫ x, UnitAddTorus.mFourier m x * ((E.rellichKinetic x + 2 * E.rellichStress x : ℝ) : ℂ)
        ∂cellMeasure S =
      -((Λ.supercell l hl).kin 0 m : ℂ) *
        ∫ x, UnitAddTorus.mFourier m x * (E.rellichDensity x : ℂ) ∂cellMeasure S := by
  set D : Fin 3 → ℕ → SpaceSpinL2 S NN :=
    fun a k => hardySectorGradient S (E.cell.ψ k) (tagIndex hN) a with hD
  set K : ℕ → SpaceSpinL2 S NN := fun k => tagKinOp S (tagIndex hN) (E.cell.ψ k) with hK
  have hgrad (a : Fin 3) : E.columnGrad a = E.levelColumn (D a) := rfl
  have hkin : E.tagKinColumn = E.levelColumn K := rfl
  have hcol : E.column = E.levelColumn E.cell.ψ := rfl
  have hpt : ∀ᵐ x ∂cellMeasure S,
      UnitAddTorus.mFourier m x * ((E.rellichKinetic x + 2 * E.rellichStress x : ℝ) : ℂ) =
        (∑ a : Fin 3, UnitAddTorus.mFourier m x *
            inner ℂ (E.columnGrad a x) (E.columnGrad a x)) -
          UnitAddTorus.mFourier m x * inner ℂ (E.column x) (E.tagKinColumn x) -
          UnitAddTorus.mFourier m x * inner ℂ (E.tagKinColumn x) (E.column x) := by
    filter_upwards [E.rellichStress_ae] with x hx
    rw [hx, rellichKinetic, rellich_pointwise, mul_sub, mul_sub, Finset.mul_sum]
  rw [integral_congr_ae hpt]
  simp_rw [hgrad, hkin, hcol]
  have hI (h h' : ℕ → SpaceSpinL2 S NN) := E.integrable_mode_levelColumn m h h'
  have i1 : Integrable (fun x => ∑ a : Fin 3, UnitAddTorus.mFourier m x *
      inner ℂ (E.levelColumn (D a) x) (E.levelColumn (D a) x)) (cellMeasure S) :=
    integrable_finsetSum _ fun a _ => hI (D a) (D a)
  have i12 : Integrable (fun x => (∑ a : Fin 3, UnitAddTorus.mFourier m x *
      inner ℂ (E.levelColumn (D a) x) (E.levelColumn (D a) x)) -
        UnitAddTorus.mFourier m x * inner ℂ (E.levelColumn E.cell.ψ x) (E.levelColumn K x))
      (cellMeasure S) := i1.sub (hI _ _)
  rw [integral_sub i12 (hI _ _), integral_sub i1 (hI _ _),
    integral_finsetSum _ fun a _ => hI (D a) (D a)]
  have hden : ∀ x, UnitAddTorus.mFourier m x * (E.rellichDensity x : ℂ) =
      UnitAddTorus.mFourier m x * inner ℂ (E.levelColumn E.cell.ψ x) (E.levelColumn E.cell.ψ x) := by
    intro x
    rw [← hcol, rellichDensity, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp_rw [hden, E.integral_mode_levelColumn m]
  have hsA (a : Fin 3) := E.summable_weighted fun k => tagCross S (tagIndex hN) m (D a k) (D a k)
  rw [← Summable.tsum_finsetSum fun a _ => hsA a,
    ← (summable_sum fun a _ => hsA a).tsum_sub (E.summable_weighted _),
    ← ((summable_sum fun a _ => hsA a).sub (E.summable_weighted _)).tsum_sub
      (E.summable_weighted _), ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← Finset.mul_sum, ← mul_sub, ← mul_sub, tag_rellich_mode S (tagIndex hN) m (E.cell.graph k)]
  ring

private theorem kin_neg (L : Lattice) (m : Fin 3 → ℤ) : L.kin 0 (-m) = L.kin 0 m := by
  have hp : L.momentum 0 (-m) = -L.momentum 0 m := by
    funext i
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  simp only [Lattice.kin, hp, Pi.neg_apply, neg_sq]

private theorem cellMeasure_ne_zero : ENNReal.ofReal (Λ.supercell l hl).vol ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.2 (vol_pos _)

private theorem integrable_μcell {f : Cell → ℝ} (hf : Integrable f (cellMeasure S)) :
    Integrable f μcell := by
  rw [cellMeasure, integrable_smul_measure cellMeasure_ne_zero ENNReal.ofReal_ne_top] at hf
  exact hf

/-- **Rellich identity on the supercell (distributional form).** The column density
`n = ‖F‖²` of a ground state has the periodic Laplacian `2T + 4S`:
`Δn = 2 ‖∇ₓF‖² + 4 Re ⟪F, (K_spec + V_x - E₀) F⟫` in the sense of Fourier coefficients
(`IsLaplacian`). This is the identity `½Δn = T + 2S`. -/
theorem rellich_isLaplacian :
    IsLaplacian (Λ.supercell l hl) E.rellichDensity
      (fun x => 2 * E.rellichKinetic x + 4 * E.rellichStress x) := by
  refine ⟨integrable_μcell E.integrable_rellichDensity,
    integrable_μcell ((E.integrable_rellichKinetic.const_mul 2).add
      (E.integrable_rellichStress.const_mul 4)), fun m => ?_⟩
  have h := E.rellich_mode (-m)
  rw [kin_neg, cellMeasure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (vol_pos _).le] at h
  have hv : ((Λ.supercell l hl).vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vol_pos _).ne'
  simp only [Complex.real_smul] at h
  have h' : ∫ x, UnitAddTorus.mFourier (-m) x *
      ((E.rellichKinetic x + 2 * E.rellichStress x : ℝ) : ℂ) ∂μcell =
      -((Λ.supercell l hl).kin 0 m : ℂ) *
        ∫ x, UnitAddTorus.mFourier (-m) x * (E.rellichDensity x : ℂ) ∂μcell := by
    apply mul_left_cancel₀ hv
    rw [h]
    ring
  simp only [coeff, Lattice.lapSymbol]
  have e2 : ∀ x, UnitAddTorus.mFourier (-m) x *
      ((2 * E.rellichKinetic x + 4 * E.rellichStress x : ℝ) : ℂ) =
      2 * (UnitAddTorus.mFourier (-m) x * ((E.rellichKinetic x + 2 * E.rellichStress x : ℝ) : ℂ)) := by
    intro x
    push_cast
    ring
  simp_rw [e2]
  rw [integral_const_mul, h']
  push_cast
  ring

/-! ## The current density and the identity `∂ₐ n = 2 Re ⟪F, ∂ₐ F⟫` -/

/-- The current density `jₐ(x) = 2 Re ⟪F x, ∂ₐ F x⟫`. -/
def rellichCurrent (a : Fin 3) (x : Cell) : ℝ := 2 * (inner ℂ (E.column x) (E.columnGrad a x)).re

theorem integrable_rellichCurrent (a : Fin 3) :
    Integrable (E.rellichCurrent a) (cellMeasure S) :=
  ((integrable_inner_of_memLp E.column_memLp (E.columnGrad_memLp a)).re.const_mul 2).congr
    (ae_of_all _ fun _ => rfl)

/-- The Fourier form of `∂ₐ n = jₐ`, integrated against one mode. -/
theorem current_mode (a : Fin 3) (m : Fin 3 → ℤ) :
    ∫ x, UnitAddTorus.mFourier m x * (E.rellichCurrent a x : ℂ) ∂cellMeasure S =
      -(I * ((Λ.supercell l hl).momentum 0 m a : ℂ)) *
        ∫ x, UnitAddTorus.mFourier m x * (E.rellichDensity x : ℂ) ∂cellMeasure S := by
  set D : ℕ → SpaceSpinL2 S NN := fun k => hardySectorGradient S (E.cell.ψ k) (tagIndex hN) a
  have hgrad : E.columnGrad a = E.levelColumn D := rfl
  have hcol : E.column = E.levelColumn E.cell.ψ := rfl
  have hpt : ∀ x, UnitAddTorus.mFourier m x * (E.rellichCurrent a x : ℂ) =
      UnitAddTorus.mFourier m x * inner ℂ (E.column x) (E.columnGrad a x) +
        UnitAddTorus.mFourier m x * inner ℂ (E.columnGrad a x) (E.column x) := by
    intro x
    have hz : ∀ z : ℂ, ((2 * z.re : ℝ) : ℂ) = z + conj z := fun z => by
      rw [Complex.add_conj]
    rw [← mul_add, rellichCurrent, hz, inner_conj_symm]
  simp_rw [hpt, hgrad, hcol]
  have hI (h h' : ℕ → SpaceSpinL2 S NN) := E.integrable_mode_levelColumn m h h'
  rw [integral_add (hI _ _) (hI _ _)]
  have hden : ∀ x, UnitAddTorus.mFourier m x * (E.rellichDensity x : ℂ) =
      UnitAddTorus.mFourier m x * inner ℂ (E.levelColumn E.cell.ψ x) (E.levelColumn E.cell.ψ x) := by
    intro x
    rw [← hcol, rellichDensity, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp_rw [hden, E.integral_mode_levelColumn m]
  rw [← (E.summable_weighted _).tsum_add (E.summable_weighted _), ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← mul_add, tag_current_mode S (tagIndex hN) m a (E.cell.graph k).memH1]
  ring

/-- **Current identity on the supercell.** `∂ₐ n = jₐ = 2 Re ⟪F, ∂ₐ F⟫` in the sense of
Fourier coefficients: `ĵₐ(m) = i pₐ(m) n̂(m)`. -/
theorem current_coeff (a : Fin 3) (m : Fin 3 → ℤ) :
    coeff (fun θ => (E.rellichCurrent a θ : ℂ)) m =
      (I * ((Λ.supercell l hl).momentum 0 m a : ℂ)) * coeff (fun θ => (E.rellichDensity θ : ℂ)) m := by
  have h := E.current_mode a (-m)
  rw [cellMeasure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (vol_pos _).le] at h
  have hv : ((Λ.supercell l hl).vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (vol_pos _).ne'
  simp only [Complex.real_smul] at h
  have hp : (Λ.supercell l hl).momentum 0 (-m) a = -(Λ.supercell l hl).momentum 0 m a := by
    simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  rw [hp] at h
  simp only [coeff]
  apply mul_left_cancel₀ hv
  rw [h]
  push_cast
  ring

theorem integrable_rellichCurrent_μcell (a : Fin 3) : Integrable (E.rellichCurrent a) μcell :=
  integrable_μcell (E.integrable_rellichCurrent a)

theorem integrable_rellichKinetic_μcell : Integrable E.rellichKinetic μcell :=
  integrable_μcell E.integrable_rellichKinetic

theorem integrable_rellichStress_μcell : Integrable E.rellichStress μcell :=
  integrable_μcell E.integrable_rellichStress

end Columns

end GroundCell

end ThermalCrystals.Ground
