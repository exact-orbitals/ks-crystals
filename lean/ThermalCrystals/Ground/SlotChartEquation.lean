import ThermalCrystals.Ground.SlotHarmonicBase
import ThermalCrystals.Ground.ColumnChartKernel
import ThermalCrystals.Ground.ColumnChartGradient

/-!
# the shifted form on the column and the weak tagged equation

* `shiftedForm_column` (B1): for almost every physical point `y`, the shifted form
  `W^K_y[v]` evaluated at the column `v = F(y)` at its own tag point is the shifted stress
  `shiftedStress c a K y`, for every centre `c` and all `a`, `K`.
* `chart_weak_equation` (B2): for a smooth compactly supported complex test `φ` with
  `tsupport φ ⊆ B_ρ(0)` and `B_ρ(c)` inside one fundamental chart of the supercell,
  `x ↦ φ x • (K_spec + V - E₀) F(c + x)` is Bochner integrable and
  `∫ Δφ(x) • F(c + x) dx = 2 • ∫ φ(x) • (K_spec + V - E₀) F(c + x) dx`
  in the column space. This is the weak form of the tagged equation `ΔF = 2 · stressColumn`.

Route of B2. Each entry of the column is `√(w_k N) ψ_k` read on a tagged slice. On almost every
frozen configuration of the spectators and the tag spin, the chart-localized slice of an `H¹`
vector has the product-rule weak gradient (`SharedWard.chart_column_H1`). It is applied to `ψ_k`
(which is `H²`) and to its three Fourier gradients (which are `H¹`), with a cutoff `χ` equal to
`1` on the support of the test; the two weak derivatives give
`∫ Δφ ψ_k = ∫ φ ∑ₐ ∂ₐ∂ₐ ψ_k` on the slice, and `∑ₐ ∂ₐ∂ₐ ψ_k = -2 tagKinOp ψ_k` by Fourier
coefficients. Fubini over the column index turns the entry identities into
`∫ Δφ • F = -2 • ∫ φ • tagKinColumn` in the column space, and the column graph equation
(`GroundCell.column_graph`) replaces `-tagKinColumn` by `stressColumn` almost everywhere.
A complex test is split into real and imaginary parts, the cutoff comes from the smooth Urysohn
lemma, and the substitution `y = c + x` moves the ball `B_ρ(c)` to `B_ρ(0)`.

The first-order slice and its square-integrability bounds come from
`ColumnChart.entry_H1`. The second-order argument starts from these data.
-/

noncomputable section

open MeasureTheory Set Metric Function Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic SharedWard

variable {Λ : Lattice}

/-! ## B1: the shifted form on the column at its own point -/

/-- **On the column at its own point the shifted form is the shifted stress** (B1). For almost
every physical point `y`, for every centre `c` and all `a`, `K`,
`W^K_y[F(y)] = shiftedStress c a K y`. The spectator form of the column at its own tag point is
the stress density (`GroundCell.spectatorForm_column`), almost everywhere on the cell; the
projection to the cell carries null sets to null sets. -/
theorem shiftedForm_column {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) :
    ∀ᵐ y : Phys, ∀ (c : Phys) (a K : ℝ),
      E.shiftedForm c a K y (E.column (greenProjection (Λ.supercell l hl) y)) =
        E.shiftedStress c a K y := by
  filter_upwards [ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl)
    E.spectatorForm_column] with y hy
  intro c a K
  rw [GroundCell.shiftedForm_column_count, hy]
  rfl

/-! ## The second-order step on one slice -/

/-- A continuous compactly supported real weight against a square-integrable function. -/
private theorem slotEq_integrable_mul {F : Phys → ℂ} (hF : MemLp F 2 volume) {t : Phys → ℝ}
    (ht : Continuous t) (htc : HasCompactSupport t) :
    Integrable (fun y => (t y : ℂ) * F y) volume := by
  simpa only [Complex.real_smul] using
    (hF.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport ht htc

/-- The Laplacian as the sum of the second coordinate derivatives. -/
private theorem slotEq_laplacian_eq_sum {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (y : Phys) :
    (Δ φ) y = ∑ a : Fin 3, fderiv ℝ (fun x => fderiv ℝ φ x (EuclideanSpace.single a 1)) y
      (EuclideanSpace.single a 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hd y) (differentiableAt_const _)]
  simp

private theorem slotEq_sum_single (a : Fin 3) (X : Fin 3 → ℂ) :
    ∑ b, (((EuclideanSpace.single a (1 : ℝ) : Phys) b : ℝ) : ℂ) * X b = X a := by
  simp [apply_ite Complex.ofReal, ite_mul]

/-- Where the cutoff takes its maximal value `1`, its gradient vanishes. -/
private theorem slotEq_gradient_eq_zero {χ : Phys → ℝ} (hχ1 : ∀ y, χ y ≤ 1) {y : Phys}
    (hy : χ y = 1) : gradient χ y = 0 := by
  have hmax : IsLocalMax χ y := Filter.Eventually.of_forall fun x => by
    rw [hy]
    exact hχ1 x
  simp [gradient, hmax.fderiv_eq_zero]

/-- On the support of a weight living where the cutoff is `1`, the cutoff can be removed. -/
private theorem slotEq_cut {θ : Phys → ℝ} {K : Set Phys} (hθ : tsupport θ ⊆ K) {χ : Phys → ℝ}
    (hone : ∀ y ∈ K, χ y = 1) (y : Phys) (X : ℂ) :
    (θ y : ℂ) * ((χ y : ℂ) * X) = (θ y : ℂ) * X := by
  by_cases h : θ y = 0
  · simp [h]
  · rw [hone y (hθ (subset_tsupport _ h)), Complex.ofReal_one, one_mul]

/-- On the support of a weight living where the cutoff is `1`, the product-rule gradient of the
cutoff slice is the gradient of the slice. -/
private theorem slotEq_cut_grad {θ : Phys → ℝ} {K : Set Phys} (hθ : tsupport θ ⊆ K)
    {χ : Phys → ℝ} (hχ1 : ∀ y, χ y ≤ 1) (hone : ∀ y ∈ K, χ y = 1) (y : Phys) (a : Fin 3)
    (X Y : ℂ) :
    (θ y : ℂ) * ((gradient χ y a : ℂ) * X + (χ y : ℂ) * Y) = (θ y : ℂ) * Y := by
  by_cases h : θ y = 0
  · simp [h]
  · have h1 := hone y (hθ (subset_tsupport _ h))
    rw [slotEq_gradient_eq_zero hχ1 h1, h1]
    simp

/-- **Second-order step.** If `χ f` has the product-rule weak gradient with components `g a`, and
each `χ (g a)` has the product-rule weak gradient with components `h a b`, then for a real test
`φ` supported where `χ = 1` (and `χ ≤ 1`), `∫ Δφ f = ∫ φ ∑ₐ h a a`. -/
private theorem slotEq_second_order {χ φ : Phys → ℝ} (hχ1 : ∀ y, χ y ≤ 1)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hone : ∀ y ∈ tsupport φ, χ y = 1)
    (f : Phys → ℂ) (g : Fin 3 → Phys → ℂ) (h : Fin 3 → Fin 3 → Phys → ℂ)
    (hf : MemLp (fun y => (χ y : ℂ) * f y) 2 volume)
    (hgh : ∀ a b, MemLp (fun y => (gradient χ y b : ℂ) * g a y + (χ y : ℂ) * h a b y) 2 volume)
    (wf : ∀ θ : Phys → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ w : Phys,
        ∫ y, (fderiv ℝ θ y w : ℂ) * ((χ y : ℂ) * f y) =
          -∫ y, (θ y : ℂ) * ∑ a, (w a : ℂ) * ((gradient χ y a : ℂ) * f y + (χ y : ℂ) * g a y))
    (wg : ∀ a, ∀ θ : Phys → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∀ w : Phys,
        ∫ y, (fderiv ℝ θ y w : ℂ) * ((χ y : ℂ) * g a y) =
          -∫ y, (θ y : ℂ) * ∑ b, (w b : ℂ) *
            ((gradient χ y b : ℂ) * g a y + (χ y : ℂ) * h a b y)) :
    ∫ y, ((Δ φ) y : ℂ) * f y = ∫ y, (φ y : ℂ) * ∑ a, h a a y := by
  set e : Fin 3 → Phys := fun a => EuclideanSpace.single a (1 : ℝ) with he
  set θ : Fin 3 → Phys → ℝ := fun a y => fderiv ℝ φ y (e a) with hθdef
  have hθs (a : Fin 3) : ContDiff ℝ ∞ (θ a) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hθc (a : Fin 3) : HasCompactSupport (θ a) := hφc.fderiv_apply ℝ (e a)
  have hθsupp (a : Fin 3) : tsupport (θ a) ⊆ tsupport φ :=
    (tsupport_comp_subset (g := fun L : Phys →L[ℝ] ℝ => L (e a)) (by simp) (fderiv ℝ φ)).trans
      (tsupport_fderiv_subset ℝ)
  set D : Fin 3 → Phys → ℝ := fun a y => fderiv ℝ (θ a) y (e a) with hDdef
  have hDcont (a : Fin 3) : Continuous (D a) :=
    (ContinuousLinearMap.apply ℝ ℝ (e a)).continuous.comp
      ((hθs a).continuous_fderiv (by simp))
  have hDc (a : Fin 3) : HasCompactSupport (D a) := (hθc a).fderiv_apply ℝ (e a)
  have hDsupp (a : Fin 3) : tsupport (D a) ⊆ tsupport φ :=
    ((tsupport_comp_subset (g := fun L : Phys →L[ℝ] ℝ => L (e a)) (by simp)
      (fderiv ℝ (θ a))).trans (tsupport_fderiv_subset ℝ)).trans (hθsupp a)
  have hDf (a : Fin 3) (y : Phys) : (D a y : ℂ) * f y = (D a y : ℂ) * ((χ y : ℂ) * f y) :=
    (slotEq_cut (hDsupp a) hone y (f y)).symm
  have hIf (a : Fin 3) : Integrable (fun y => (D a y : ℂ) * f y) volume := by
    simp_rw [hDf a]
    exact slotEq_integrable_mul hf (hDcont a) (hDc a)
  have hIg (a : Fin 3) : Integrable (fun y => (φ y : ℂ) *
      ((gradient χ y a : ℂ) * g a y + (χ y : ℂ) * h a a y)) volume :=
    slotEq_integrable_mul (hgh a a) hφ.continuous hφc
  have hstep (a : Fin 3) : ∫ y, (D a y : ℂ) * f y =
      ∫ y, (φ y : ℂ) * ((gradient χ y a : ℂ) * g a y + (χ y : ℂ) * h a a y) := by
    have h1 : ∫ y, (D a y : ℂ) * f y =
        -∫ y, (θ a y : ℂ) * ((χ y : ℂ) * g a y) := by
      simp_rw [hDf a]
      rw [wf (θ a) (hθs a) (hθc a) (e a)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change (θ a y : ℂ) * ∑ b, (((EuclideanSpace.single a (1 : ℝ) : Phys) b : ℝ) : ℂ) *
        ((gradient χ y b : ℂ) * f y + (χ y : ℂ) * g b y) = _
      rw [slotEq_sum_single a (fun b => (gradient χ y b : ℂ) * f y + (χ y : ℂ) * g b y),
        slotEq_cut_grad (hθsupp a) hχ1 hone y a]
      exact (slotEq_cut (hθsupp a) hone y (g a y)).symm
    rw [h1]
    change -∫ y, (fderiv ℝ φ y (e a) : ℂ) * ((χ y : ℂ) * g a y) = _
    rw [wg a φ hφ hφc (e a), neg_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (φ y : ℂ) * ∑ b, (((EuclideanSpace.single a (1 : ℝ) : Phys) b : ℝ) : ℂ) *
      ((gradient χ y b : ℂ) * g a y + (χ y : ℂ) * h a b y) = _
    rw [slotEq_sum_single a (fun b => (gradient χ y b : ℂ) * g a y + (χ y : ℂ) * h a b y)]
  have hlap : ∀ y, ((Δ φ) y : ℂ) * f y = ∑ a, (D a y : ℂ) * f y := by
    intro y
    rw [slotEq_laplacian_eq_sum hφ y, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hlap]
  rw [integral_finsetSum _ fun a _ => hIf a]
  simp_rw [hstep]
  rw [← integral_finsetSum _ fun a _ => hIg a]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change ∑ a, (φ y : ℂ) * ((gradient χ y a : ℂ) * g a y + (χ y : ℂ) * h a a y) =
    (φ y : ℂ) * ∑ a, h a a y
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ =>
    slotEq_cut_grad (subset_refl _) hχ1 hone y a (g a y) (h a a y)

/-! ## The Fourier identity `∑ₐ ∂ₐ∂ₐ = -2 · tagKinOp` and the slice transfer -/

/-- The Fourier gradient of an `H²` vector is `H¹`. -/
private theorem slotEq_memH1_gradient {N : ℕ} (S : Lattice) {f : SpaceSpinL2 S N}
    (hf : sectorMemH2 S f) (i : Fin N) (a : Fin 3) :
    sectorMemH1 S (hardySectorGradient S f i a) := by
  intro s
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hf s)
  · have := sectorSymbol_nonneg S n
    positivity
  · rw [sectorCoeff_hardySectorGradient S f hf.memH1 i a s n, norm_mul, mul_pow]
    have h1 := sectorGradFactor_normSq_le S i a n
    have h0 := sectorSymbol_nonneg S n
    calc (1 + 2 * sectorSymbol S n) *
          (‖sectorGradFactor S i a n‖ ^ 2 * ‖sectorCoeff S f s n‖ ^ 2)
        ≤ (1 + 2 * sectorSymbol S n) *
          ((1 + 2 * sectorSymbol S n) * ‖sectorCoeff S f s n‖ ^ 2) := by gcongr
      _ = (1 + 2 * sectorSymbol S n) ^ 2 * ‖sectorCoeff S f s n‖ ^ 2 := by ring

/-- `∑ₐ ∂ₐ∂ₐ f = -2 · tagKinOp f` in the tagged slot, for `f` in `H²`: both sides have the Fourier
coefficients `-|p(n_i)|² f̂(n)`. -/
private theorem slotEq_sum_gradient_gradient {N : ℕ} (S : Lattice) {f : SpaceSpinL2 S N}
    (hf : sectorMemH2 S f) (i : Fin N) :
    ∑ a : Fin 3, hardySectorGradient S (hardySectorGradient S f i a) i a =
      (-2 : ℂ) • tagKinOp S i f := by
  apply sector_ext_coeff
  intro s n
  have hsum (X : Fin 3 → SpaceSpinL2 S N) :
      sectorCoeff S (∑ a, X a) s n = ∑ a, sectorCoeff S (X a) s n := by
    simp [sectorCoeff, inner_sum]
  have hsmul (g : SpaceSpinL2 S N) :
      sectorCoeff S ((-2 : ℂ) • g) s n = -2 * sectorCoeff S g s n := by
    simp [sectorCoeff, inner_smul_right]
  rw [hsum, hsmul, sectorCoeff_tagKinOp S i hf s n]
  simp_rw [sectorCoeff_hardySectorGradient S _ (slotEq_memH1_gradient S hf i _) i _ s n,
    sectorCoeff_hardySectorGradient S f hf.memH1 i _ s n]
  simp only [sectorGradFactor, Lattice.kin, Fin.sum_univ_three]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- A property of almost every `N`-electron configuration holds, for almost every frozen
configuration of the tag spin and the spectators, at almost every tag position in a fundamental
chart. -/
private theorem slotEq_ae_slice {S : Lattice} {N n : ℕ} (hN : N = n + 1) (b : Fin 3 → ℝ)
    {P : SectorConfig N → Prop} (h : ∀ᵐ c ∂fermionConfigMeasure S N, P c) :
    ∀ᵐ z ∂SharedWard.frozenMeasure S n, ∀ᵐ y ∂(volume : Measure Phys),
      y ∈ hardyChartRegion S b → P (tagJoin hN ((S.lift id y, z.1), z.2)) := by
  subst N
  have h1 := (chartTag_preserving S b (0 : Fin (n + 1))).quasiMeasurePreserving.ae h
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2] with z hz
  rw [ae_restrict_iff' (ColumnChart.region_measurable S b)] at hz
  filter_upwards [hz] with y hy hyD
  have h3 := hy hyD
  simpa only [ColumnChart.chartTag_zero_tagJoin rfl, Fin.cast_refl, id_eq] using h3

/-- **Weak Laplacian on one slice.** For `ψ` in `H²`, a chart cutoff `χ ≤ 1` and a real test `φ`
supported where `χ = 1`, on almost every frozen configuration
`∫ Δφ(y) ψ(tag at y) dy = -2 ∫ φ(y) (tagKinOp ψ)(tag at y) dy`. -/
private theorem slotEq_slice_laplacian {S : Lattice} {N n : ℕ} (hN : N = n + 1)
    (b : Fin 3 → ℝ) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (hχ1 : ∀ y, χ y ≤ 1)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hone : ∀ y ∈ tsupport φ, χ y = 1) (ψ : SpaceSpinL2 S N) (hψ : sectorMemH2 S ψ) :
    ∀ᵐ z ∂SharedWard.frozenMeasure S n,
      ∫ y, ((Δ φ) y : ℂ) * ψ (tagJoin hN ((S.lift id y, z.1), z.2)) =
        -2 * ∫ y, (φ y : ℂ) *
          tagKinOp S (tagSlot hN) ψ (tagJoin hN ((S.lift id y, z.1), z.2)) := by
  set X : Fin 3 → SpaceSpinL2 S N := fun a => hardySectorGradient S ψ (tagSlot hN) a with hXdef
  have hX (a : Fin 3) : sectorMemH1 S (X a) := slotEq_memH1_gradient S hψ (tagSlot hN) a
  have hcfg : ∀ᵐ c ∂fermionConfigMeasure S N,
      ∑ a, hardySectorGradient S (X a) (tagSlot hN) a c = -2 * tagKinOp S (tagSlot hN) ψ c := by
    have hs := slotEq_sum_gradient_gradient S hψ (tagSlot hN)
    rw [Fin.sum_univ_three] at hs
    set Y : Fin 3 → SpaceSpinL2 S N := fun a => hardySectorGradient S (X a) (tagSlot hN) a
    have hs' : Y 0 + Y 1 + Y 2 = (-2 : ℂ) • tagKinOp S (tagSlot hN) ψ := hs
    filter_upwards [Lp.coeFn_add (Y 0 + Y 1) (Y 2), Lp.coeFn_add (Y 0) (Y 1),
      Lp.coeFn_smul (-2 : ℂ) (tagKinOp S (tagSlot hN) ψ)] with c h1 h2 h3
    calc ∑ a, Y a c = Y 0 c + Y 1 c + Y 2 c := Fin.sum_univ_three _
      _ = (Y 0 + Y 1 + Y 2 : SpaceSpinL2 S N) c := by
        rw [h1, Pi.add_apply, h2, Pi.add_apply]
      _ = ((-2 : ℂ) • tagKinOp S (tagSlot hN) ψ : SpaceSpinL2 S N) c := by rw [hs']
      _ = -2 * tagKinOp S (tagSlot hN) ψ c := by rw [h3, Pi.smul_apply, smul_eq_mul]
  have hφD : ∀ y, y ∉ hardyChartRegion S b → φ y = 0 := by
    intro y hy
    refine image_eq_zero_of_notMem_tsupport fun hyφ => hy (inside (subset_tsupport _ ?_))
    rw [Function.mem_support, hone y hyφ]
    exact one_ne_zero
  filter_upwards [ColumnChart.entry_H1 hN b χ smooth compact inside ψ hψ.memH1,
    ae_all_iff.2 fun a => ColumnChart.entry_H1 hN b χ smooth compact inside (X a) (hX a),
    slotEq_ae_slice hN b hcfg] with z h0 hg hsum
  rw [slotEq_second_order hχ1 hφ hφc hone
    (fun y => ψ (tagJoin hN ((S.lift id y, z.1), z.2)))
    (fun a y => X a (tagJoin hN ((S.lift id y, z.1), z.2)))
    (fun a b' y => hardySectorGradient S (X a) (tagSlot hN) b'
      (tagJoin hN ((S.lift id y, z.1), z.2)))
    h0.1 (fun a b' => (hg a).2.1 b') h0.2.2 (fun a => (hg a).2.2), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsum] with y hy
  by_cases hyD : y ∈ hardyChartRegion S b
  · rw [hy hyD]
    ring
  · simp [hφD y hyD]

/-! ## From the slices to the column -/

section Column

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **Weak Laplacian of the column entries.** For almost every column index `p`,
`∫ Δφ(y) F(lift y)_p dy = -2 ∫ φ(y) (-½Δ F)(lift y)_p dy`. -/
private theorem slotEq_column_entry (E : GroundCell M l hl) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) (hχ1 : ∀ y, χ y ≤ 1)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hone : ∀ y ∈ tsupport φ, χ y = 1) :
    ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) (spectators M l),
      ∫ y, ((Δ φ) y : ℂ) * E.levelColumnFun E.cell.ψ ((Λ.supercell l hl).lift id y) p =
        -2 * ∫ y, (φ y : ℂ) * E.levelColumnFun
          (fun k => tagKinOp (Λ.supercell l hl) (tagSlot (particles_succ M hl)) (E.cell.ψ k))
          ((Λ.supercell l hl).lift id y) p := by
  apply ae_columnMeasure
  intro k
  change ∀ᵐ z ∂SharedWard.frozenMeasure (Λ.supercell l hl) (spectators M l), _
  filter_upwards [slotEq_slice_laplacian (particles_succ M hl) b χ smooth compact inside hχ1
    φ hφ hφc hone (E.cell.ψ k) (E.cell.graph k)] with z hz
  have key (c : ℂ) (F : Phys → ℂ) (t : Phys → ℝ) :
      ∫ y, (t y : ℂ) * (c * F y) = c * ∫ y, (t y : ℂ) * F y := by
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  simp only [GroundCell.levelColumnFun]
  rw [key, key, hz]
  ring

/-- A chart test against a lifted square-integrable column is integrable. -/
private theorem slotEq_integrable_lift {𝕜 : Type*} [NormedRing 𝕜]
    [Module 𝕜 (ColumnSpace (Λ.supercell l hl) (spectators M l))]
    [IsBoundedSMul 𝕜 (ColumnSpace (Λ.supercell l hl) (spectators M l))]
    (b : Fin 3 → ℝ) {X : Cell → ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hX : MemLp X 2 (cellMeasure (Λ.supercell l hl)))
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    {t : Phys → 𝕜} (ht : Continuous t) (htc : HasCompactSupport t)
    (hone : ∀ y, t y ≠ 0 → χ y = 1) :
    Integrable (fun y => t y • (Λ.supercell l hl).lift X y) volume := by
  have hmem := ColumnChart.cutoff_memLp (Λ.supercell l hl) b hX χ smooth compact inside
  have hcut : (fun y => t y • (Λ.supercell l hl).lift X y) =
      fun y => t y • (χ y • (Λ.supercell l hl).lift X y) := by
    funext y
    by_cases h : t y = 0
    · simp [h]
    · rw [hone y h, one_smul]
  rw [hcut]
  exact (hmem.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport ht htc

/-- **Fubini for a chart test against a lifted level column.** The inner product of a fixed
column vector `u` with `∫ t(y) • F_h(lift y) dy` is `∫_p conj(u p) ∫ t(y) F_h(lift y)_p dy`. -/
private theorem slotEq_inner_integral_lift (E : GroundCell M l hl) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (h : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3)) {t : Phys → ℝ}
    (ht : Continuous t) (htc : HasCompactSupport t) (hone : ∀ y, t y ≠ 0 → χ y = 1)
    (u : ColumnSpace (Λ.supercell l hl) (spectators M l)) :
    ⟪u, ∫ y, t y • (Λ.supercell l hl).lift (E.levelColumn h) y⟫_ℂ =
      ∫ p, conj (u p) * (∫ y, (t y : ℂ) * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p)
        ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
  have hint : Integrable (fun y => t y • (Λ.supercell l hl).lift (E.levelColumn h) y) volume :=
    slotEq_integrable_lift b (E.levelColumn_memLp h) χ smooth compact inside ht htc hone
  rw [← integral_inner hint u]
  have hfin := E.levelColumnFun_lintegral_lt_top h
  have hjoint : MemLp (uncurry fun y p => χ y * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p)
      2 (volume.prod (columnMeasure (Λ.supercell l hl) (spectators M l))) :=
    ColumnChart.cutoff_joint_memLp (Λ.supercell l hl) b (E.levelColumnFun h)
      (E.levelColumnFun_stronglyMeasurable h)
      ((memLp_two_iff_lintegral (E.levelColumnFun_stronglyMeasurable h).aestronglyMeasurable).2
        hfin) χ smooth compact inside
  have hL := ColumnChart.integrable_test_entry t ht htc u
    (fun y p => χ y * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p) hjoint
  have hcell : ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), MemLp (E.levelColumnFun h x) 2
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    ae_memLp_slice (E.levelColumnFun_stronglyMeasurable h) hfin
  have hslice : ∀ᵐ y : Phys, MemLp (E.levelColumnFun h (greenProjection (Λ.supercell l hl) y)) 2
      (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl)
      (P := fun x => MemLp (E.levelColumnFun h x) 2
        (columnMeasure (Λ.supercell l hl) (spectators M l))) hcell
  calc ∫ y, ⟪u, t y • (Λ.supercell l hl).lift (E.levelColumn h) y⟫_ℂ
      = ∫ y, ∫ p, (t y : ℂ) * (conj (u p) *
          (χ y * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p))
            ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
        refine integral_congr_ae ?_
        filter_upwards [hslice] with y hy
        change ((innerSL ℂ u).restrictScalars ℝ)
          (t y • E.levelColumn h ((Λ.supercell l hl).lift id y)) = _
        rw [map_smul]
        change t y • ⟪u, curryL2 (columnMeasure (Λ.supercell l hl) (spectators M l))
          (E.levelColumnFun h) ((Λ.supercell l hl).lift id y)⟫_ℂ = _
        have hy' : MemLp (E.levelColumnFun h ((Λ.supercell l hl).lift id y)) 2
            (columnMeasure (Λ.supercell l hl) (spectators M l)) := hy
        rw [inner_curryL2 u hy', RCLike.real_smul_eq_coe_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        by_cases ht0 : t y = 0
        · simp [ht0]
        · change (t y : ℂ) * (conj (u p) * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p) =
            (t y : ℂ) * (conj (u p) * ((χ y : ℂ) *
              E.levelColumnFun h ((Λ.supercell l hl).lift id y) p))
          rw [hone y ht0, Complex.ofReal_one, one_mul]
    _ = ∫ p, ∫ y, (t y : ℂ) * (conj (u p) *
          (χ y * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p))
            ∂volume ∂columnMeasure (Λ.supercell l hl) (spectators M l) :=
        integral_integral_swap hL
    _ = ∫ p, conj (u p) * (∫ y, (t y : ℂ) * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p)
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        change ∫ y, (t y : ℂ) * (conj (u p) *
            (χ y * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p)) =
          conj (u p) * ∫ y, (t y : ℂ) * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        by_cases ht0 : t y = 0
        · simp [ht0]
        · change (t y : ℂ) * (conj (u p) * ((χ y : ℂ) *
              E.levelColumnFun h ((Λ.supercell l hl).lift id y) p)) =
            conj (u p) * ((t y : ℂ) * E.levelColumnFun h ((Λ.supercell l hl).lift id y) p)
          rw [hone y ht0, Complex.ofReal_one, one_mul]
          ring

end Column

/-! ## Facts about tests -/

/-- The Laplacian of a smooth compactly supported real function is continuous, compactly
supported, and vanishes off the support of the function. -/
private theorem slotEq_laplacian_test {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    Continuous (Δ φ) ∧ HasCompactSupport (Δ φ) ∧ ∀ y, (Δ φ) y ≠ 0 → y ∈ tsupport φ := by
  have hzero : ∀ y, y ∉ tsupport φ → (Δ φ) y = 0 := by
    intro y hy
    rw [(InnerProductSpace.laplacian_congr_nhds
      (notMem_tsupport_iff_eventuallyEq.1 hy)).eq_of_nhds]
    change (Δ (fun _ : Phys => (0 : ℝ))) y = 0
    simp
  refine ⟨?_, hφc.mono' fun y hy => by_contra fun h => hy (hzero y h),
    fun y hy => by_contra fun h => hy (hzero y h)⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact continuous_finsetSum _ fun a _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phys) ℝ
      ![EuclideanSpace.basisFun (Fin 3) ℝ a, EuclideanSpace.basisFun (Fin 3) ℝ a]).continuous.comp
      (hφ.continuous_iteratedFDeriv (by simp))

/-- A smooth cutoff `0 ≤ χ ≤ 1` that equals `1` on a compact set `K` and has compact support in
an open set `U ⊇ K`. -/
private theorem slotEq_exists_cutoff {K U : Set Phys} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : Phys → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ y, χ y ≤ 1) ∧ ∀ y ∈ K, χ y = 1 := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχs, hχr, hχsupp, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  refine ⟨χ, hχs, ?_, ?_, fun y => (hχr ⟨y, rfl⟩).2, fun y hy => (hχ1 y).1 hy⟩
  · rw [HasCompactSupport, tsupport, hχsupp]
    exact hVc
  · rw [tsupport, hχsupp]
    exact hVU

/-- The Laplacian commutes with translation. -/
private theorem slotEq_laplacian_comp_sub (φ : Phys → ℂ) (c y : Phys) :
    (Δ (fun x => φ (x - c))) y = (Δ φ) (y - c) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_comp_sub]

/-- The Laplacian commutes with the real part. -/
private theorem slotEq_laplacian_re {f : Phys → ℂ} (hf : ContDiff ℝ ∞ f) (y : Phys) :
    (Δ (fun x => (f x).re)) y = ((Δ f) y).re :=
  (hf.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := Complex.reCLM)

/-- The Laplacian commutes with the imaginary part. -/
private theorem slotEq_laplacian_im {f : Phys → ℂ} (hf : ContDiff ℝ ∞ f) (y : Phys) :
    (Δ (fun x => (f x).im)) y = ((Δ f) y).im :=
  (hf.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := Complex.imCLM)

/-- `(a + b i) • v = a • v + I • (b • v)` for real `a`, `b`. -/
private theorem slotEq_smul_re_im {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] (a b : ℝ) (v : V) :
    ((a : ℂ) + (b : ℂ) * Complex.I) • v = a • v + Complex.I • (b • v) := by
  have ha : (a : ℂ) • v = a • v := (RCLike.real_smul_eq_coe_smul (K := ℂ) a v).symm
  have hb : (b : ℂ) • v = b • v := (RCLike.real_smul_eq_coe_smul (K := ℂ) b v).symm
  rw [add_smul, mul_comm, mul_smul, ha, hb]

section Column

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The column `(K_spec + V - E₀) F` is `-(-½Δ F)` almost everywhere on the cell
(`GroundCell.column_graph`). -/
private theorem slotEq_stressColumn_ae (E : GroundCell M l hl) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl), E.stressColumn x = -E.tagKinColumn x := by
  filter_upwards [E.column_graph] with x hx
  have h : E.stressColumn x =
      E.restKinColumn x + E.potentialColumn x - (E.groundEnergy : ℂ) • E.column x := rfl
  rw [h, ← hx, add_assoc, sub_add_cancel_right]

/-- **Weak tagged equation for a real test.** For a real test `φ` supported where the chart
cutoff `χ ≤ 1` equals `1`, `∫ Δφ • F(lift y) dy = -2 • ∫ φ • (-½Δ F)(lift y) dy`. -/
private theorem slotEq_real_weak (E : GroundCell M l hl) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) (hχ1 : ∀ y, χ y ≤ 1)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hone : ∀ y ∈ tsupport φ, χ y = 1) :
    ∫ y, (Δ φ) y • (Λ.supercell l hl).lift E.column y =
      (-2 : ℂ) • ∫ y, φ y • (Λ.supercell l hl).lift E.tagKinColumn y := by
  obtain ⟨hΔc, hΔcs, hΔsupp⟩ := slotEq_laplacian_test hφ hφc
  apply ext_inner_left ℂ
  intro u
  rw [inner_smul_right]
  have hL := slotEq_inner_integral_lift E b χ smooth compact inside E.cell.ψ hΔc hΔcs
    (fun y hy => hone y (hΔsupp y hy)) u
  have hR := slotEq_inner_integral_lift E b χ smooth compact inside
    (fun k => tagKinOp (Λ.supercell l hl) (tagSlot (particles_succ M hl)) (E.cell.ψ k))
    hφ.continuous hφc (fun y hy => hone y (subset_tsupport _ hy)) u
  have e1 : E.column = E.levelColumn E.cell.ψ := E.column_eq_levelColumn
  have e2 : E.tagKinColumn = E.levelColumn
      (fun k => tagKinOp (Λ.supercell l hl) (tagSlot (particles_succ M hl)) (E.cell.ψ k)) := rfl
  rw [e1, e2, hL, hR, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [slotEq_column_entry E b χ smooth compact inside hχ1 φ hφ hφc hone] with p hp
  rw [hp]
  ring

/-- Translation `y = c + x` in a Bochner integral over physical space. -/
private theorem slotEq_integral_translate (c : Phys)
    (G : Phys → ColumnSpace (Λ.supercell l hl) (spectators M l)) (g : Phys → ℂ) :
    ∫ x, g x • G (c + x) = ∫ y, g (y - c) • G y := by
  rw [← integral_add_left_eq_self (fun y => g (y - c) • G y) c]
  simp only [add_sub_cancel_left]

/-- Translation `y = c + x` for the chart column. -/
private theorem slotEq_integral_chartColumn (E : GroundCell M l hl) (c : Phys) (g : Phys → ℂ) :
    ∫ x, g x • E.chartColumn c x = ∫ y, g (y - c) • (Λ.supercell l hl).lift E.column y :=
  slotEq_integral_translate c ((Λ.supercell l hl).lift E.column) g

/-- **Weak tagged equation for a complex test** supported where the chart cutoff `χ ≤ 1` equals
`1`: `∫ Δψ • F(lift y) dy = -2 • ∫ ψ • (-½Δ F)(lift y) dy`. Real and imaginary parts. -/
private theorem slotEq_complex_weak (E : GroundCell M l hl) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b) (hχ1 : ∀ y, χ y ≤ 1)
    (ψ : Phys → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hone : ∀ y ∈ tsupport ψ, χ y = 1) :
    ∫ y, (Δ ψ) y • (Λ.supercell l hl).lift E.column y =
      (-2 : ℂ) • ∫ y, ψ y • (Λ.supercell l hl).lift E.tagKinColumn y := by
  have hrs : ContDiff ℝ ∞ (fun y => (ψ y).re) := Complex.reCLM.contDiff.comp hψ
  have his : ContDiff ℝ ∞ (fun y => (ψ y).im) := Complex.imCLM.contDiff.comp hψ
  have hrc : HasCompactSupport (fun y => (ψ y).re) := hψc.comp_left Complex.zero_re
  have hic : HasCompactSupport (fun y => (ψ y).im) := hψc.comp_left Complex.zero_im
  have hrone : ∀ y ∈ tsupport (fun y => (ψ y).re), χ y = 1 := fun y hy =>
    hone y (tsupport_comp_subset (g := Complex.re) Complex.zero_re _ hy)
  have hione : ∀ y ∈ tsupport (fun y => (ψ y).im), χ y = 1 := fun y hy =>
    hone y (tsupport_comp_subset (g := Complex.im) Complex.zero_im _ hy)
  obtain ⟨hΔrc, hΔrcs, hΔrsupp⟩ := slotEq_laplacian_test hrs hrc
  obtain ⟨hΔic, hΔics, hΔisupp⟩ := slotEq_laplacian_test his hic
  have iFr : Integrable (fun y => (Δ (fun y => (ψ y).re)) y •
      (Λ.supercell l hl).lift E.column y) volume :=
    slotEq_integrable_lift b E.column_memLp χ smooth compact inside hΔrc hΔrcs
      (fun y hy => hrone y (hΔrsupp y hy))
  have iFi : Integrable (fun y => (Δ (fun y => (ψ y).im)) y •
      (Λ.supercell l hl).lift E.column y) volume :=
    slotEq_integrable_lift b E.column_memLp χ smooth compact inside hΔic hΔics
      (fun y hy => hione y (hΔisupp y hy))
  have iKr : Integrable (fun y => (ψ y).re • (Λ.supercell l hl).lift E.tagKinColumn y) volume :=
    slotEq_integrable_lift b E.tagKinColumn_memLp χ smooth compact inside hrs.continuous hrc
      (fun y hy => hrone y (subset_tsupport _ hy))
  have iKi : Integrable (fun y => (ψ y).im • (Λ.supercell l hl).lift E.tagKinColumn y) volume :=
    slotEq_integrable_lift b E.tagKinColumn_memLp χ smooth compact inside his.continuous hic
      (fun y hy => hione y (subset_tsupport _ hy))
  have wr := slotEq_real_weak E b χ smooth compact inside hχ1 _ hrs hrc hrone
  have wi := slotEq_real_weak E b χ smooth compact inside hχ1 _ his hic hione
  have hL : ∀ y, (Δ ψ) y • (Λ.supercell l hl).lift E.column y =
      (Δ (fun y => (ψ y).re)) y • (Λ.supercell l hl).lift E.column y +
        Complex.I • ((Δ (fun y => (ψ y).im)) y • (Λ.supercell l hl).lift E.column y) := by
    intro y
    rw [← slotEq_smul_re_im, slotEq_laplacian_re hψ y, slotEq_laplacian_im hψ y,
      Complex.re_add_im]
  have hR : ∀ y, ψ y • (Λ.supercell l hl).lift E.tagKinColumn y =
      (ψ y).re • (Λ.supercell l hl).lift E.tagKinColumn y +
        Complex.I • ((ψ y).im • (Λ.supercell l hl).lift E.tagKinColumn y) := by
    intro y
    rw [← slotEq_smul_re_im, Complex.re_add_im]
  have iFi' : Integrable (fun y => Complex.I • ((Δ (fun y => (ψ y).im)) y •
      (Λ.supercell l hl).lift E.column y)) volume := iFi.smul Complex.I
  have iKi' : Integrable (fun y => Complex.I • ((ψ y).im •
      (Λ.supercell l hl).lift E.tagKinColumn y)) volume := iKi.smul Complex.I
  simp_rw [hL, hR]
  rw [integral_add iFr iFi', integral_smul, wr, wi, smul_comm Complex.I,
    ← smul_add, integral_add iKr iKi', integral_smul]

/-- The stress column against a test supported where the chart cutoff is `1` is integrable, and
its integral is minus that of the tag kinetic column. -/
private theorem slotEq_stress_integral (E : GroundCell M l hl) (b : Fin 3 → ℝ)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (ψ : Phys → ℂ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hone : ∀ y, ψ y ≠ 0 → χ y = 1) :
    Integrable (fun y => ψ y • (Λ.supercell l hl).lift E.stressColumn y) volume ∧
      ∫ y, ψ y • (Λ.supercell l hl).lift E.stressColumn y =
        -∫ y, ψ y • (Λ.supercell l hl).lift E.tagKinColumn y := by
  have iK : Integrable (fun y => ψ y • (Λ.supercell l hl).lift E.tagKinColumn y) volume :=
    slotEq_integrable_lift b E.tagKinColumn_memLp χ smooth compact inside hψ hψc hone
  have hstress : ∀ᵐ y : Phys, ψ y • (Λ.supercell l hl).lift E.stressColumn y =
      -(ψ y • (Λ.supercell l hl).lift E.tagKinColumn y) := by
    filter_upwards [ae_greenProjection_of_ae_cellMeasure (Λ.supercell l hl)
      (P := fun x => E.stressColumn x = -E.tagKinColumn x) (slotEq_stressColumn_ae E)] with y hy
    change ψ y • E.stressColumn (greenProjection (Λ.supercell l hl) y) =
      -(ψ y • E.tagKinColumn (greenProjection (Λ.supercell l hl) y))
    rw [hy, smul_neg]
  refine ⟨iK.neg.congr (hstress.mono fun y hy => hy.symm), ?_⟩
  rw [integral_congr_ae hstress, integral_neg]

end Column

/-! ## B2: the weak tagged equation in a chart -/

/-- **Weak tagged equation in a chart** (B2, unscaled). Let `φ` be a smooth
compactly supported complex test with `tsupport φ ⊆ B_ρ(0)`, and let the ball `B_ρ(c)` lie in one
fundamental chart of the supercell. Then `x ↦ φ(x) • ((K_spec + V - E₀) F)(c + x)` is Bochner
integrable in the column space, and
`∫ Δφ(x) • F(c + x) dx = 2 • ∫ φ(x) • ((K_spec + V - E₀) F)(c + x) dx`,
where `F` is the tagged column of the ground ensemble. -/
theorem chart_weak_equation {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (ρ : ℝ) (b : Fin 3 → ℝ)
    (hball : ball c ρ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (φ : Space → ℂ) (hφ : IsTest φ) (hsupp : tsupport φ ⊆ ball 0 ρ) :
    Integrable (fun x => φ x • (Λ.supercell l hl).lift E.stressColumn (c + x)) ∧
      ∫ x, (Δ φ) x • E.chartColumn c x =
        (2 : ℂ) • ∫ x, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x) := by
  -- the translated test and a chart cutoff equal to `1` on its support
  have hψs : ContDiff ℝ ∞ (fun y : Phys => φ (y - c)) :=
    hφ.1.comp (contDiff_id.sub contDiff_const)
  have hψc : HasCompactSupport (fun y : Phys => φ (y - c)) :=
    hφ.2.comp_homeomorph (Homeomorph.subRight c)
  have hψsupp : tsupport (fun y : Phys => φ (y - c)) ⊆ ball c ρ := by
    have h1 : tsupport (fun y : Phys => φ (y - c)) ⊆ (fun y => y - c) ⁻¹' tsupport φ :=
      closure_minimal (fun y hy => subset_tsupport φ hy)
        ((isClosed_tsupport φ).preimage (continuous_id.sub continuous_const))
    intro y hy
    have h2 := hsupp (h1 hy)
    rw [mem_ball_zero_iff] at h2
    rw [mem_ball, dist_eq_norm]
    exact h2
  obtain ⟨χ, hχs, hχc, hχsupp, hχ1, hone⟩ :=
    slotEq_exists_cutoff hψc.isCompact isOpen_ball hψsupp
  have hχin : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b := hχsupp.trans hball
  obtain ⟨iS, eS⟩ := slotEq_stress_integral E b χ hχs hχc hχin _ hψs.continuous hψc
    (fun y hy => hone y (subset_tsupport _ hy))
  have hW := slotEq_complex_weak E b χ hχs hχc hχin hχ1 _ hψs hψc hone
  refine ⟨?_, ?_⟩
  · simpa only [add_sub_cancel_left] using iS.comp_add_left c
  have hΔ : ∀ y, (Δ φ) (y - c) • (Λ.supercell l hl).lift E.column y =
      (Δ (fun y : Phys => φ (y - c))) y • (Λ.supercell l hl).lift E.column y := fun y => by
    rw [slotEq_laplacian_comp_sub φ c y]
  have s1 : ∫ x, (Δ φ) x • E.chartColumn c x =
      ∫ y, (Δ φ) (y - c) • (Λ.supercell l hl).lift E.column y :=
    slotEq_integral_chartColumn E c (Δ φ)
  have s2 : ∫ y, (Δ φ) (y - c) • (Λ.supercell l hl).lift E.column y =
      ∫ y, (Δ (fun y : Phys => φ (y - c))) y • (Λ.supercell l hl).lift E.column y :=
    integral_congr_ae (ae_of_all _ hΔ)
  have s3 : ∫ x, φ x • (Λ.supercell l hl).lift E.stressColumn (c + x) =
      ∫ y, φ (y - c) • (Λ.supercell l hl).lift E.stressColumn y :=
    slotEq_integral_translate c ((Λ.supercell l hl).lift E.stressColumn) φ
  rw [s1, s2, hW, s3, eS, smul_neg, ← neg_smul]

end ThermalCrystals.Ground
