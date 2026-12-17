import ThermalCrystals.SharedCountCalibratedInsideChart
import ThermalCrystals.SharedCountCalibratedBlockAPI

/-!
# Gradient transport against unprojected inside plane waves

`CalibratedWindow.GradientTransport` (`SharedCountCalibratedInsideChart`) tests the block
image of a tagged gradient `∂_{i} φ` of a gated ket against `tens (V† E_p) y`, where
`V† E_p` lies in the antisymmetric inside space. For the intended instance, where the
inside transport is a coordinate embedding that commutes with relabelling and `lab n`
enumerates the inside labels of the block, that pairing does not depend on the inside
label `i` when the ket is antisymmetric: exchanging two inside labels changes the sign of
`V† E_p` and of the ket. The right side of its field `coeff` carries the momentum
`k n p i j` of the label `i`. So for that instance `coeff` forces the pairing of the ket
with `tens (V† E_p) y` to vanish for every index `p` whose momenta differ between two
inside labels. This remark is not formalized, and it says nothing about other choices of
the abstract fields.

This file states and uses the corrected interface. The gradient is tested against the
plane wave pulled back to the full inside `L²`, with no antisymmetrization, where the
coefficient relation is integration by parts in one label. Only the ket itself, which is
antisymmetric in the inside block, is paired with the antisymmetric wave.

* `Compression.InsideBasis.block_kinetic_unprojected`: the block kinetic inequality from
  the coefficient relation against unprojected waves. The squared coefficients of the
  gradients are summed by Bessel in the full inside space.
* `CalibratedWindow.UnprojectedGradientTransport`: the corrected transport structure.
* `CalibratedWindow.chart_kinetic_unprojected`, `CalibratedWindow.inside_chart_unprojected`:
  the `kinetic` field and the inside chart from it.
* `CalibratedWindow.RegionGradientTransport`: the statement that the block coordinates of
  the physical fermion space carry such a transport into the cube, and
  `CalibratedWindow.region_inside_chart_of`: the inside chart of the physical coordinates
  from it.

The statement `RegionGradientTransport` is proved in `SharedCountCalibratedGradientRegion`,
from the embedding of the inside configurations into the cube
(`SharedCountCalibratedGradientEmbedding`), the coefficient relation
(`SharedCountCalibratedGradientCoeff`) and the count (`SharedCountCalibratedGradientCount`).
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Compression

section Unprojected
variable {K K₀ Y P H : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (tens : K →ₗ[ℂ] Y →ₗ[ℂ] P)
  (inner_tens : ∀ a b a' b', inner ℂ (tens a b) (tens a' b') = inner ℂ a a' * inner ℂ b b')
  (tens₀ : K₀ →ₗ[ℂ] Y →ₗ[ℂ] P)
  (inner_tens₀ : ∀ a b a' b', inner ℂ (tens₀ a b) (tens₀ a' b') = inner ℂ a a' * inner ℂ b b')
variable {n : ℕ} {V : K →ₗᵢ[ℂ] H} {E : HilbertBasis (CubeIndex n) ℂ H} {β c : ℝ}

include inner_tens inner_tens₀ in
/-- **Block kinetic inequality, unprojected test.** `K` is the inside space of the basis and
`K₀` an ambient inside space with its own product `tens₀` and transport `V₀`. If the vectors
`D i j` carry the cube derivatives of `G` against the plane waves `V₀† E_p` of the ambient
space, with the coefficient of `G` itself read against the wave `V† E_p` of `K`, then the
level-weighted coefficients of `G` in `ψ ⊗ η` are at most `½ Σ_{i,j} ‖D i j‖²`. -/
theorem InsideBasis.block_kinetic_unprojected (ib : InsideBasis n V E β c) (V₀ : K₀ →ₗᵢ[ℂ] H)
    {ε : Type*} {η : ε → Y} (hη : Orthonormal ℂ η) (G : P)
    (k : CubeIndex n → Fin n → Fin 3 → ℝ)
    (hk : ∀ p, c * cubeSq p = (1/2) * ∑ i, ∑ j, (k p i j)^2) (D : Fin n → Fin 3 → P)
    (hD : ∀ i j p y, inner ℂ (tens₀ ((V₀.toContinuousLinearMap).adjoint (E p)) y) (D i j) =
      (Complex.I * (k p i j : ℂ)) *
        inner ℂ (tens ((V.toContinuousLinearMap).adjoint (E p)) y) G) :
    (∑' q : ib.κ × ε, ENNReal.ofReal (‖inner ℂ (tens (ib.ψ q.1) (η q.2)) G‖^2 * ib.level q.1)) ≤
      ENNReal.ofReal ((1/2) * ∑ i, ∑ j, ‖D i j‖^2) := by
  obtain ⟨_, ψ₀, -⟩ := exists_hilbertBasis ℂ K₀
  refine (ib.block_bessel tens inner_tens η G).trans ?_
  have coef (X : P) (e : ε) (p : CubeIndex n) :
      inner ℂ (E p) (V (partialCoeff tens inner_tens X (η e))) =
        inner ℂ (tens ((V.toContinuousLinearMap).adjoint (E p)) (η e)) X := by
    rw [← inner_partialCoeff tens inner_tens X (η e)]
    exact (ContinuousLinearMap.adjoint_inner_left V.toContinuousLinearMap _ (E p)).symm
  have coef₀ (X : P) (e : ε) (p : CubeIndex n) :
      inner ℂ (E p) (V₀ (partialCoeff tens₀ inner_tens₀ X (η e))) =
        inner ℂ (tens₀ ((V₀.toContinuousLinearMap).adjoint (E p)) (η e)) X := by
    rw [← inner_partialCoeff tens₀ inner_tens₀ X (η e)]
    exact (ContinuousLinearMap.adjoint_inner_left V₀.toContinuousLinearMap _ (E p)).symm
  have real (e : ε) (p : CubeIndex n) :
      c * cubeSq p * ‖inner ℂ (E p) (V (partialCoeff tens inner_tens G (η e)))‖^2 =
        ∑ i, ∑ j, (1/2) *
          ‖inner ℂ (E p) (V₀ (partialCoeff tens₀ inner_tens₀ (D i j) (η e)))‖^2 := by
    rw [coef, hk]
    simp only [coef₀, hD, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
      mul_pow, sq_abs, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have term (e : ε) (p : CubeIndex n) :
      ENNReal.ofReal (c * cubeSq p * ‖inner ℂ (E p) (V (partialCoeff tens inner_tens G (η e)))‖^2) =
        ∑ i, ∑ j, ENNReal.ofReal (1/2) * ENNReal.ofReal
          (‖inner ℂ (E p) (V₀ (partialCoeff tens₀ inner_tens₀ (D i j) (η e)))‖^2) := by
    rw [real, ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => by positivity)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
  simp_rw [term]
  simp_rw [tsum_sum_sum_comm]
  simp_rw [ENNReal.tsum_mul_left, hilbertBasis_parseval_ennreal E, LinearIsometry.norm_map]
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => by positivity), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  gcongr
  exact tsum_partialCoeff_le tens₀ inner_tens₀ ψ₀ hη (D i j)

end Unprojected

end ThermalCrystals.Compression

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks BlobBudget BlockTransport

namespace CalibratedWindow
open ExteriorMarginal Compression InsideChart
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

section Transport
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hin Hout P : ι → Type}
  [∀ n, NormedAddCommGroup (Hin n)] [∀ n, InnerProductSpace ℂ (Hin n)] [∀ n, CompleteSpace (Hin n)]
  [∀ n, NormedAddCommGroup (Hout n)] [∀ n, InnerProductSpace ℂ (Hout n)] [∀ n, CompleteSpace (Hout n)]
  [∀ n, NormedAddCommGroup (P n)] [∀ n, InnerProductSpace ℂ (P n)]
  {Hc : ι → Type} [∀ n, NormedAddCommGroup (Hc n)] [∀ n, InnerProductSpace ℂ (Hc n)]
  [∀ n, CompleteSpace (Hc n)]
  {K₀ : ι → Type} [∀ n, NormedAddCommGroup (K₀ n)] [∀ n, InnerProductSpace ℂ (K₀ n)]
  [∀ n, CompleteSpace (K₀ n)]

/-- **Gradient transport into the cube, tested against unprojected plane waves.** Besides
the data of `GradientTransport` there are, for every inside count `n`, an ambient inside
space `K₀ n` with a product `tens₀ n` into the block space and an isometric transport
`V₀ n` into the cube space.
* `inner_tens₀`: the ambient product is isometric on products.
* `coeff`: against the ambient cube plane waves `V₀† E_p` (tensored with any exterior
  vector), the block image of the gradient of a gated ket in the inside label `lab n i` is
  `i k_p` times the coefficient of the block image of the ket against the wave `V† E_p` of
  the inside space of the coordinates.
* `count`: as in `GradientTransport`. -/
structure UnprojectedGradientTransport (api : BlockAPI (FermionSpace w.D.S w.D.N) Hin Hout P)
    (cnt : ι → ℕ) (V : ∀ n, Hin n →ₗᵢ[ℂ] Hc n) (E : ∀ n, HilbertBasis (CubeIndex (cnt n)) ℂ (Hc n))
    (k : ∀ n, CubeIndex (cnt n) → Fin (cnt n) → Fin 3 → ℝ)
    (tens₀ : ∀ n, K₀ n →ₗ[ℂ] Hout n →ₗ[ℂ] P n) (V₀ : ∀ n, K₀ n →ₗᵢ[ℂ] Hc n) where
  inner_tens₀ : ∀ n a b a' b',
    inner ℂ (tens₀ n a b) (tens₀ n a' b') = inner ℂ a a' * inner ℂ b b'
  lab : ∀ n, Fin (cnt n) → Fin w.D.N
  coeff : ∀ n (m : ℕ) i j p (y : Hout n),
    inner ℂ (tens₀ n (((V₀ n).toContinuousLinearMap).adjoint (E n p)) y)
      (api.R n (sectorGradient w.D.S (w.gatedKet m) (lab n i) j)) =
      (Complex.I * (k n p i j : ℂ)) *
        inner ℂ (api.tens n (((V n).toContinuousLinearMap).adjoint (E n p)) y)
          (api.R n (w.gatedKet m))
  count : ∀ m : ℕ, ∑ n, ∑ i, ∑ j, ‖api.R n (sectorGradient w.D.S (w.gatedKet m) (lab n i) j)‖^2 ≤
    ∑ i : Fin w.D.N, ∑ j : Fin 3,
      ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
        ‖(sectorGradient w.D.S (w.gatedKet m) i j : SectorConfig w.D.N → ℂ) x‖^2
          ∂fermionConfigMeasure w.D.S w.D.N

/-- **The `kinetic` field from the unprojected gradient transport.** -/
theorem chart_kinetic_unprojected (api : BlockAPI (FermionSpace w.D.S w.D.N) Hin Hout P)
    (cnt : ι → ℕ) (V : ∀ n, Hin n →ₗᵢ[ℂ] Hc n)
    (E : ∀ n, HilbertBasis (CubeIndex (cnt n)) ℂ (Hc n)) {c : ℝ}
    (ib : ∀ n, InsideBasis (cnt n) (V n) (E n) β c)
    (k : ∀ n, CubeIndex (cnt n) → Fin (cnt n) → Fin 3 → ℝ)
    (hk : ∀ n p, c * cubeSq p = (1/2) * ∑ i, ∑ j, (k n p i j)^2)
    (tens₀ : ∀ n, K₀ n →ₗ[ℂ] Hout n →ₗ[ℂ] P n) (V₀ : ∀ n, K₀ n →ₗᵢ[ℂ] Hc n)
    (tr : UnprojectedGradientTransport w api cnt V E k tens₀ V₀)
    {ε : ι → Type} (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n))
    {ρ : Type} (c' : HilbertBasis ρ ℂ (FermionSpace w.D.S w.D.N)ᗮ) :
    haveI : CompleteSpace (FermionSpace w.D.S w.D.N) :=
      (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
    (∑' q, ENNReal.ofReal ((inner ℂ (api.chartBasis (fun n => (ib n).ψ) η c' q)
        (w.D.T (api.chartBasis (fun n => (ib n).ψ) η c' q))).re *
          chartLevel (fun n => (ib n).level) q)) ≤
      ENNReal.ofReal (w.D.insideKinetic / w.D.p) := by
  have : CompleteSpace (FermionSpace w.D.S w.D.N) :=
    (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
  set u := api.chartBasis (fun n => (ib n).ψ) η c'
  set L := chartLevel (ε := ε) (ρ := ρ) (fun n => (ib n).level)
  set cm := canonicalGibbs w.D.B.levels
  have pe : ((w.D.B.radialGateLaw w.D.gate) univ).toReal = w.D.p :=
    w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
  have hp := w.p_pos
  have hL : ∀ q, 0 ≤ L q := chartLevel_nonneg fun n k => (ib n).level_nonneg k
  have hcm : ∀ m, 0 ≤ cm m := fun m => (canonicalGibbs_pos w.D.B.levels m).le
  have data := w.D.B.radialSelectedOperator_data w.D.gate w.D.gate.continuous.measurable
    w.D.gate_le w.hp
  have Tq (f : SpaceSpinL2 w.D.S w.D.N) : (inner ℂ f (w.D.T f)).re =
      (∑' m, ‖inner ℂ (w.gatedKet m) f‖^2 * cm m) / w.D.p := by
    have h := data.2.2 f
    rw [← pe]
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  -- each chart term is dominated by the ket expansion
  have termle (q) : ENNReal.ofReal ((inner ℂ (u q) (w.D.T (u q))).re * L q) ≤
      ∑' m, ENNReal.ofReal (cm m / w.D.p) *
        ENNReal.ofReal (‖inner ℂ (w.gatedKet m) (u q)‖^2 * L q) := by
    rw [Tq, div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_right]
    refine (ofReal_tsum_le fun m => mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hcm m))
      (inv_nonneg.mpr hp.le)) (hL q)).trans (le_of_eq ?_)
    refine tsum_congr fun m => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (hcm m) hp.le)]
    congr 1; rw [div_eq_mul_inv]; ring
  -- the per-ket bound
  have perket (m : ℕ) : (∑' q, ENNReal.ofReal (‖inner ℂ (w.gatedKet m) (u q)‖^2 * L q)) ≤
      ENNReal.ofReal (w.ketKinetic m) := by
    rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    have hinr : (∑' j : ρ, ENNReal.ofReal
        (‖inner ℂ (w.gatedKet m) (u (Sum.inr j))‖^2 * L (Sum.inr j))) = 0 := by
      simp [L, chartLevel]
    rw [hinr, add_zero, tsum_sigma', tsum_fintype]
    have blk (n : ι) : (∑' b : (ib n).κ × ε n,
        ENNReal.ofReal (‖inner ℂ (w.gatedKet m) (u (Sum.inl ⟨n, b⟩))‖^2 * L (Sum.inl ⟨n, b⟩))) ≤
        ENNReal.ofReal ((1/2) * ∑ i, ∑ j,
          ‖api.R n (sectorGradient w.D.S (w.gatedKet m) (tr.lab n i) j)‖^2) := by
      have h := (ib n).block_kinetic_unprojected (api.tens n) (api.inner_tens n) (tens₀ n)
        (tr.inner_tens₀ n) (V₀ n) (η n).orthonormal (api.R n (w.gatedKet m)) (k n) (hk n)
        (fun i j => api.R n (sectorGradient w.D.S (w.gatedKet m) (tr.lab n i) j)) (tr.coeff n m)
      refine le_of_eq_of_le (tsum_congr fun b => ?_) h
      congr 2
      · rw [api.coe_chartBasis, norm_inner_symm]
        simp only [BlockAPI.vec, Sum.elim_inl]
        rw [api.adj n _ _ (w.gatedKet_mem_fermion m)]
    refine (Finset.sum_le_sum fun n _ => blk n).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity), ketKinetic, ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (tr.count m) (by norm_num))
  -- summability of the kinetic expansion
  have hsum : Summable fun m => cm m * w.ketKinetic m := by
    have h := w.insideKinetic_summable
    refine (h.mul_left 2).congr fun m => ?_
    simp only [ketKinetic, cm]
    ring
  calc (∑' q, ENNReal.ofReal ((inner ℂ (u q) (w.D.T (u q))).re * L q))
      ≤ ∑' q, ∑' m, ENNReal.ofReal (cm m / w.D.p) *
          ENNReal.ofReal (‖inner ℂ (w.gatedKet m) (u q)‖^2 * L q) := tsum_le_tsum termle
    _ = ∑' m, ENNReal.ofReal (cm m / w.D.p) *
          ∑' q, ENNReal.ofReal (‖inner ℂ (w.gatedKet m) (u q)‖^2 * L q) := by
        rw [tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' m, ENNReal.ofReal (cm m / w.D.p) * ENNReal.ofReal (w.ketKinetic m) := by
        gcongr with m; exact perket m
    _ = ENNReal.ofReal (w.D.insideKinetic / w.D.p) := by
        have hk0 : ∀ m, 0 ≤ w.ketKinetic m := fun m => by
          unfold ketKinetic
          refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            MeasureTheory.integral_nonneg fun x => mul_nonneg ?_ (sq_nonneg _))
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        simp_rw [← ENNReal.ofReal_mul (div_nonneg (hcm _) hp.le)]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (div_nonneg (hcm m) hp.le) (hk0 m))
          ((hsum.div_const w.D.p).congr fun m => by ring)]
        congr 1
        rw [show (fun m => cm m / w.D.p * w.ketKinetic m) = fun m => cm m * w.ketKinetic m / w.D.p from
          funext fun m => by ring, tsum_div_const]
        rfl

end Transport

section Inside
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Hin Hout P : ι → Type}
  [∀ n, NormedAddCommGroup (Hin n)] [∀ n, InnerProductSpace ℂ (Hin n)] [∀ n, CompleteSpace (Hin n)]
  [∀ n, NormedAddCommGroup (Hout n)] [∀ n, InnerProductSpace ℂ (Hout n)] [∀ n, CompleteSpace (Hout n)]
  [∀ n, NormedAddCommGroup (P n)] [∀ n, InnerProductSpace ℂ (P n)]
  {K₀ : ι → Type} [∀ n, NormedAddCommGroup (K₀ n)] [∀ n, InnerProductSpace ℂ (K₀ n)]
  [∀ n, CompleteSpace (K₀ n)]

/-- **The inside chart from the unprojected gradient transport.** -/
theorem inside_chart_unprojected (api : BlockAPI (FermionSpace w.D.S w.D.N) Hin Hout P)
    (cnt : ι → ℕ) (V : ∀ n, Hin n →ₗᵢ[ℂ] SpaceSpinL2 w.cube (cnt n))
    (tens₀ : ∀ n, K₀ n →ₗ[ℂ] Hout n →ₗ[ℂ] P n)
    (V₀ : ∀ n, K₀ n →ₗᵢ[ℂ] SpaceSpinL2 w.cube (cnt n))
    (tr : UnprojectedGradientTransport w api cnt V (fun n => cubeBasis w.cube (cnt n))
      (fun _ => cubeMomentum w.cubeSide_pos) tens₀ V₀) :
    ∃ (κ : ι → Type) (ψ : ∀ n, HilbertBasis (κ n) ℂ (Hin n)) (level : ∀ n, κ n → ℝ),
      (∀ n, Countable (κ n)) ∧ (∀ n k, 0 ≤ level n k) ∧
      (∀ (ε : ι → Type) (ρ : Type) (x : (Σ n, ε n) ⊕ ρ),
        (∑' k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = x},
          ENNReal.ofReal (Real.exp (-(β/2) * chartLevel level k.1) /
            (max 1 (calibratedZ W β w.D.A w.D.r))^(chartCount cnt k.1))) ≤ 1) ∧
      (∀ (ε : ι → Type) (η : ∀ n, HilbertBasis (ε n) ℂ (Hout n)) (ρ : Type)
        (c' : HilbertBasis ρ ℂ (FermionSpace w.D.S w.D.N)ᗮ),
        haveI : CompleteSpace (FermionSpace w.D.S w.D.N) :=
          (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
        (∑' q, ENNReal.ofReal ((inner ℂ (api.chartBasis ψ η c' q)
            (w.D.T (api.chartBasis ψ η c' q))).re * chartLevel level q)) ≤
          ENNReal.ofReal (w.D.insideKinetic / w.D.p)) := by
  have hβ : 0 < β := w.D.B.temperature ▸ w.D.B.levels.beta_pos
  have hc : 0 < cubeConst (cubeSide W w.D.r) := by
    have hL := w.cubeSide_pos
    unfold cubeConst; positivity
  let ib := fun n => (InsideBasis.exists (V n) (cubeBasis w.cube (cnt n)) hβ hc).some
  refine ⟨fun n => (ib n).κ, fun n => (ib n).ψ, fun n => (ib n).level, fun n => (ib n).countable,
    fun n => (ib n).level_nonneg, ?_, ?_⟩
  · intro ε ρ
    refine chart_partition cnt (fun n => (ib n).level) (insideZ_pos hβ hc) ?_
      (fun n => (ib n).partition)
    rw [insideZ_cube hβ w.D.A]
    exact le_max_right _ _
  · intro ε η ρ c'
    exact w.chart_kinetic_unprojected api cnt V (fun n => cubeBasis w.cube (cnt n)) ib
      (fun _ => cubeMomentum w.cubeSide_pos) (fun _ p => cubeConst_sq w.cubeSide_pos p)
      tens₀ V₀ tr η c'

end Inside

/-! ### The physical block coordinates -/

section Region
variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

local instance gradientTransportFintypeIns (J : Finset (Fin w.D.N)) : Fintype (Ins J) :=
  Subtype.fintype (fun i => i ∈ J)
local instance gradientTransportFintypeOut (J : Finset (Fin w.D.N)) : Fintype (Out J) :=
  Subtype.fintype (fun i => ¬i ∈ J)

/-- The full inside `L²` of the block `Jn n` of the core region: all square-integrable
functions of the inside labels, antisymmetric or not. -/
abbrev RegionInFull (n : Fin (w.D.N + 1)) : Type :=
  Lp ℂ 2 (insMeasure (spaceSpinMeasure w.D.S) (spinRegion w.core) (Jn n))

/-- The product of a function of the inside labels and an antisymmetric exterior vector. -/
def regionFullTens (n : Fin (w.D.N + 1)) :
    w.RegionInFull Jn n →ₗ[ℂ] BlockOut w.D.S w.core Jn n →ₗ[ℂ] BlockProd w.D.S w.core Jn n :=
  LinearMap.mk₂ ℂ
    (fun a b => ProductHilbertBasis.prodLp a
      (b : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
        (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ)))
    (fun _ _ _ => ProductHilbertBasis.prodLp_add_left _ _ _)
    (fun _ _ _ => ProductHilbertBasis.prodLp_smul_left _ _ _)
    (fun _ _ _ => ProductHilbertBasis.prodLp_add_right _ _ _)
    (fun _ _ _ => ProductHilbertBasis.prodLp_smul_right _ _ _)

/-- **Gradient transport of the physical block coordinates (statement).** There are
isometries `V₀ n` of the full inside `L²` of every block into the `n`-particle space of the
cube of side `2(2W+5) r` such that the block coordinates `w.regionAPI Jn hJ`, with the
inside transports `V₀ n` restricted to the antisymmetric inside spaces, carry an unprojected
gradient transport for the plane-wave basis and the momenta of the cube. -/
def RegionGradientTransport : Prop :=
  ∃ V₀ : ∀ n : Fin (w.D.N + 1), w.RegionInFull Jn n →ₗᵢ[ℂ] SpaceSpinL2 w.cube n,
    Nonempty (UnprojectedGradientTransport w (w.regionAPI Jn hJ) (fun n => (n : ℕ))
      (fun n => (V₀ n).comp (asymL2 (Ins (Jn n))
        ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core))).subtypeₗᵢ)
      (fun n => cubeBasis w.cube n) (fun _ => cubeMomentum w.cubeSide_pos)
      (w.regionFullTens Jn) V₀)

/-- **The inside chart of the physical block coordinates**, from their gradient transport,
for `w.regionAPI Jn hJ` with inside counts `cnt n = n`. -/
theorem region_inside_chart_of (h : w.RegionGradientTransport Jn hJ) :
    ∃ (κ : Fin (w.D.N + 1) → Type)
      (ψ : ∀ n, HilbertBasis (κ n) ℂ (BlockIn w.D.S w.core Jn n)) (level : ∀ n, κ n → ℝ),
      (∀ n, Countable (κ n)) ∧ (∀ n k, 0 ≤ level n k) ∧
      (∀ (ε : Fin (w.D.N + 1) → Type) (ρ : Type) (x : (Σ n, ε n) ⊕ ρ),
        (∑' k : {k : (Σ n, κ n × ε n) ⊕ ρ // chartExt k = x},
          ENNReal.ofReal (Real.exp (-(β/2) * chartLevel level k.1) /
            (max 1 (calibratedZ W β w.D.A w.D.r))^
              (chartCount (fun n : Fin (w.D.N + 1) => (n : ℕ)) k.1))) ≤ 1) ∧
      (∀ (ε : Fin (w.D.N + 1) → Type)
        (η : ∀ n, HilbertBasis (ε n) ℂ (BlockOut w.D.S w.core Jn n)) (ρ : Type)
        (c' : HilbertBasis ρ ℂ (FermionSpace w.D.S w.D.N)ᗮ),
        haveI : CompleteSpace (FermionSpace w.D.S w.D.N) :=
          (fermionSpace_isClosed w.D.S w.D.N).completeSpace_coe
        (∑' q, ENNReal.ofReal ((inner ℂ ((w.regionAPI Jn hJ).chartBasis ψ η c' q)
            (w.D.T ((w.regionAPI Jn hJ).chartBasis ψ η c' q))).re * chartLevel level q)) ≤
          ENNReal.ofReal (w.D.insideKinetic / w.D.p)) := by
  obtain ⟨V₀, ⟨tr⟩⟩ := h
  exact w.inside_chart_unprojected (w.regionAPI Jn hJ) (fun n => (n : ℕ)) _
    (w.regionFullTens Jn) V₀ tr

end Region

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary
