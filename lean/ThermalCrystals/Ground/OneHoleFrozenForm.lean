import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.NormingExteriorFormHilbert
import ThermalCrystals.Ground.GenericAngularSpectatorMultiplier
import ThermalCrystals.Ground.GenericAngularSupportedFibre
import ThermalCrystals.Ground.PhysicalConormalSplitChart
import ThermalCrystals.Ground.PhysicalConormalInteriorForm
import ThermalCrystals.Ground.GenericConormalNestedCharts
import ThermalCrystals.QuotientBallCutoff

/-!
# One-hole exterior Hilbert form and regular frozen potential

Instantiates the closed exterior form domain and the regularized frozen potential for the
one-hole (`y`-absent) spectator fibre `ColumnSpace S n` (`S = Λ.supercell l hl`,
`n = spectators M l`):

1. **Smooth one-hole spectator derivatives (`oneHoleSmoothDerivatives`)**: full first- and
   diagonal second-order periodic configuration derivatives `GateKinetic.Derivatives S` for
   `oneHoleSmoothRep`, with the `l`- and `n`-independent configuration gradient bound
   `∑_{i, j} (D.d i j q)² ≤ K₁ ‖toCoordCLM Λ‖² / δ²`.
2. **Closed one-hole exterior Hilbert graph (`OneHoleFormDomain`, `oneHoleExteriorGraph`,
   `oneHoleExteriorEmbed`)**: complete Hilbert subspace of `PiLp 2` storing the column and its
   `3 n` spectator Fourier `H¹` gradients, with exact evaluation range
   `{v | OneHoleFormDomain c δ v}`.
3. **One-hole regular potential**: `oneHoleNuclearPart` (smooth near the centre, with an
   `l`-independent bound at `x = 0`), `oneHoleRegularPotential`, `oneHoleRegularForm`,
   `oneHoleShiftedFormPair`, the a.e. identification with `Transport.holeCoulomb`, integrability
   on `OneHoleFormDomain`, and the exact comparison at `x = 0` with `Transport.holeForm`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate Convolution

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator GateKinetic ColumnEngine

/-! ## 1. Projection helpers and smooth one-hole spectator derivatives -/

private def oneHoleFromCoordCLM (S : Lattice) : (Fin 3 → ℝ) →L[ℝ] Phys :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (Matrix.toLin' S.A).toContinuousLinearMap

private theorem oneHole_greenProjection_openQuotient (S : Lattice) :
    IsOpenQuotientMap (greenProjection S) := by
  let e : Phys ≃ₜ (Fin 3 → ℝ) :=
    ⟨⟨toCoord S, fromCoord S, fromCoord_toCoord S, toCoord_fromCoord S⟩,
      (toCoordCLM S).continuous, (oneHoleFromCoordCLM S).continuous⟩
  have h : IsOpenQuotientMap toCell :=
    IsOpenQuotientMap.piMap fun _ : Fin 3 =>
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap fun x : ℝ => (x : UnitAddCircle))
  exact h.comp e.isOpenQuotientMap

theorem oneHole_greenProjection_zero (S : Lattice) : greenProjection S 0 = 0 := by
  change toCell (toCoordCLM S 0) = 0
  rw [map_zero]
  rfl

theorem oneHole_greenProjection_add (S : Lattice) (x y : Phys) :
    greenProjection S (x + y) = greenProjection S x + greenProjection S y := by
  change toCell (toCoordCLM S (x + y)) = toCell (toCoordCLM S x) + toCell (toCoordCLM S y)
  rw [map_add]
  rfl

/-- `oneHoleFactorPhys` is `C^∞` on physical space `Phys`. -/
theorem oneHoleFactorPhys_contDiff (S : Lattice) (c_cell : Cell) (δ_red : ℝ) :
    ContDiff ℝ ∞ (oneHoleFactorPhys S c_cell δ_red) := by
  have hbox : ContDiff ℝ ∞ fun y : Phys => holeBox c_cell δ_red (S.lift id y) := by
    obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin 3 → ℝ, (fun a => (c₀ a : UnitAddCircle)) = c_cell :=
      ⟨fun a => Classical.choose (QuotientAddGroup.mk_surjective (c_cell a)),
        funext fun a => Classical.choose_spec (QuotientAddGroup.mk_surjective (c_cell a))⟩
    have heq : (fun y : Phys => holeBox (fun a => (c₀ a : UnitAddCircle)) δ_red (S.lift id y)) =
        fun y : Phys => ∏ a : Fin 3, holeCoordReal δ_red (c₀ a) (toCoordCLM S y a) := by
      funext y
      unfold holeBox
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [lift_eq_toCoordCLM]
      exact holeCoord_coe_sub δ_red (c₀ a) _
    rw [heq]
    exact contDiff_prod fun a _ => (holeCoordReal_contDiff δ_red (c₀ a)).comp
      ((ContinuousLinearMap.proj a).comp (toCoordCLM S)).contDiff
  unfold oneHoleFactorPhys holeFactor
  exact Real.contDiff_cos.comp (contDiff_const.mul hbox)

/-- Padded multiplication identity for `oneHoleSmoothSymbol`: the mask at `2 * δ_red` is supported
where the mask at `δ_red` equals `1`. -/
theorem oneHoleSmoothSymbol_padded_mul (c_cell : Cell) {δ_red : ℝ} (hδ : 0 < δ_red) (n : ℕ)
    (p : ColumnIndex n) :
    oneHoleSmoothSymbol c_cell (2 * δ_red) n p * oneHoleSmoothSymbol c_cell δ_red n p =
      oneHoleSmoothSymbol c_cell (2 * δ_red) n p := by
  by_cases hp : p ∈ oneHoleSupport c_cell (2 * δ_red) n
  · rw [oneHoleSmoothSymbol_eq_one hδ hp, mul_one]
  · rw [oneHoleSmoothSymbol_eq_zero (by positivity : 0 < 2 * δ_red) hp, zero_mul]

/-- Padded absorption for `oneHoleSmoothMask`: `b_{2 δ} (b_δ v) = b_{2 δ} v`. -/
theorem oneHoleSmoothMask_padded (S : Lattice) (n : ℕ) (c_cell : Cell) {δ_red : ℝ}
    (hδ : 0 < δ_red) (v : ColumnSpace S n) :
    oneHoleSmoothMask S n c_cell (2 * δ_red) (oneHoleSmoothMask S n c_cell δ_red v) =
      oneHoleSmoothMask S n c_cell (2 * δ_red) v := by
  apply Lp.ext
  filter_upwards [oneHoleSmoothMask_coe S n c_cell (2 * δ_red) (oneHoleSmoothMask S n c_cell δ_red v),
    oneHoleSmoothMask_coe S n c_cell δ_red v,
    oneHoleSmoothMask_coe S n c_cell (2 * δ_red) v] with p h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul, oneHoleSmoothSymbol_padded_mul c_cell hδ]

/-- `oneHoleSmoothMask` vanishes a.e. outside `oneHoleSupport c_cell δ_red n`. -/
theorem oneHoleSmoothMask_exterior (S : Lattice) (n : ℕ) (c_cell : Cell) {δ_red : ℝ}
    (hδ : 0 < δ_red) (v : ColumnSpace S n) :
    ∀ᵐ p ∂columnMeasure S n, p ∉ oneHoleSupport c_cell δ_red n →
      oneHoleSmoothMask S n c_cell δ_red v p = 0 := by
  filter_upwards [oneHoleSmoothMask_coe S n c_cell δ_red v] with p hp hnot
  rw [hp, oneHoleSmoothSymbol_eq_zero hδ hnot, Complex.ofReal_zero, zero_mul]

/-- Spectator permutation invariance of `oneHoleSmoothRep`. -/
theorem oneHoleSmoothRep_perm (c_cell : Cell) (δ_red : ℝ) (n : ℕ)
    (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    oneHoleSmoothRep c_cell δ_red n (q ∘ π) = oneHoleSmoothRep c_cell δ_red n q :=
  oneHoleSmoothSymbol_perm c_cell δ_red π (0, 0, q)

private def oneHoleFactorDeriv (S : Lattice) (c_cell : Cell) (δ_red : ℝ) (j : Fin 3)
    (θ : Cell) : ℝ :=
  deriv (fun t : ℝ => holeFactor c_cell δ_red
    (greenProjection S (t • EuclideanSpace.single j (1 : ℝ)) + θ)) 0

private def oneHoleFactorSecondDeriv (S : Lattice) (c_cell : Cell) (δ_red : ℝ) (j : Fin 3)
    (θ : Cell) : ℝ :=
  deriv (fun t : ℝ => oneHoleFactorDeriv S c_cell δ_red j
    (greenProjection S (t • EuclideanSpace.single j (1 : ℝ)) + θ)) 0

private theorem oneHoleFactorAlong (S : Lattice) (c_cell : Cell) (δ_red : ℝ) (j : Fin 3)
    (x : Phys) (t : ℝ) :
    let e : Phys := EuclideanSpace.single j (1 : ℝ)
    HasDerivAt
      (fun s : ℝ => holeFactor c_cell δ_red (greenProjection S (s • e) + greenProjection S x))
      (fderiv ℝ (oneHoleFactorPhys S c_cell δ_red) (t • e + x) e) t := by
  intro e
  have ha : HasDerivAt (fun s : ℝ => s • e + x) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).add_const x
  have hb := (oneHoleFactorPhys_contDiff S c_cell δ_red).differentiable (by simp) (t • e + x)
  simp_rw [← oneHole_greenProjection_add]
  exact hb.hasFDerivAt.comp_hasDerivAt t ha

private theorem oneHoleFactorDeriv_proj (S : Lattice) (c_cell : Cell) (δ_red : ℝ) (j : Fin 3)
    (x : Phys) :
    oneHoleFactorDeriv S c_cell δ_red j (greenProjection S x) =
      fderiv ℝ (oneHoleFactorPhys S c_cell δ_red) x (EuclideanSpace.single j (1 : ℝ)) := by
  simpa [oneHoleFactorDeriv] using (oneHoleFactorAlong S c_cell δ_red j x 0).deriv

private theorem oneHoleFactorDerivPhys_contDiff (S : Lattice) (c_cell : Cell) (δ_red : ℝ)
    (j : Fin 3) :
    ContDiff ℝ ∞ (fun x : Phys =>
      fderiv ℝ (oneHoleFactorPhys S c_cell δ_red) x (EuclideanSpace.single j (1 : ℝ))) :=
  ((oneHoleFactorPhys_contDiff S c_cell δ_red).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const

private theorem continuous_oneHoleFactorDeriv (S : Lattice) (c_cell : Cell) (δ_red : ℝ)
    (j : Fin 3) :
    Continuous (oneHoleFactorDeriv S c_cell δ_red j) := by
  apply (oneHole_greenProjection_openQuotient S).isQuotientMap.continuous_iff.mpr
  change Continuous fun x : Phys => oneHoleFactorDeriv S c_cell δ_red j (greenProjection S x)
  simp_rw [oneHoleFactorDeriv_proj]
  exact (oneHoleFactorDerivPhys_contDiff S c_cell δ_red j).continuous

private theorem oneHoleFactorSecondAlong (S : Lattice) (c_cell : Cell) (δ_red : ℝ) (j : Fin 3)
    (x : Phys) (t : ℝ) :
    let e : Phys := EuclideanSpace.single j (1 : ℝ)
    let f₁ : Phys → ℝ := fun y => fderiv ℝ (oneHoleFactorPhys S c_cell δ_red) y e
    HasDerivAt
      (fun s : ℝ => oneHoleFactorDeriv S c_cell δ_red j
        (greenProjection S (s • e) + greenProjection S x))
      (fderiv ℝ f₁ (t • e + x) e) t := by
  intro e f₁
  have ha : HasDerivAt (fun s : ℝ => s • e + x) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).add_const x
  have hb := (oneHoleFactorDerivPhys_contDiff S c_cell δ_red j).differentiable (by simp) (t • e + x)
  have heq : (fun s : ℝ => oneHoleFactorDeriv S c_cell δ_red j
        (greenProjection S (s • e) + greenProjection S x)) =
      fun s : ℝ => f₁ (s • e + x) := by
    funext s
    rw [← oneHole_greenProjection_add, oneHoleFactorDeriv_proj]
  rw [heq]
  exact hb.hasFDerivAt.comp_hasDerivAt t ha

private theorem oneHoleFactorSecondDeriv_proj (S : Lattice) (c_cell : Cell) (δ_red : ℝ)
    (j : Fin 3) (x : Phys) :
    let e : Phys := EuclideanSpace.single j (1 : ℝ)
    let f₁ : Phys → ℝ := fun y => fderiv ℝ (oneHoleFactorPhys S c_cell δ_red) y e
    oneHoleFactorSecondDeriv S c_cell δ_red j (greenProjection S x) = fderiv ℝ f₁ x e := by
  simpa [oneHoleFactorSecondDeriv] using (oneHoleFactorSecondAlong S c_cell δ_red j x 0).deriv

private theorem continuous_oneHoleFactorSecondDeriv (S : Lattice) (c_cell : Cell) (δ_red : ℝ)
    (j : Fin 3) :
    Continuous (oneHoleFactorSecondDeriv S c_cell δ_red j) := by
  apply (oneHole_greenProjection_openQuotient S).isQuotientMap.continuous_iff.mpr
  change Continuous fun x : Phys => oneHoleFactorSecondDeriv S c_cell δ_red j (greenProjection S x)
  simp_rw [oneHoleFactorSecondDeriv_proj]
  exact (((oneHoleFactorDerivPhys_contDiff S c_cell δ_red j).fderiv_right (m := ∞)
    (by simp)).clm_apply contDiff_const).continuous

/-- Full first- and diagonal second-order periodic configuration derivatives of
`oneHoleSmoothRep c_cell δ_red n`. -/
def oneHoleSmoothDerivatives (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    Derivatives S (oneHoleSmoothRep c_cell δ_red n) where
  d i j :=
    ⟨fun q => (∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q k).1) *
        oneHoleFactorDeriv S c_cell δ_red j (q i).1,
      (continuous_finsetProd _ fun k _ => (continuous_holeFactor c_cell δ_red).comp
        (continuous_fst.comp (continuous_apply k))).mul
        ((continuous_oneHoleFactorDeriv S c_cell δ_red j).comp
          (continuous_fst.comp (continuous_apply i)))⟩
  dd i j :=
    ⟨fun q => (∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q k).1) *
        oneHoleFactorSecondDeriv S c_cell δ_red j (q i).1,
      (continuous_finsetProd _ fun k _ => (continuous_holeFactor c_cell δ_red).comp
        (continuous_fst.comp (continuous_apply k))).mul
        ((continuous_oneHoleFactorSecondDeriv S c_cell δ_red j).comp
          (continuous_fst.comp (continuous_apply i)))⟩
  first i j q t := by
    let e : Phys := EuclideanSpace.single j (1 : ℝ)
    let q' (s : ℝ) := sectorDisplace S (sectorAxis i j s) q
    obtain ⟨x, hx⟩ := (oneHole_greenProjection_openQuotient S).surjective (q i).1
    have hzero : toCell (toCoord S (0 : Phys)) = 0 := oneHole_greenProjection_zero S
    have same (s : ℝ) (k : Fin n) (hk : k ∈ Finset.univ.erase i) : (q' s k).1 = (q k).1 := by
      have hki := (Finset.mem_erase.mp hk).1
      simp [q', sectorDisplace, sectorAxis, Pi.single_eq_of_ne hki, hzero]
    have axis (s : ℝ) : (q' s i).1 = greenProjection S (s • e) + greenProjection S x := by
      simp only [q', sectorDisplace, sectorAxis, Pi.single_eq_same, hx]
      rfl
    let P := ∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q k).1
    have static (s : ℝ) :
        (∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q' s k).1) = P :=
      Finset.prod_congr rfl fun k hk => congrArg (holeFactor c_cell δ_red) (same s k hk)
    have prod (s : ℝ) : oneHoleSmoothRep c_cell δ_red n (q' s) =
        P * holeFactor c_cell δ_red (greenProjection S (s • e) + greenProjection S x) := by
      change (∏ k, holeFactor c_cell δ_red (q' s k).1) = _
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), static, axis]
    change HasDerivAt (fun s => oneHoleSmoothRep c_cell δ_red n (q' s))
      ((∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q' t k).1) *
        oneHoleFactorDeriv S c_cell δ_red j (q' t i).1) t
    simp_rw [prod]
    rw [static, axis, ← oneHole_greenProjection_add, oneHoleFactorDeriv_proj]
    exact (oneHoleFactorAlong S c_cell δ_red j x t).const_mul P
  second i j q t := by
    let e : Phys := EuclideanSpace.single j (1 : ℝ)
    let q' (s : ℝ) := sectorDisplace S (sectorAxis i j s) q
    obtain ⟨x, hx⟩ := (oneHole_greenProjection_openQuotient S).surjective (q i).1
    have hzero : toCell (toCoord S (0 : Phys)) = 0 := oneHole_greenProjection_zero S
    have same (s : ℝ) (k : Fin n) (hk : k ∈ Finset.univ.erase i) : (q' s k).1 = (q k).1 := by
      have hki := (Finset.mem_erase.mp hk).1
      simp [q', sectorDisplace, sectorAxis, Pi.single_eq_of_ne hki, hzero]
    have axis (s : ℝ) : (q' s i).1 = greenProjection S (s • e) + greenProjection S x := by
      simp only [q', sectorDisplace, sectorAxis, Pi.single_eq_same, hx]
      rfl
    let P := ∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q k).1
    have static (s : ℝ) :
        (∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q' s k).1) = P :=
      Finset.prod_congr rfl fun k hk => congrArg (holeFactor c_cell δ_red) (same s k hk)
    have prod (s : ℝ) :
        (∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q' s k).1) *
          oneHoleFactorDeriv S c_cell δ_red j (q' s i).1 =
        P * oneHoleFactorDeriv S c_cell δ_red j
          (greenProjection S (s • e) + greenProjection S x) := by
      rw [static, axis]
    change HasDerivAt
      (fun s => (∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q' s k).1) *
        oneHoleFactorDeriv S c_cell δ_red j (q' s i).1)
      ((∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q' t k).1) *
        oneHoleFactorSecondDeriv S c_cell δ_red j (q' t i).1) t
    simp_rw [prod]
    rw [static, axis, ← oneHole_greenProjection_add, oneHoleFactorSecondDeriv_proj]
    exact (oneHoleFactorSecondAlong S c_cell δ_red j x t).const_mul P

/-- First derivatives of `oneHoleSmoothRep` for IMS and `ColumnEngine` mask lifting. -/
def oneHoleSmoothFirstDerivatives (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    FirstDerivatives S (oneHoleSmoothRep c_cell δ_red n) :=
  (oneHoleSmoothDerivatives S n c_cell δ_red).toFirst

private theorem oneHole_fderiv_prod_update_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (f : E → ℝ) (Y : Fin n → E) (i : Fin n)
    (hf : DifferentiableAt ℝ f (Y i)) (v : E) :
    fderiv ℝ (fun y => ∏ k, f (Function.update Y i y k)) (Y i) v =
      (∏ k ∈ Finset.univ.erase i, f (Y k)) * fderiv ℝ f (Y i) v := by
  classical
  have hsplit : (fun y => ∏ k, f (Function.update Y i y k)) =
      fun y => (∏ k ∈ Finset.univ.erase i, f (Y k)) * f y := by
    funext y
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsplit, (hf.hasFDerivAt.const_mul _).fderiv]
  rfl

private theorem oneHole_sq_apply_le_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) {e : E} (he : ‖e‖ = 1) : (L e) ^ 2 ≤ ‖L‖ ^ 2 := by
  have hle := L.le_opNorm e
  rw [he, mul_one, Real.norm_eq_abs] at hle
  exact (sq_abs (L e)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hle 2)

private theorem oneHoleSmoothFirstDerivatives_grad_sq_le_lattice :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (S : Lattice) (c_cell : Cell) (δ_red : ℝ),
      0 < δ_red → ∀ (n : ℕ) (q : SectorConfig n),
        let D := oneHoleSmoothFirstDerivatives S n c_cell δ_red
        ∑ i : Fin n, ∑ j : Fin 3, (D.d i j q) ^ 2 ≤ K₁ * ‖toCoordCLM S‖ ^ 2 / δ_red ^ 2 := by
  obtain ⟨K₀, hK₀, hgrad⟩ := oneHoleSmooth_configGradient
  refine ⟨3 * K₀, by positivity, ?_⟩
  intro S c_cell δ_red hδ n q D
  choose Y hY using fun i : Fin n => (oneHole_greenProjection_openQuotient S).surjective (q i).1
  have hterm (i : Fin n) (j : Fin 3) :
      (D.d i j q) ^ 2 ≤
        ‖fderiv ℝ (fun y => ∏ k : Fin n,
          oneHoleFactorPhys S c_cell δ_red (Function.update Y i y k)) (Y i)‖ ^ 2 := by
    have he : ‖(EuclideanSpace.single j (1 : ℝ) : Phys)‖ = 1 := by simp [PiLp.norm_single]
    have hf : DifferentiableAt ℝ (oneHoleFactorPhys S c_cell δ_red) (Y i) :=
      (oneHoleFactorPhys_contDiff S c_cell δ_red).differentiable (by simp) (Y i)
    have hP : (∏ k ∈ Finset.univ.erase i, oneHoleFactorPhys S c_cell δ_red (Y k)) =
        ∏ k ∈ Finset.univ.erase i, holeFactor c_cell δ_red (q k).1 :=
      Finset.prod_congr rfl fun k _ => by
        change holeFactor c_cell δ_red (greenProjection S (Y k)) = _
        rw [hY k]
    have hval : D.d i j q =
        fderiv ℝ (fun y => ∏ k : Fin n,
          oneHoleFactorPhys S c_cell δ_red (Function.update Y i y k)) (Y i)
            (EuclideanSpace.single j (1 : ℝ)) := by
      rw [oneHole_fderiv_prod_update_apply _ Y i hf, hP, ← oneHoleFactorDeriv_proj, hY i]
      rfl
    rw [hval]
    exact oneHole_sq_apply_le_norm_sq _ he
  calc
    (∑ i : Fin n, ∑ j : Fin 3, (D.d i j q) ^ 2)
      ≤ ∑ i : Fin n, ∑ _j : Fin 3,
          ‖fderiv ℝ (fun y => ∏ k : Fin n,
            oneHoleFactorPhys S c_cell δ_red (Function.update Y i y k)) (Y i)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 3 * ∑ i : Fin n,
          ‖fderiv ℝ (fun y => ∏ k : Fin n,
            oneHoleFactorPhys S c_cell δ_red (Function.update Y i y k)) (Y i)‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        norm_num
    _ ≤ 3 * (K₀ * ‖toCoordCLM S‖ ^ 2 / δ_red ^ 2) :=
        mul_le_mul_of_nonneg_left (hgrad S c_cell δ_red hδ n Y) (by norm_num)
    _ = 3 * K₀ * ‖toCoordCLM S‖ ^ 2 / δ_red ^ 2 := by ring

/-- Supercell configuration gradient bound for `oneHoleSmoothFirstDerivatives`:
`∑_{i, j} (D.d i j q)² ≤ K₁ ‖toCoordCLM Λ‖² / δ²`, independent of `l` and `n`. -/
theorem oneHoleSmoothFirstDerivatives_grad_sq_le :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c_cell : Cell) (δ : ℝ),
      0 < δ → ∀ (n : ℕ) (q : SectorConfig n),
        let S := Λ.supercell l hl
        let D := oneHoleSmoothFirstDerivatives S n c_cell (δ / (l : ℝ))
        ∑ i : Fin n, ∑ j : Fin 3, (D.d i j q) ^ 2 ≤ K₁ * ‖toCoordCLM Λ‖ ^ 2 / δ ^ 2 := by
  obtain ⟨K₁, hK₁, h⟩ := oneHoleSmoothFirstDerivatives_grad_sq_le_lattice
  refine ⟨K₁, hK₁, fun Λ l hl c_cell δ hδ n q => ?_⟩
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hl0 : (l : ℝ) ≠ 0 := hl_pos.ne'
  refine (h (Λ.supercell l hl) c_cell (δ / (l : ℝ)) (div_pos hδ hl_pos) n q).trans_eq ?_
  rw [toCoordCLM_supercell_norm]
  field_simp

/-! ## 2. Closed one-hole exterior form domain and Hilbert graph -/

/-- Sesquilinear kinetic energy on `ColumnSpace S n` across all ensemble levels and the tag spin. -/
def oneHoleKineticPair {S : Lattice} {n : ℕ} (v w : ColumnSpace S n) : ℂ :=
  ∑' k : ℕ, ∑ σ : Fin 2, sectorKin S (columnSlice v k σ) (columnSlice w k σ)

/-- Common one-hole Dirichlet `H¹` form domain on `ColumnSpace S n`: antisymmetric `H¹` slices with
summable spectator kinetic energy and support on `oneHoleSupport c_cell δ_red n`. -/
structure OneHoleFormDomain {S : Lattice} {n : ℕ} (c_cell : Cell) (δ_red : ℝ)
    (v : ColumnSpace S n) : Prop where
  fermion : ∀ (k : ℕ) (σ : Fin 2), columnSlice v k σ ∈ FermionSpace S n
  memH1 : ∀ (k : ℕ) (σ : Fin 2), sectorMemH1 S (columnSlice v k σ)
  kin_summable : Summable fun k : ℕ =>
    ∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re
  exterior : ∀ᵐ p ∂columnMeasure S n, p ∉ oneHoleSupport c_cell δ_red n → v p = 0

/-- Diagonal spectator kinetic energy on `OneHoleFormDomain` equals `columnKinForm`. -/
theorem re_oneHoleKineticPair {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    {v : ColumnSpace S n} (hv : OneHoleFormDomain c_cell δ_red v) :
    (oneHoleKineticPair v v).re = columnKinForm v := by
  unfold oneHoleKineticPair columnKinForm
  have hsum : Summable fun k : ℕ => ∑ σ : Fin 2,
      sectorKin S (columnSlice v k σ) (columnSlice v k σ) := by
    refine Summable.of_norm (hv.kin_summable.congr fun k => ?_)
    have heach (σ : Fin 2) :
        sectorKin S (columnSlice v k σ) (columnSlice v k σ) =
          (((sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · exact (sectorKin_self_nonneg S _ (hv.memH1 k σ)).1
    have hnn (σ : Fin 2) : 0 ≤ (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re :=
      (sectorKin_self_nonneg S _ (hv.memH1 k σ)).2
    have hsum_eq : (∑ σ : Fin 2, sectorKin S (columnSlice v k σ) (columnSlice v k σ)) =
        (((∑ σ : Fin 2, (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun σ _ => heach σ
    rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun σ _ => hnn σ)]
  simpa only [Complex.reCLM_apply, Complex.re_sum] using Complex.reCLM.map_tsum hsum

private theorem oneHole_slice_eq_ae {S : Lattice} {n : ℕ} {v : ColumnSpace S n}
    {f : ColumnIndex n → ℂ} (h : ⇑v =ᵐ[columnMeasure S n] f) (k : ℕ) (σ : Fin 2) :
    ⇑(columnSlice v k σ) =ᵐ[fermionConfigMeasure S n] fun q => f (k, σ, q) := by
  have hk := forall_of_count_ae (Measure.ae_ae_of_ae_prod h) k
  exact (columnSlice_ae v k σ).trans (forall_of_count_ae (Measure.ae_ae_of_ae_prod hk) σ)

/-- Continuous linear slice readout `v ↦ columnSlice v k σ` on `ColumnSpace S n`. -/
def oneHoleSliceCLM (S : Lattice) (n k : ℕ) (σ : Fin 2) :
    ColumnSpace S n →L[ℂ] SpaceSpinL2 S n :=
  LinearMap.mkContinuous
    { toFun := fun v => columnSlice v k σ
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [oneHole_slice_eq_ae (Lp.coeFn_add u v) k σ, columnSlice_ae u k σ,
          columnSlice_ae v k σ, Lp.coeFn_add (columnSlice u k σ) (columnSlice v k σ)]
          with q h e₁ e₂ e₃
        simpa only [e₃, Pi.add_apply, e₁, e₂] using h
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [oneHole_slice_eq_ae (Lp.coeFn_smul c u) k σ, columnSlice_ae u k σ,
          Lp.coeFn_smul c (columnSlice u k σ)] with q h e₁ e₂
        change ⇑(columnSlice (c • u) k σ) q = ⇑(c • columnSlice u k σ) q
        simpa only [e₂, Pi.smul_apply, e₁] using h }
    1 fun v => by
      have h := hasSum_norm_sq_columnSlice v
      have h₁ := Finset.single_le_sum
        (f := fun σ' : Fin 2 => ‖columnSlice v k σ'‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
      have h₂ := h.summable.le_tsum k fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [h.tsum_eq] at h₂
      change ‖columnSlice v k σ‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h₁.trans h₂)

theorem columnSlice_columnMult_eq {S : Lattice} {n : ℕ} (g : Rep n) (v : ColumnSpace S n)
    (k : ℕ) (σ : Fin 2) :
    columnSlice (columnMult S g v) k σ = mult S g (columnSlice v k σ) := by
  apply Lp.ext
  filter_upwards [oneHole_slice_eq_ae (columnMult_ae g v) k σ,
    mult_ae S g (columnSlice v k σ), columnSlice_ae v k σ] with q h1 h2 h3
  rw [h1, h2, h3]

theorem oneHoleSlice_add {S : Lattice} {n : ℕ} (u v : ColumnSpace S n) (k : ℕ) (σ : Fin 2) :
    columnSlice (u + v) k σ = columnSlice u k σ + columnSlice v k σ :=
  (oneHoleSliceCLM S n k σ).map_add u v

theorem oneHoleSlice_smul {S : Lattice} {n : ℕ} (a : ℂ) (u : ColumnSpace S n) (k : ℕ) (σ : Fin 2) :
    columnSlice (a • u) k σ = a • columnSlice u k σ :=
  (oneHoleSliceCLM S n k σ).map_smul a u

private theorem oneHole_kin_add_left {S : Lattice} {n : ℕ} {u v w : SpaceSpinL2 S n}
    (hu : sectorMemH1 S u) (hv : sectorMemH1 S v) (hw : sectorMemH1 S w) :
    sectorKin S (u + v) w = sectorKin S u w + sectorKin S v w := by
  rw [← sectorKin_conj S w (u + v), sectorKin_add_right S _ _ _ hw hu hv, map_add,
    sectorKin_conj, sectorKin_conj]

private theorem oneHole_kin_smul_left {S : Lattice} {n : ℕ} (a : ℂ) (u v : SpaceSpinL2 S n) :
    sectorKin S (a • u) v = conj a * sectorKin S u v := by
  rw [← sectorKin_conj S v (a • u), sectorKin_smul_right, map_mul, sectorKin_conj]

theorem oneHoleKineticPair_summable {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    {u v : ColumnSpace S n} (hu : OneHoleFormDomain c_cell δ_red u)
    (hv : OneHoleFormDomain c_cell δ_red v) :
    Summable fun k : ℕ => ∑ σ : Fin 2, sectorKin S (columnSlice u k σ) (columnSlice v k σ) := by
  apply Summable.of_norm_bounded (hu.kin_summable.add hv.kin_summable)
  intro k
  rw [← Finset.sum_add_distrib]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun σ _ => norm_sectorKin_le_energy (hu.memH1 k σ) (hv.memH1 k σ))

theorem OneHoleFormDomain.add {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    {u v : ColumnSpace S n} (hu : OneHoleFormDomain c_cell δ_red u)
    (hv : OneHoleFormDomain c_cell δ_red v) :
    OneHoleFormDomain c_cell δ_red (u + v) where
  fermion k σ := by
    rw [oneHoleSlice_add]
    exact (FermionSpace S n).add_mem (hu.fermion k σ) (hv.fermion k σ)
  memH1 k σ := by
    rw [oneHoleSlice_add]
    exact sectorMemH1_add' (hu.memH1 k σ) (hv.memH1 k σ)
  kin_summable := by
    have hK (w₁ w₂ : ColumnSpace S n) (h₁ : OneHoleFormDomain c_cell δ_red w₁)
        (h₂ : OneHoleFormDomain c_cell δ_red w₂) :
        Summable fun k : ℕ =>
          ∑ σ : Fin 2, (sectorKin S (columnSlice w₁ k σ) (columnSlice w₂ k σ)).re := by
      simpa only [Complex.reCLM_apply, Complex.re_sum] using
        (Complex.reCLM.hasSum (oneHoleKineticPair_summable h₁ h₂).hasSum).summable
    refine (((hu.kin_summable.add (hK u v hu hv)).add ((hK v u hv hu).add hv.kin_summable))).congr
      fun k => ?_
    simp only [oneHoleSlice_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [oneHole_kin_add_left (hu.memH1 k σ) (hv.memH1 k σ)
        (sectorMemH1_add' (hu.memH1 k σ) (hv.memH1 k σ)),
      sectorKin_add_right S _ _ _ (hu.memH1 k σ) (hu.memH1 k σ) (hv.memH1 k σ),
      sectorKin_add_right S _ _ _ (hv.memH1 k σ) (hu.memH1 k σ) (hv.memH1 k σ)]
    simp only [Complex.add_re]
  exterior := by
    filter_upwards [Lp.coeFn_add u v, hu.exterior, hv.exterior] with p hp h1 h2 hnot
    rw [hp, Pi.add_apply, h1 hnot, h2 hnot, add_zero]

theorem OneHoleFormDomain.smul {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    {u : ColumnSpace S n} (hu : OneHoleFormDomain c_cell δ_red u) (a : ℂ) :
    OneHoleFormDomain c_cell δ_red (a • u) where
  fermion k σ := by
    rw [oneHoleSlice_smul]
    exact (FermionSpace S n).smul_mem a (hu.fermion k σ)
  memH1 k σ := by
    rw [oneHoleSlice_smul]
    exact PhysicalSpectator.sectorMemH1_smul a (hu.memH1 k σ)
  kin_summable := by
    refine (hu.kin_summable.mul_left (‖a‖ ^ 2)).congr fun k => ?_
    simp only [oneHoleSlice_smul, oneHole_kin_smul_left, sectorKin_smul_right, ← mul_assoc,
      show a * conj a = (‖a‖ ^ 2 : ℂ) by rw [mul_comm, Complex.conj_mul'],
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Finset.mul_sum]
  exterior := by
    filter_upwards [Lp.coeFn_smul a u, hu.exterior] with p hp h1 hnot
    rw [hp, Pi.smul_apply, h1 hnot, smul_zero]

/-- Multiplication by a permutation-symmetric `C¹` spectator gate preserves `OneHoleFormDomain`. -/
theorem OneHoleFormDomain.mult {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    {v : ColumnSpace S n} (hv : OneHoleFormDomain c_cell δ_red v) {g : Rep n}
    (G : FirstDerivatives S g) (symm : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) :
    OneHoleFormDomain c_cell δ_red (columnMult S g v) where
  fermion k σ := by
    rw [columnSlice_columnMult_eq]
    exact mult_mem_fermion g symm (hv.fermion k σ)
  memH1 k σ := by
    rw [columnSlice_columnMult_eq]
    exact (G.mult_H1 (columnSlice v k σ) (hv.memH1 k σ)).1
  kin_summable := by
    let B : ℝ := ∑ i : Fin n, ∑ j : Fin 3, ‖GateKinetic.mult S (G.d i j)‖ ^ 2
    have hnorm := hasSum_norm_sq_columnSlice v
    refine ((hnorm.summable.mul_left B).add
      (hv.kin_summable.mul_left (2 * ‖GateKinetic.mult S g‖ ^ 2))).of_nonneg_of_le
      (fun k => Finset.sum_nonneg fun σ _ => by
        rw [columnSlice_columnMult_eq]
        exact (sectorKin_self_nonneg S _ (G.mult_H1 _ (hv.memH1 k σ)).1).2) fun k => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [columnSlice_columnMult_eq]
    refine (G.kinetic_le (columnSlice v k σ) (hv.memH1 k σ)).trans ?_
    refine add_le_add ?_ le_rfl
    dsimp only [B]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle := (GateKinetic.mult S (G.d i j)).le_opNorm (columnSlice v k σ)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  exterior := by
    filter_upwards [columnMult_ae g v, hv.exterior] with p hp h1 hnot
    rw [hp, h1 hnot, mul_zero]

/-- Every `OneHoleFormDomain` vector lies in `SpectatorFormDomain E z` for every receiver `z`. -/
theorem OneHoleFormDomain.toSpectatorFormDomain {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (z c_cell : Cell) (δ_red : ℝ)
    {v : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hv : OneHoleFormDomain c_cell δ_red v) :
    SpectatorFormDomain E z v := by
  let S := Λ.supercell l hl
  let n := spectators M l
  obtain ⟨a_c, b_c, ha_c, hb_c, hfb⟩ := E.taggedCoulomb_form_bound z
  refine
    { fermion := hv.fermion
      memH1 := hv.memH1
      kin_summable := hv.kin_summable
      coulomb_integrable := ?_ }
  have hmeas_c : AEStronglyMeasurable
      (fun p : ColumnIndex n =>
        coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, p.2.1), p.2.2)) *
          ‖v p‖ ^ 2) (columnMeasure S n) := by
    have hspin : ∀ p : ColumnIndex n,
        coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, p.2.1), p.2.2)) =
          coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), p.2.2)) :=
      fun p => coulomb_tagJoin_spin M l hl E.cell.green z p.2.1 p.2.2
    simp_rw [hspin]
    have hqmp : QuasiMeasurePreserving (fun p : ColumnIndex n => p.2.2)
        (columnMeasure S n) (fermionConfigMeasure S n) :=
      Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
    exact ((E.taggedCoulomb_aestronglyMeasurable z).comp_quasiMeasurePreserving hqmp).mul
      ((Lp.aestronglyMeasurable v).norm.pow 2)
  have hlt : ∫⁻ p : ColumnIndex n,
      ‖coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, p.2.1), p.2.2)) *
        ‖v p‖ ^ 2‖ₑ ∂columnMeasure S n < (∞ : ℝ≥0∞) := by
    unfold columnMeasure
    refine (lintegral_prod_le _).trans_lt ?_
    rw [lintegral_count]
    have hrow (k : ℕ) :
        ∫⁻ s : Fin 2 × SectorConfig n,
          ‖coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, s.1), s.2)) *
            ‖v (k, s)‖ ^ 2‖ₑ ∂(Measure.count.prod (fermionConfigMeasure S n)) ≤
          ENNReal.ofReal (∑ σ : Fin 2,
            (a_c * (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re +
              b_c * ‖columnSlice v k σ‖ ^ 2)) := by
      refine (lintegral_prod_le _).trans ?_
      rw [lintegral_count, tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg fun σ _ =>
          add_nonneg (mul_nonneg ha_c (sectorKin_self_nonneg S _ (hv.memH1 k σ)).2)
            (mul_nonneg hb_c (sq_nonneg _))]
      refine Finset.sum_le_sum fun σ _ => ?_
      obtain ⟨hint_σ, hle_σ⟩ := hfb (columnSlice v k σ) (hv.memH1 k σ)
      have hae_eq :
          (fun q : SectorConfig n =>
            ‖coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, σ), q)) *
              ‖v (k, σ, q)‖ ^ 2‖ₑ) =ᵐ[fermionConfigMeasure S n]
          fun q : SectorConfig n =>
            ENNReal.ofReal
              (|coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), q))| *
                ‖columnSlice v k σ q‖ ^ 2) := by
        filter_upwards [columnSlice_ae v k σ] with q hq
        rw [coulomb_tagJoin_spin M l hl E.cell.green z σ q, ← hq, ← ofReal_norm,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖columnSlice v k σ q‖)]
      rw [lintegral_congr_ae hae_eq,
        ← ofReal_integral_eq_lintegral_ofReal hint_σ
          (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hle_σ
    refine (tsum_le_tsum hrow).trans_lt ?_
    have hsum_tot : Summable fun k : ℕ => ∑ σ : Fin 2,
        (a_c * (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re +
          b_c * ‖columnSlice v k σ‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact (hv.kin_summable.mul_left a_c).add
        ((hasSum_norm_sq_columnSlice v).summable.mul_left b_c)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => Finset.sum_nonneg fun σ _ =>
        add_nonneg (mul_nonneg ha_c (sectorKin_self_nonneg S _ (hv.memH1 k σ)).2)
          (mul_nonneg hb_c (sq_nonneg _))) hsum_tot]
    exact ENNReal.ofReal_lt_top
  exact ⟨hmeas_c, hlt⟩

/-- Ambient finite Hilbert product storing a 1-tag column and its `3 n` spectator gradients. -/
abbrev OneHoleExteriorJet (S : Lattice) (n : ℕ) :=
  PiLp 2 (fun _ : Option (Fin n × Fin 3) => ColumnSpace S n)

private abbrev oneHoleJetProj (S : Lattice) (n : ℕ) (o : Option (Fin n × Fin 3)) :
    OneHoleExteriorJet S n →L[ℂ] ColumnSpace S n :=
  PiLp.proj _ _ o

private def oneHoleSliceAt (S : Lattice) (n : ℕ) (o : Option (Fin n × Fin 3)) (k : ℕ)
    (σ : Fin 2) : OneHoleExteriorJet S n →L[ℂ] SpaceSpinL2 S n :=
  (oneHoleSliceCLM S n k σ).comp (oneHoleJetProj S n o)

private def oneHoleCoefAt (S : Lattice) (n : ℕ) (o : Option (Fin n × Fin 3)) (k : ℕ)
    (σ : Fin 2) (s : SectorSpin n) (m : SectorFreq n) : OneHoleExteriorJet S n →L[ℂ] ℂ :=
  (innerSL ℂ (sectorMode S s m)).comp (oneHoleSliceAt S n o k σ)

/-- Closed Hilbert graph of the one-hole exterior `H¹` domain on `ColumnSpace S n`. -/
def oneHoleExteriorGraph (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    Submodule ℂ (OneHoleExteriorJet S n) :=
  (⨅ (k : ℕ) (σ : Fin 2), (FermionSpace S n).comap (oneHoleSliceAt S n none k σ).toLinearMap) ⊓
  (⨅ (i : Fin n) (j : Fin 3) (k : ℕ) (σ : Fin 2) (s : SectorSpin n) (m : SectorFreq n),
    (oneHoleCoefAt S n (some (i, j)) k σ s m -
      sectorGradFactor S i j m • oneHoleCoefAt S n none k σ s m).ker) ⊓
  ((oneHoleMask S n c_cell δ_red - ContinuousLinearMap.id ℂ _).comp (oneHoleJetProj S n none)).ker

instance oneHoleExteriorGraph_complete (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    CompleteSpace (oneHoleExteriorGraph S n c_cell δ_red) := by
  have closed : IsClosed (oneHoleExteriorGraph S n c_cell δ_red : Set (OneHoleExteriorJet S n)) := by
    simp only [oneHoleExteriorGraph, Submodule.coe_inf, Submodule.coe_iInf]
    refine IsClosed.inter ?_ (ContinuousLinearMap.isClosed_ker _)
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun k => isClosed_iInter fun σ =>
        (fermionSpace_isClosed S n).preimage (oneHoleSliceAt S n none k σ).continuous
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          ContinuousLinearMap.isClosed_ker _
  exact closed.completeSpace_coe

theorem mem_oneHoleExteriorGraph_iff {S : Lattice} {n : ℕ} (c_cell : Cell) (δ_red : ℝ)
    (w : OneHoleExteriorJet S n) :
    w ∈ oneHoleExteriorGraph S n c_cell δ_red ↔
      ((∀ k σ, columnSlice (w none) k σ ∈ FermionSpace S n) ∧
       (∀ i j k σ s m, sectorCoeff S (columnSlice (w (some (i, j))) k σ) s m =
         sectorGradFactor S i j m * sectorCoeff S (columnSlice (w none) k σ) s m)) ∧
      oneHoleMask S n c_cell δ_red (w none) = w none := by
  simp only [oneHoleExteriorGraph, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, sub_apply,
    smul_apply, smul_eq_mul, sub_eq_zero]
  rfl

/-- Continuous evaluation embedding of `oneHoleExteriorGraph` into `ColumnSpace S n`. -/
def oneHoleExteriorEmbed (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    oneHoleExteriorGraph S n c_cell δ_red →L[ℂ] ColumnSpace S n :=
  (oneHoleJetProj S n none).comp (oneHoleExteriorGraph S n c_cell δ_red).subtypeL

private theorem oneHole_ext_slices {S : Lattice} {n : ℕ} {u v : ColumnSpace S n}
    (h : ∀ k σ, columnSlice u k σ = columnSlice v k σ) : u = v := by
  have hzero (k : ℕ) (σ : Fin 2) : columnSlice (u - v) k σ = 0 := by
    change oneHoleSliceCLM S n k σ (u - v) = 0
    rw [map_sub, sub_eq_zero]
    exact h k σ
  have hsum := (hasSum_norm_sq_columnSlice (u - v)).tsum_eq
  simp only [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, tsum_zero]
    at hsum
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))

theorem oneHoleExteriorEmbed_injective (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    Function.Injective (oneHoleExteriorEmbed S n c_cell δ_red) := by
  intro w z same
  have val : w.val none = z.val none := same
  apply Subtype.ext
  apply PiLp.ext
  intro o
  cases o with
  | none => exact val
  | some t =>
    obtain ⟨i, j⟩ := t
    apply oneHole_ext_slices
    intro k σ
    apply sector_ext_coeff S
    intro s m
    rw [((mem_oneHoleExteriorGraph_iff c_cell δ_red w.val).mp w.property).1.2 i j k σ s m,
      ((mem_oneHoleExteriorGraph_iff c_cell δ_red z.val).mp z.property).1.2 i j k σ s m, val]

private theorem oneHole_memH1_of_coeff {S : Lattice} {N : ℕ} (v : SpaceSpinL2 S N)
    (D : Fin N → Fin 3 → SpaceSpinL2 S N)
    (hD : ∀ i j s m, sectorCoeff S (D i j) s m =
      sectorGradFactor S i j m * sectorCoeff S v s m) : sectorMemH1 S v := by
  intro s
  have mass (u : SpaceSpinL2 S N) := (sectorMode_orthonormal S s).inner_products_summable u
  have h := (mass v).add ((hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    hasSum_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => (mass (D i j)).hasSum).summable)
  refine h.congr fun m => ?_
  change ‖sectorCoeff S v s m‖ ^ 2 + ∑ i, ∑ j, ‖sectorCoeff S (D i j) s m‖ ^ 2 = _
  simp only [hD, norm_mul, mul_pow, ← Finset.sum_mul, sectorGradFactor_normSq_sum]
  ring

theorem oneHoleExteriorGraph_slice {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    (w : oneHoleExteriorGraph S n c_cell δ_red) (k : ℕ) (σ : Fin 2) :
    let u := columnSlice (w.val none) k σ
    sectorMemH1 S u ∧ ∀ i j, hardySectorGradient S u i j = columnSlice (w.val (some (i, j))) k σ := by
  intro u
  have coefs i j := ((mem_oneHoleExteriorGraph_iff c_cell δ_red w.val).mp w.property).1.2 i j k σ
  have h1 := oneHole_memH1_of_coeff u (fun i j => columnSlice (w.val (some (i, j))) k σ) coefs
  refine ⟨h1, fun i j => sector_ext_coeff S fun s m => ?_⟩
  exact (sectorCoeff_hardySectorGradient S u h1 i j s m).trans (coefs i j s m).symm

theorem oneHoleExteriorGraph_kinetic {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    (w : oneHoleExteriorGraph S n c_cell δ_red) :
    HasSum (fun k : ℕ => ∑ σ : Fin 2,
      (sectorKin S (columnSlice (w.val none) k σ) (columnSlice (w.val none) k σ)).re)
      ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin 3, ‖w.val (some (i, j))‖ ^ 2) := by
  have h := (hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_norm_sq_columnSlice (w.val (some (i, j)))).mul_left (1 / 2 : ℝ)
  apply h.congr_fun
  intro k
  have row (σ : Fin 2) := oneHoleExteriorGraph_slice w k σ
  let F (σ : Fin 2) (i : Fin n) (j : Fin 3) := ‖columnSlice (w.val (some (i, j))) k σ‖ ^ 2
  have each (σ : Fin 2) :
      (sectorKin S (columnSlice (w.val none) k σ) (columnSlice (w.val none) k σ)).re =
        (1 / 2 : ℝ) * ∑ i, ∑ j, F σ i j := by
    have htot := hardySectorGradient_total S (columnSlice (w.val none) k σ) (row σ).1
    simp only [(row σ).2] at htot
    dsimp only [F]
    linarith
  have commute : (∑ i : Fin n, ∑ j : Fin 3, ∑ σ : Fin 2, F σ i j) =
      ∑ σ : Fin 2, ∑ i : Fin n, ∑ j : Fin 3, F σ i j := by
    refine (Finset.sum_congr rfl fun i _ =>
      (Finset.sum_comm : (∑ j : Fin 3, ∑ σ : Fin 2, F σ i j) = ∑ σ : Fin 2, ∑ j : Fin 3, F σ i j)).trans
      ?_
    exact Finset.sum_comm
  symm
  change (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ σ, F σ i j) = _
  simp only [each, ← Finset.mul_sum, commute]

private theorem oneHoleMask_fixed_iff {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    (v : ColumnSpace S n) :
    oneHoleMask S n c_cell δ_red v = v ↔
      ∀ᵐ p ∂columnMeasure S n, p ∉ oneHoleSupport c_cell δ_red n → v p = 0 := by
  constructor
  · intro hv
    have h := oneHoleMask_coe S n c_cell δ_red v
    rw [hv] at h
    filter_upwards [h] with p hp hnot
    simpa [oneHoleComplexSymbol, oneHoleSymbol, hnot] using hp
  · intro hz
    apply Lp.ext
    filter_upwards [oneHoleMask_coe S n c_cell δ_red v, hz] with p hp h
    by_cases hs : p ∈ oneHoleSupport c_cell δ_red n <;>
      simp [hp, oneHoleComplexSymbol, oneHoleSymbol, hs, h]

theorem oneHoleExteriorEmbed_domain {S : Lattice} {n : ℕ} {c_cell : Cell} {δ_red : ℝ}
    (w : oneHoleExteriorGraph S n c_cell δ_red) :
    OneHoleFormDomain c_cell δ_red (oneHoleExteriorEmbed S n c_cell δ_red w) where
  fermion := ((mem_oneHoleExteriorGraph_iff c_cell δ_red w.val).mp w.property).1.1
  memH1 k σ := (oneHoleExteriorGraph_slice w k σ).1
  kin_summable := (oneHoleExteriorGraph_kinetic w).summable
  exterior := (oneHoleMask_fixed_iff _).mp
    ((mem_oneHoleExteriorGraph_iff c_cell δ_red w.val).mp w.property).2

private theorem exists_oneHoleColumn_of_slices {S : Lattice} {n : ℕ}
    (f : ℕ → Fin 2 → SpaceSpinL2 S n)
    (hs : Summable fun k : ℕ => ∑ σ : Fin 2, ‖f k σ‖ ^ 2) :
    ∃ w : ColumnSpace S n, ∀ k σ, columnSlice w k σ = f k σ := by
  let F : ColumnIndex n → ℂ := fun p => f p.1 p.2.1 p.2.2
  have meas : Measurable F := measurable_from_prod_countable_right fun k =>
    measurable_from_prod_countable_right fun σ => (Lp.stronglyMeasurable (f k σ)).measurable
  have hlt : ∫⁻ p : ColumnIndex n, ‖F p‖ₑ ^ 2 ∂columnMeasure S n < (∞ : ℝ≥0∞) := by
    unfold columnMeasure
    rw [lintegral_prod _ (meas.eNorm.pow_const 2).aemeasurable, lintegral_count]
    have hrow (k : ℕ) :
        ∫⁻ z : Fin 2 × SectorConfig n, ‖f k z.1 z.2‖ₑ ^ 2
          ∂(Measure.count.prod (fermionConfigMeasure S n)) =
        ENNReal.ofReal (∑ σ : Fin 2, ‖f k σ‖ ^ 2) := by
      have hm_k : Measurable fun z : Fin 2 × SectorConfig n => ‖f k z.1 z.2‖ₑ ^ 2 :=
        (meas.eNorm.pow_const 2).comp measurable_prodMk_left
      rw [lintegral_prod _ hm_k.aemeasurable, lintegral_count, tsum_fintype,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have heq : (fun q => ‖f k σ q‖ₑ ^ 2) = fun q => ENNReal.ofReal (‖f k σ q‖ ^ 2) := by
        funext q; rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (f k σ)))
        (ae_of_all _ fun _ => sq_nonneg _)]
      have hn := norm_sq_toLp (Lp.memLp (f k σ))
      rw [Lp.toLp_coeFn] at hn
      rw [hn]
    rw [tsum_congr hrow,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  have mem : MemLp F 2 (columnMeasure S n) :=
    (memLp_two_iff_lintegral meas.aestronglyMeasurable).mpr hlt
  refine ⟨mem.toLp F, fun k σ => Lp.ext (oneHole_slice_eq_ae mem.coeFn_toLp k σ)⟩

/-- Exact range of `oneHoleExteriorEmbed`: `{v | OneHoleFormDomain c_cell δ_red v}`. -/
theorem range_oneHoleExteriorEmbed (S : Lattice) (n : ℕ) (c_cell : Cell) (δ_red : ℝ) :
    Set.range (oneHoleExteriorEmbed S n c_cell δ_red) =
      {v | OneHoleFormDomain c_cell δ_red v} := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact oneHoleExteriorEmbed_domain w
  · intro hv
    change OneHoleFormDomain c_cell δ_red v at hv
    let u := columnSlice v
    let D (i : Fin n) (j : Fin 3) (k : ℕ) (σ : Fin 2) := hardySectorGradient S (u k σ) i j
    have each (i : Fin n) (j : Fin 3) (k : ℕ) (σ : Fin 2) :
        ‖D i j k σ‖ ^ 2 ≤ 2 * (sectorKin S (u k σ) (u k σ)).re := by
      have htot := hardySectorGradient_total S (u k σ) (hv.memH1 k σ)
      have a₁ := Finset.single_le_sum
        (f := fun j' : Fin 3 => ‖D i j' k σ‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have a₂ := Finset.single_le_sum
        (f := fun i' : Fin n => ∑ j' : Fin 3, ‖D i' j' k σ‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [a₁.trans a₂]
    have hs (i : Fin n) (j : Fin 3) : Summable fun k : ℕ => ∑ σ : Fin 2, ‖D i j k σ‖ ^ 2 := by
      refine (hv.kin_summable.mul_left 2).of_nonneg_of_le
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun k => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun σ _ => each i j k σ
    choose W hW using fun i j => exists_oneHoleColumn_of_slices (D i j) (hs i j)
    let jet : OneHoleExteriorJet S n := WithLp.toLp 2 fun o => match o with
      | none => v
      | some (i, j) => W i j
    have mem : jet ∈ oneHoleExteriorGraph S n c_cell δ_red := by
      apply (mem_oneHoleExteriorGraph_iff c_cell δ_red jet).mpr
      refine ⟨⟨hv.fermion, ?_⟩, (oneHoleMask_fixed_iff v).mpr hv.exterior⟩
      intro i j k σ s m
      change sectorCoeff S (columnSlice (W i j) k σ) s m = _
      rw [hW]
      exact sectorCoeff_hardySectorGradient S _ (hv.memH1 k σ) i j s m
    exact ⟨⟨jet, mem⟩, rfl⟩

/-! ## 3. One-hole regular potential and comparison with the hole form -/

/-- Regularized nuclear attraction of the tag at displacement `x` from `c_cell`, with the own-site
bare pole `Z / ‖x‖` replaced by `Z * twoHoleOwnRegular g x`. -/
def oneHoleNuclearPart {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c_cell : Cell)
    (x : Phys) : ℝ :=
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  ∑ j : Fin 3 → Fin l, ∑ t : M.Site, M.charge t *
    (if nucleusCell M l hl j t = c_cell then twoHoleOwnRegular g x
     else g.value ((c_cell + greenProjection S x) - nucleusCell M l hl j t))

theorem oneHoleNuclearPart_eq {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c_cell : Cell)
    (x : Phys) :
    let _ := M.fintypeSite
    let S := Λ.supercell l hl
    oneHoleNuclearPart M l hl g c_cell x =
      (∑ j : Fin 3 → Fin l, ∑ t : M.Site,
        M.charge t * g.value ((c_cell + greenProjection S x) - nucleusCell M l hl j t)) -
      twoHoleSiteCharge M l hl c_cell * twoHolePoleCorrection g x := by
  classical
  let _ := M.fintypeSite
  unfold oneHoleNuclearPart twoHoleSiteCharge
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [h, add_sub_cancel_left]
    change _ = _ - M.charge t * (g.value (greenProjection (Λ.supercell l hl) x) - twoHoleOwnRegular g x)
    ring
  · simp

theorem oneHoleNuclearPart_smooth {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (c_cell : Cell)
    {a : ℝ} (hinj : a ≤ greenInjectivityRadius (Λ.supercell l hl))
    (hclear : ∀ x : Phys, ‖x‖ < a → ∀ j t, nucleusCell M l hl j t ≠ c_cell →
      (c_cell + greenProjection (Λ.supercell l hl) x) - nucleusCell M l hl j t ≠ 0) :
    ContDiffOn ℝ ∞ (oneHoleNuclearPart M l hl g c_cell) (ball 0 a) := by
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  unfold oneHoleNuclearPart
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun t _ => contDiffOn_const.mul ?_
  by_cases h : nucleusCell M l hl j t = c_cell
  · simp only [h, ↓reduceIte]
    exact (twoHoleOwnRegular_smooth g).mono (ball_subset_ball hinj)
  · simp only [h, ↓reduceIte]
    obtain ⟨u₀, hu₀⟩ := (oneHole_greenProjection_openQuotient S).surjective
      (c_cell - nucleusCell M l hl j t)
    have heq : (fun x : Phys => g.value ((c_cell + greenProjection S x) - nucleusCell M l hl j t)) =
        fun x : Phys => S.lift g.value (u₀ + x) := by
      funext x
      change _ = g.value (greenProjection S (u₀ + x))
      rw [oneHole_greenProjection_add, hu₀]
      congr 1
      abel
    rw [heq]
    refine g.smooth.comp (contDiff_const.add contDiff_id).contDiffOn fun x hx => ?_
    change greenProjection S (u₀ + x) ≠ 0
    rw [oneHole_greenProjection_add, hu₀,
      show c_cell - nucleusCell M l hl j t + greenProjection S x =
        (c_cell + greenProjection S x) - nucleusCell M l hl j t by abel]
    exact hclear x (mem_ball_zero_iff.mp hx) j t h

/-- Uniform `l`-independent bound on `|oneHoleNuclearPart M l hl g (cellPoint S c) 0|` for any
`OneHoleCentre M c ρ_c Z`. -/
theorem exists_oneHoleNuclearPart_zero_bound {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z : ℝ} (hc : OneHoleCentre M c ρ_c Z) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G),
        |oneHoleNuclearPart M l hl g (Transport.cellPoint (Λ.supercell l hl) c) 0| ≤ B₀ := by
  let _ := M.fintypeSite
  have h4ρ : 0 < 4 * ρ_c := by linarith [hc.radius_pos]
  obtain ⟨B, hB0, hB⟩ := Transport.holeLower_nuclearPotential_near_centre M h4ρ hc.separated
  let r₀ : ℝ := ρ_c / 2
  have hr₀ : 0 < r₀ := half_pos hc.radius_pos
  obtain ⟨L₀, hinj⟩ := exists_supercell_injectivity_gt Λ (2 * r₀)
  refine ⟨B, hB0, L₀, fun l hl hL G hG g => ?_⟩
  let S := Λ.supercell l hl
  let c_cell := Transport.cellPoint S c
  have h2r_inj : 2 * r₀ < greenInjectivityRadius S := hinj l hl hL
  have hr_inj : r₀ ≤ greenInjectivityRadius S := by linarith
  have hclear : ∀ x : Phys, ‖x‖ < r₀ → ∀ j t, nucleusCell M l hl j t ≠ c_cell →
      (c_cell + greenProjection S x) - nucleusCell M l hl j t ≠ 0 := by
    intro x hx j t hne
    have hcl := twoHole_nuclear_clearance M l hl (c := c) (x := x) (r := r₀) hc.separated
      (by dsimp [r₀] at hx ⊢; linarith [hc.radius_pos]) j t hne
    change greenProjection S c + greenProjection S x - nucleusCell M l hl j t ≠ 0
    rw [← oneHole_greenProjection_add]
    exact hcl.ne_zero hr₀
  have hcont : ContinuousAt (oneHoleNuclearPart M l hl g c_cell) 0 :=
    ((oneHoleNuclearPart_smooth M l hl g c_cell hr_inj hclear).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hr₀))).continuousAt
  by_contra hgt
  push Not at hgt
  let ε₀ : ℝ := (|oneHoleNuclearPart M l hl g c_cell 0| - B) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  obtain ⟨δ₁, hδ₁, hnhds⟩ := Metric.continuousAt_iff.mp hcont.norm ε₀ hε₀
  let r₁ : ℝ := min (min r₀ δ₁) (ρ_c / 2) / 2
  have hr₁_pos : 0 < r₁ := by
    dsimp [r₁]
    exact half_pos (lt_min (lt_min hr₀ hδ₁) hr₀)
  let x₁ : Phys := r₁ • EuclideanSpace.single 0 (1 : ℝ)
  have hx₁_norm : ‖x₁‖ = r₁ := by
    simp [x₁, norm_smul, PiLp.norm_single, abs_of_pos hr₁_pos]
  have hx₁_ne : x₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₁_norm]; exact hr₁_pos.ne')
  have hx₁_lt_δ : dist x₁ 0 < δ₁ := by
    rw [dist_zero_right, hx₁_norm]
    have h1 : min (min r₀ δ₁) (ρ_c / 2) ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [r₁]; linarith
  have hx₁_lt_inj : x₁ ∈ ball (0 : Phys) (greenInjectivityRadius S) := by
    rw [mem_ball_zero_iff, hx₁_norm]
    have h1 : min (min r₀ δ₁) (ρ_c / 2) ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [r₁]; linarith
  have hx₁_lt_ρ : ‖(c + x₁) - c‖ < 4 * ρ_c / 4 := by
    rw [add_sub_cancel_left, hx₁_norm]
    have h1 : min (min r₀ δ₁) (ρ_c / 2) ≤ ρ_c / 2 := min_le_right _ _
    dsimp [r₁]; linarith [hc.radius_pos]
  have hnot_nuc : ∀ p, crystalNucleus M p ≠ c + x₁ := by
    intro p hp
    rcases hc.separated p with hpc | hfar
    · apply hx₁_ne
      calc x₁ = (c + x₁) - c := by abel
        _ = crystalNucleus M p - c := by rw [hp]
        _ = 0 := by rw [hpc, sub_self]
    · rw [hp, show c - (c + x₁) = -x₁ by abel, norm_neg, hx₁_norm] at hfar
      have h1 : min (min r₀ δ₁) (ρ_c / 2) ≤ ρ_c / 2 := min_le_right _ _
      dsimp [r₁] at hfar
      linarith [hc.radius_pos]
  have hcharge_eq : twoHoleSiteCharge M l hl c_cell = centreCharge M c :=
    (centreCharge_eq_siteCharge M l hl c).symm
  have hval_x₁ : oneHoleNuclearPart M l hl g c_cell x₁ =
      Transport.nuclearPotential M l hl g.value (Transport.cellPoint S (c + x₁)) -
        centreCharge M c / ‖(c + x₁) - c‖ := by
    rw [oneHoleNuclearPart_eq]
    rw [hcharge_eq]
    rw [twoHolePoleCorrection_offSite g hx₁_lt_inj hx₁_ne]
    rw [add_sub_cancel_left c x₁]
    rw [div_eq_mul_inv, sub_left_inj]
    have hproj : c_cell + greenProjection S x₁ = Transport.cellPoint S (c + x₁) :=
      (oneHole_greenProjection_add S c x₁).symm
    rw [hproj]
    unfold Transport.nuclearPotential
    rfl
  have hle_B := hB l hl hG g (c + x₁) hnot_nuc hx₁_lt_ρ
  rw [← hval_x₁] at hle_B
  have hclose := hnhds hx₁_lt_δ
  rw [Real.dist_eq] at hclose
  simp only [Real.norm_eq_abs] at hclose
  have hgt' : B < |oneHoleNuclearPart M l hl g c_cell 0| := hgt
  have h1 := (abs_lt.mp hclose).1
  dsimp only [ε₀] at h1
  linarith

/-- Angular coefficients use the real restriction of the complex structure; the radial
integral on an L² column uses its native real structure. Both give the same mode. -/
theorem angCoeff_eq_realModeCoefficient {L : Lattice} {n : ℕ} (i : SphIdx)
    (u : Phys → ColumnSpace L n) (r : ℝ) :
    angCoeff i u r = LiftRegularity.realModeCoefficient i u r := by
  let mode (N : NormedSpace ℝ (ColumnSpace L n)) :=
    letI := N
    LiftRegularity.realModeCoefficient i u r
  exact congrArg mode (normedSpace_eq_complexToReal (H := ColumnSpace L n)).symm

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n_spec" => spectators M l

/-- One-hole regularized frozen potential at tag displacement `x` from `c_cell`, with own-site
charge `Z = twoHoleSiteCharge M l hl c_cell`. -/
def oneHoleRegularPotential (g : GreenLocalRepresentative S E.cell.green) (c_cell : Cell)
    (Z : ℝ) (x : Phys) (q : SectorConfig n_spec) : ℝ :=
  coulomb M l hl g.value (tagJoin (particles_succ M hl) ((c_cell + greenProjection S x, 0), q)) +
    Z * twoHolePoleCorrection g x - E.groundEnergy

/-- Quadratic form of the one-hole regularized frozen Hamiltonian at displacement `x`. -/
def oneHoleRegularForm (g : GreenLocalRepresentative S E.cell.green) (c_cell : Cell)
    (Z : ℝ) (x : Phys) (v : ColumnSpace S n_spec) : ℝ :=
  columnKinForm v + ∫ p : ColumnIndex n_spec,
    E.oneHoleRegularPotential g c_cell Z x p.2.2 * ‖v p‖ ^ 2 ∂columnMeasure S n_spec

/-- Sesquilinear form of the one-hole regularized frozen Hamiltonian at displacement `x`. -/
def oneHoleRegularFormPair (g : GreenLocalRepresentative S E.cell.green) (c_cell : Cell)
    (Z : ℝ) (x : Phys) (v w : ColumnSpace S n_spec) : ℂ :=
  oneHoleKineticPair v w + ∫ p : ColumnIndex n_spec,
    (E.oneHoleRegularPotential g c_cell Z x p.2.2 : ℂ) * (conj (v p) * w p)
      ∂columnMeasure S n_spec

/-- Shifted complex Hermitian form on `ColumnSpace S n_spec`. -/
def oneHoleShiftedFormPair (g : GreenLocalRepresentative S E.cell.green) (c_cell : Cell)
    (C : ℝ) (x : Phys) (u v : ColumnSpace S n_spec) : ℂ :=
  E.oneHoleRegularFormPair g c_cell (twoHoleSiteCharge M l hl c_cell) x u v + C * inner ℂ u v

theorem re_oneHoleRegularFormPair (g : GreenLocalRepresentative S E.cell.green) (c_cell : Cell)
    (δ_red Z : ℝ) (x : Phys) {v : ColumnSpace S n_spec}
    (hv : OneHoleFormDomain c_cell δ_red v) :
    (E.oneHoleRegularFormPair g c_cell Z x v v).re = E.oneHoleRegularForm g c_cell Z x v := by
  let V (p : ColumnIndex n_spec) := E.oneHoleRegularPotential g c_cell Z x p.2.2
  have hp (p : ColumnIndex n_spec) : (V p : ℂ) * (conj (v p) * v p) =
      ((V p * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    simp
  unfold oneHoleRegularFormPair oneHoleRegularForm
  rw [Complex.add_re, re_oneHoleKineticPair hv]
  congr 1
  change (∫ p : ColumnIndex n_spec, (V p : ℂ) * (conj (v p) * v p)
    ∂columnMeasure S n_spec).re = _
  simp only [hp, integral_complex_ofReal, Complex.ofReal_re]
  rfl

theorem re_oneHoleShiftedFormPair (g : GreenLocalRepresentative S E.cell.green) (c_cell : Cell)
    (δ_red C : ℝ) (x : Phys) {v : ColumnSpace S n_spec}
    (hv : OneHoleFormDomain c_cell δ_red v) :
    (E.oneHoleShiftedFormPair g c_cell C x v v).re =
      E.oneHoleRegularForm g c_cell (twoHoleSiteCharge M l hl c_cell) x v + C * ‖v‖ ^ 2 := by
  rw [oneHoleShiftedFormPair, Complex.add_re, E.re_oneHoleRegularFormPair g c_cell δ_red _ x hv,
    Complex.re_ofReal_mul]
  have hinner : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [hinner]

/-- Decomposition of `oneHoleRegularPotential` into `spectatorCoulomb`, tag-spectator repulsion,
and `-oneHoleNuclearPart`. -/
theorem oneHoleRegularPotential_eq_nuclearPart (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (x : Phys) (q : SectorConfig n_spec) :
    E.oneHoleRegularPotential g c_cell (twoHoleSiteCharge M l hl c_cell) x q =
      spectatorCoulomb M l hl g.value q +
        (∑ i : Fin n_spec, g.value ((q i).1 - (c_cell + greenProjection S x))) -
        oneHoleNuclearPart M l hl g c_cell x - E.groundEnergy := by
  unfold oneHoleRegularPotential
  have htc : coulomb M l hl g.value
      (tagJoin (particles_succ M hl) ((c_cell + greenProjection S x, 0), q)) =
      taggedCoulomb M l hl g.value (c_cell + greenProjection S x) q := rfl
  rw [htc, taggedCoulomb_eq_tagPotential_add, oneHoleNuclearPart_eq]
  unfold tagPotential
  ring

private theorem oneHole_qmp_eval_sub (S₁ : Lattice) {m : ℕ} (i : Fin m) (a : Cell) :
    QuasiMeasurePreserving (fun x : Fin m → Cell × Fin 2 => (x i).1 - a)
      (fermionConfigMeasure S₁ m) μcell :=
  (reloc_shift_qmp S₁ a).comp
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => spaceSpinMeasure S₁) i)

private theorem oneHole_qmp_pair_diff (S₁ : Lattice) {m : ℕ} (i j : Fin m) (hne : j ≠ i) :
    QuasiMeasurePreserving (fun x : Fin m → Cell × Fin 2 => (x i).1 - (x j).1)
      (fermionConfigMeasure S₁ m) μcell := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
    let f := fun t : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => t.1.1 - (t.2 k).1
    have hf : QuasiMeasurePreserving f
        ((spaceSpinMeasure S₁).prod (fermionConfigMeasure S₁ n)) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop)
        (ae_of_all _ fun y => reloc_shift_qmp S₁ (y k).1)
    exact hf.comp
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) => spaceSpinMeasure S₁) i).quasiMeasurePreserving

/-- Almost everywhere on `fermionConfigMeasure S n_spec`, `taggedCoulomb` with `g.value` differs
from `taggedCoulomb` with `E.cell.green` only by the tag-nucleus constant difference. -/
theorem ae_taggedCoulomb_greenRep (g : GreenLocalRepresentative S E.cell.green) (z : Cell) :
    ∀ᵐ q ∂fermionConfigMeasure S n_spec,
      taggedCoulomb M l hl g.value z q = taggedCoulomb M l hl E.cell.green z q +
        (Transport.nuclearPotential M l hl E.cell.green z -
          Transport.nuclearPotential M l hl g.value z) := by
  classical
  let _ := M.fintypeSite
  have h1 : ∀ k : Fin n_spec, ∀ᵐ q ∂fermionConfigMeasure S n_spec,
      g.value ((q k).1 - z) = E.cell.green ((q k).1 - z) :=
    fun k => (oneHole_qmp_eval_sub S k z).ae_eq_comp g.ae_eq
  have h2 : ∀ (k : Fin n_spec) (j : Fin 3 → Fin l) (a : M.Site),
      ∀ᵐ q ∂fermionConfigMeasure S n_spec,
        g.value ((q k).1 - nucleusCell M l hl j a) =
          E.cell.green ((q k).1 - nucleusCell M l hl j a) :=
    fun k j a => (oneHole_qmp_eval_sub S k _).ae_eq_comp g.ae_eq
  have h3 : ∀ k m : Fin n_spec, ∀ᵐ q ∂fermionConfigMeasure S n_spec,
      m < k → g.value ((q k).1 - (q m).1) = E.cell.green ((q k).1 - (q m).1) := by
    intro k m
    by_cases hkm : m < k
    · exact ((oneHole_qmp_pair_diff S k m hkm.ne).ae_eq_comp g.ae_eq).mono fun q hq _ => hq
    · exact ae_of_all _ fun _ h => (hkm h).elim
  filter_upwards [ae_all_iff.2 h1,
    ae_all_iff.2 fun k => ae_all_iff.2 fun j => ae_all_iff.2 (h2 k j),
    ae_all_iff.2 fun k => ae_all_iff.2 (h3 k)] with q e1 e2 e3
  have a1 : (∑ k : Fin n_spec, g.value ((q k).1 - z)) =
      ∑ k : Fin n_spec, E.cell.green ((q k).1 - z) :=
    Finset.sum_congr rfl fun k _ => e1 k
  have a2 : Transport.pairEnergy g.value q = Transport.pairEnergy E.cell.green q :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m hm =>
      e3 k m (Finset.mem_Iio.mp hm)
  have a3 : (∑ k : Fin n_spec, Transport.nuclearPotential M l hl g.value (q k).1) =
      ∑ k : Fin n_spec, Transport.nuclearPotential M l hl E.cell.green (q k).1 :=
    Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [e2 k j a]
  rw [taggedCoulomb_eq_tagPotential_add, taggedCoulomb_eq_tagPotential_add,
    Transport.spectatorCoulomb_eq_pairEnergy_sub, Transport.spectatorCoulomb_eq_pairEnergy_sub]
  unfold tagPotential Transport.nuclearPotential
  unfold Transport.nuclearPotential at a3
  rw [a1, a2, a3]
  ring

/-- Almost everywhere on `columnMeasure S n_spec`, `oneHoleRegularPotential` at displacement `x`
equals `Transport.holeCoulomb (c_cell + greenProjection S x) - oneHoleNuclearPart x - E.groundEnergy`
when `Z = twoHoleSiteCharge M l hl c_cell`. -/
theorem ae_oneHoleRegularPotential_eq_holeCoulomb (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (x : Phys) :
    ∀ᵐ p ∂columnMeasure S n_spec,
      E.oneHoleRegularPotential g c_cell (twoHoleSiteCharge M l hl c_cell) x p.2.2 =
        Transport.holeCoulomb M l hl E.cell.green (c_cell + greenProjection S x) p.2.2 -
          oneHoleNuclearPart M l hl g c_cell x - E.groundEnergy := by
  let _ := M.fintypeSite
  have hqmp : QuasiMeasurePreserving (fun p : ColumnIndex n_spec => p.2.2)
      (columnMeasure S n_spec) (fermionConfigMeasure S n_spec) :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  filter_upwards [hqmp.ae (E.ae_taggedCoulomb_greenRep g (c_cell + greenProjection S x))]
    with p hp
  unfold oneHoleRegularPotential
  have htc : coulomb M l hl g.value
      (tagJoin (particles_succ M hl) ((c_cell + greenProjection S x, 0), p.2.2)) =
      taggedCoulomb M l hl g.value (c_cell + greenProjection S x) p.2.2 := rfl
  rw [htc, hp, Transport.taggedCoulomb_eq_holeCoulomb_sub, oneHoleNuclearPart_eq]
  unfold Transport.nuclearPotential
  ring

/-- Integrability of `oneHoleRegularPotential * ‖v‖²` on `OneHoleFormDomain` for every `x : Phys`
and `Z : ℝ`. -/
theorem integrable_oneHoleRegularPotential (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (δ_red Z : ℝ) (x : Phys) {v : ColumnSpace S n_spec}
    (hv : OneHoleFormDomain c_cell δ_red v) :
    Integrable (fun p : ColumnIndex n_spec =>
      E.oneHoleRegularPotential g c_cell Z x p.2.2 * ‖v p‖ ^ 2) (columnMeasure S n_spec) := by
  let z := c_cell + greenProjection S x
  have hdom : SpectatorFormDomain E z v := hv.toSpectatorFormDomain E z c_cell δ_red
  have hsq : Integrable (fun p : ColumnIndex n_spec => ‖v p‖ ^ 2) (columnMeasure S n_spec) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  let K_const : ℝ :=
    (Transport.nuclearPotential M l hl E.cell.green z -
      Transport.nuclearPotential M l hl g.value z) +
      Z * twoHolePoleCorrection g x - E.groundEnergy
  have hqmp : QuasiMeasurePreserving (fun p : ColumnIndex n_spec => p.2.2)
      (columnMeasure S n_spec) (fermionConfigMeasure S n_spec) :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
  refine (hdom.coulomb_integrable.add (hsq.const_mul K_const)).congr ?_
  filter_upwards [hqmp.ae (E.ae_taggedCoulomb_greenRep g z)] with p hp
  simp only [Pi.add_apply, oneHoleRegularPotential, K_const]
  have htc1 : coulomb M l hl g.value (tagJoin (particles_succ M hl) ((z, 0), p.2.2)) =
      taggedCoulomb M l hl g.value z p.2.2 := rfl
  have htc2 : coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, p.2.1), p.2.2)) =
      taggedCoulomb M l hl E.cell.green z p.2.2 :=
    coulomb_tagJoin_spin M l hl E.cell.green z p.2.1 p.2.2
  rw [htc2, show c_cell + greenProjection S x = z from rfl, htc1, hp]
  ring

/-- At `x = 0`, `oneHoleRegularForm` differs from `Transport.holeForm E c_cell v` by the exact
constant `-oneHoleNuclearPart M l hl g c_cell 0 * ‖v‖²`. -/
theorem oneHoleRegularForm_zero_eq_holeForm (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (δ_red : ℝ) {v : ColumnSpace S n_spec}
    (hv : OneHoleFormDomain c_cell δ_red v) :
    E.oneHoleRegularForm g c_cell (twoHoleSiteCharge M l hl c_cell) 0 v =
      Transport.holeForm E c_cell v - oneHoleNuclearPart M l hl g c_cell 0 * ‖v‖ ^ 2 := by
  have hint_reg := E.integrable_oneHoleRegularPotential g c_cell δ_red
    (twoHoleSiteCharge M l hl c_cell) 0 hv
  have hsq : Integrable (fun p : ColumnIndex n_spec => ‖v p‖ ^ 2) (columnMeasure S n_spec) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hnorm : ‖v‖ ^ 2 = ∫ p : ColumnIndex n_spec, ‖v p‖ ^ 2 ∂columnMeasure S n_spec := by
    have h := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h
  have hae : (fun p : ColumnIndex n_spec =>
        Transport.holeCoulomb M l hl E.cell.green c_cell p.2.2 * ‖v p‖ ^ 2) =ᵐ[columnMeasure S n_spec]
      fun p : ColumnIndex n_spec =>
        E.oneHoleRegularPotential g c_cell (twoHoleSiteCharge M l hl c_cell) 0 p.2.2 * ‖v p‖ ^ 2 +
          (oneHoleNuclearPart M l hl g c_cell 0 + E.groundEnergy) * ‖v p‖ ^ 2 := by
    filter_upwards [E.ae_oneHoleRegularPotential_eq_holeCoulomb g c_cell 0] with p hp
    rw [oneHole_greenProjection_zero, add_zero] at hp
    rw [hp]
    ring
  have hint_hole : Integrable
      (fun p : ColumnIndex n_spec =>
        Transport.holeCoulomb M l hl E.cell.green c_cell p.2.2 * ‖v p‖ ^ 2)
      (columnMeasure S n_spec) :=
    (hint_reg.add (hsq.const_mul _)).congr hae.symm
  unfold Transport.holeForm oneHoleRegularForm
  rw [integral_congr_ae hae, integral_add hint_reg (hsq.const_mul _), integral_const_mul, ← hnorm]
  ring

end GroundCell

end ThermalCrystals.Ground

