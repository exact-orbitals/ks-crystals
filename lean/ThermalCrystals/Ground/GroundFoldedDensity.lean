import ThermalCrystals.Ground.Contact
import ThermalCrystals.SharedFoldedDensityHessian

/-!
# The folded density of a ground ensemble from its tagged Hessian

Ground analogue of the warm chain `GibbsPrimitiveDensity`, `SharedFoldedDensityFourier`,
`SharedFoldedDensityGraph`, `SharedFoldedDensityHessian`. The warm statements are about
`GibbsCell` and read the canonical weights `canonicalGibbs B.levels`; here the same
arguments are run with the ground ensemble weights `E.weight` of a `GroundCell`. The
column lemmas used (`diagonal_mass`, `tagCross_hasSum`, `tagCross_integral`,
`folded_tag_mode`, `GateKinetic.second_coefficient`, `quotient_weight_kinetic`,
`folded_coherence_square`, `folded_density_synthesis`) are state-agnostic and are reused
unchanged.

* `GroundCell.primitiveDensity`: the Radon–Nikodym density of the folded ground marginal.
* `GroundCell.tagHessianCost`: the per-primitive-cell trace of all diagonal Cartesian
  tagged second derivatives of the ground columns, weighted by the ensemble.
* `ground_folded_density_of_hessian`: an intensive tagged Hessian bound gives a continuous
  representative with a uniform ceiling and an `L²` Laplacian with a uniform bound
  (ground twin of `folded_density_of_intensive_hessian`).
* `GroundCell.tagHessianCost_summable`: for each ground cell the cost is summable. The
  weighted levels all have the minimal energy, and summability of `exp (-E_n)` makes that
  level finitely degenerate, so the weights are finitely supported.
* `GroundCell.exists_isDensity`: every ground cell has a continuous density in the sense of
  `GroundCell.IsDensity`, so `GroundSequence.ofCells` needs no density
  data.
-/

noncomputable section
open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary SharedWard

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "N" => M.q * l ^ 3
local notation "S" => Λ.supercell l hl
local notation "Mode" => Fin 3 → ℤ

namespace GroundCell

/-! ## The physical folded density of a ground ensemble -/

/-- Density of the folded ground marginal with respect to physical primitive volume. -/
def primitiveDensity (E : GroundCell M l hl) (x : Cell) : ℝ :=
  (E.primitiveMeasure.rnDeriv (cellMeasure Λ) x).toReal

theorem primitiveMeasure_ac (E : GroundCell M l hl) : E.primitiveMeasure ≪ cellMeasure Λ := by
  have base : E.configurationLaw ≪ fermionConfigMeasure S N :=
    Measure.absolutelyContinuous_sum_left fun j => (withDensity_absolutelyContinuous _ _).smul_left _
  have one : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have fold := cellFold_preserving l hl
  have tag (i : Fin N) : QuasiMeasurePreserving (fun x => l • (x i).1) E.configurationLaw μcell := by
    exact ((fold.quasiMeasurePreserving.comp (one.mono_right Measure.smul_absolutelyContinuous)).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => spaceSpinMeasure S) i)).mono_left base
  unfold GroundCell.primitiveMeasure
  rw [← Measure.sum_fintype]
  exact ((Measure.absolutelyContinuous_sum_left fun i => (tag i).absolutelyContinuous).smul_left _).trans
    (Measure.absolutelyContinuous_smul (by simpa using vol_pos Λ))

theorem primitiveDensity_represents (E : GroundCell M l hl) :
    E.primitiveMeasure =
      (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (E.primitiveDensity x)) := by
  calc
    E.primitiveMeasure = (cellMeasure Λ).withDensity (E.primitiveMeasure.rnDeriv (cellMeasure Λ)) :=
      (Measure.withDensity_rnDeriv_eq _ _ E.primitiveMeasure_ac).symm
    _ = _ := withDensity_congr_ae ((Measure.rnDeriv_lt_top _ _).mono fun x hx =>
      (ENNReal.ofReal_toReal hx.ne).symm)

theorem measurable_primitiveDensity (E : GroundCell M l hl) : Measurable E.primitiveDensity :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem primitiveDensity_nonneg (E : GroundCell M l hl) (x : Cell) : 0 ≤ E.primitiveDensity x :=
  ENNReal.toReal_nonneg

/-- The folded tag expectation is the density Fourier coefficient times the primitive volume. -/
theorem primitiveDensity_coeff (E : GroundCell M l hl) (n : Mode) :
    (Λ.vol : ℂ) * coeff (fun x => (E.primitiveDensity x : ℂ)) n =
      (((l:ℝ)^3)⁻¹ : ℝ) • ∑ i : Fin N,
        ∫ x, UnitAddTorus.mFourier (-n) (l • (x i).1) ∂E.configurationLaw := by
  let z := UnitAddTorus.mFourier (-n)
  let q (i : Fin N) (x : SectorConfig N) := l • (x i).1
  have qm i : Measurable (q i) := by dsimp [q]; fun_prop
  have hp (x : Cell) : 0 ≤ E.primitiveDensity x := ENNReal.toReal_nonneg
  have test : (∫ x, z x ∂E.primitiveMeasure) =
      (Λ.vol : ℂ) * coeff (fun x => (E.primitiveDensity x : ℂ)) n := by
    conv_lhs => rw [E.primitiveDensity_represents]
    rw [integral_withDensity_eq_integral_toReal_smul₀
      E.measurable_primitiveDensity.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _), cellMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (vol_pos Λ).le, Complex.real_smul, coeff, z]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [← test, GroundCell.primitiveMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => integral_map (qm i).aemeasurable z.continuous.aestronglyMeasurable
  · intro i _
    exact z.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The ensemble diagonal trace on a folded Fourier character is the measured density
coefficient (ground twin of `GibbsCell.canonical_density_mode`). -/
theorem density_mode (E : GroundCell M l hl) (m : Mode) :
    let fold : ℂ := (((l:ℝ)^3)⁻¹:ℝ)
    let w := fun t => (E.weight t : ℂ)
    HasSum (fun t => fold * (w t * ∑ i, tagCross S i (l • (-m)) (E.cell.ψ t) (E.cell.ψ t)))
      ((Λ.vol:ℂ) * coeff (fun x => (E.primitiveDensity x:ℂ)) m) := by
  intro fold w
  let z (i : Fin N) (x : SectorConfig N) := UnitAddTorus.mFourier (-m) (l • (x i).1)
  have ci i : Continuous (z i) := (UnitAddTorus.mFourier (-m)).continuous.comp (by fun_prop)
  let one (t : ℕ) := ENNReal.ofReal (E.weight t) •
    (fermionConfigMeasure S N).withDensity (fun x => ENNReal.ofReal (‖E.cell.ψ t x‖^2))
  have single i : HasSum (fun t => w t * tagCross S i (l • (-m)) (E.cell.ψ t) (E.cell.ψ t))
      (∫ x, z i x ∂E.configurationLaw) := by
    have hh := hasSum_integral_measure (μ := one) (f := z i)
      (show Integrable (z i) E.configurationLaw from
        (ci i).integrable_of_hasCompactSupport (.of_compactSpace _))
    apply hh.congr_fun
    intro t
    rw [show one t = _ from rfl, integral_smul_measure,
      ENNReal.toReal_ofReal (E.weight_nonneg t), Complex.real_smul]
    congr 1
    have hm : AEMeasurable (fun x => ENNReal.ofReal (‖E.cell.ψ t x‖^2)) (fermionConfigMeasure S N) :=
      ((Lp.aestronglyMeasurable (E.cell.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), tagCross_integral]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul,
      Complex.conj_mul', folded_tag_mode, z, Complex.ofReal_pow]
    ring
  rw [E.primitiveDensity_coeff]
  simpa only [← Finset.mul_sum, Complex.real_smul] using
    (hasSum_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => single i)).mul_left fold

/-! ## Tagged Fourier amplitudes of the ground ensemble -/

/-- The ensemble weight per primitive cell. -/
def foldedWeight (E : GroundCell M l hl) (t : ℕ) : ℝ := ((l:ℝ)^3)⁻¹ * E.weight t

theorem foldedWeight_nonneg (E : GroundCell M l hl) (t : ℕ) : 0 ≤ E.foldedWeight t :=
  mul_nonneg (by positivity) (E.weight_nonneg t)

/-- Tagged Fourier amplitude of the ground ensemble (ground twin of
`GibbsCell.tagFourierAmplitude`). -/
def tagFourierAmplitude (E : GroundCell M l hl) (a : TaggedCoefficientIndex N) : ℂ :=
  (Real.sqrt (E.foldedWeight a.1):ℂ) * sectorCoeff S (E.cell.ψ a.1) a.2.2.1 a.2.2.2

theorem tagFourierAmplitude_sq (E : GroundCell M l hl) (t : ℕ) (i : Fin N)
    (p : SectorSpin N × SectorFreq N) :
    ‖E.tagFourierAmplitude (t,i,p)‖^2 =
      E.foldedWeight t * ‖sectorCoeff S (E.cell.ψ t) p.1 p.2‖^2 := by
  simp only [tagFourierAmplitude, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (E.foldedWeight_nonneg t)]

/-- The squared tagged amplitudes sum to the motif charge. -/
theorem tagFourierAmplitude_mass (E : GroundCell M l hl) :
    HasSum (fun a : TaggedCoefficientIndex N => ‖E.tagFourierAmplitude a‖^2) (M.q:ℝ) := by
  let z (a : TaggedCoefficientIndex N) := ‖E.tagFourierAmplitude a‖^2
  have one (t : ℕ) (i : Fin N) : HasSum (fun p => z (t,i,p)) (E.foldedWeight t) := by
    simpa only [z, E.tagFourierAmplitude_sq, E.cell.ortho.norm_eq_one t, one_pow, mul_one] using
      (diagonal_mass S (E.cell.ψ t)).mul_left (E.foldedWeight t)
  have tags (t : ℕ) : HasSum (fun a : Fin N × (SectorSpin N × SectorFreq N) => z (t,a))
      ((N:ℝ) * E.foldedWeight t) := by
    have ss := (summable_prod_of_nonneg (f := fun a : Fin N × _ => z (t,a))
      (fun _ => sq_nonneg _)).mpr ⟨fun i => (one t i).summable, (hasSum_fintype _).summable⟩
    apply ss.hasSum_iff.mpr
    rw [ss.tsum_prod' fun i => (one t i).summable, tsum_fintype]
    simp only [(one t _).tsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  have full : HasSum (fun t => (N:ℝ) * E.foldedWeight t) (M.q:ℝ) := by
    have h := E.weight_sum.mul_left (M.q:ℝ)
    rw [mul_one] at h
    apply h.congr_fun
    intro t
    dsimp only [foldedWeight]
    field_simp [show (l:ℝ) ≠ 0 by positivity]
  have ss := (summable_prod_of_nonneg (f := z) (fun a => sq_nonneg _)).mpr
    ⟨fun t => (tags t).summable, by simpa only [(tags _).tsum_eq] using full.summable⟩
  apply ss.hasSum_iff.mpr
  rw [ss.tsum_prod' fun t => (tags t).summable]
  simpa only [(tags _).tsum_eq] using full.tsum_eq

/-- The density Fourier coefficients are the autocorrelations of the tagged amplitudes. -/
theorem tagFourierAmplitude_density (E : GroundCell M l hl) (m : Mode) :
    HasSum (fun a : TaggedCoefficientIndex N =>
      conj (E.tagFourierAmplitude (taggedFrequencyShift l m a)) * E.tagFourierAmplitude a)
      ((Λ.vol:ℂ) * coeff (fun y => (E.primitiveDensity y:ℂ)) (-m)) := by
  let e := taggedFrequencyShift (count := N) l m
  let u := E.tagFourierAmplitude
  let c a := conj (u (e a)) * u a
  have ss : Summable c := by
    apply (((e.summable_iff.mpr E.tagFourierAmplitude_mass.summable).add
      E.tagFourierAmplitude_mass.summable)).of_norm_bounded
    intro i
    simp only [c, norm_mul, norm_conj, u, Function.comp_apply]
    nlinarith [sq_nonneg (‖E.tagFourierAmplitude (e i)‖ - ‖E.tagFourierAmplitude i‖)]
  have tag (t : ℕ) (i : Fin N) :
      HasSum (fun p : SectorSpin N × SectorFreq N => c (t,i,p))
      ((E.foldedWeight t:ℂ) * tagCross S i (l • m) (E.cell.ψ t) (E.cell.ψ t)) := by
    apply ((tagCross_hasSum S i (l • m) (E.cell.ψ t) (E.cell.ψ t)).mul_left
      (E.foldedWeight t:ℂ)).congr_fun
    rintro ⟨s,n⟩
    dsimp only [c, u, e, taggedFrequencyShift, Equiv.coe_fn_mk, tagFourierAmplitude]
    simp only [map_mul, Complex.conj_ofReal]
    have h := congrArg (fun r : ℝ => (r:ℂ)) (Real.sq_sqrt (E.foldedWeight_nonneg t))
    push_cast at h
    linear_combination (conj (sectorCoeff S (E.cell.ψ t) s (n + Pi.single i (l • m))) *
      sectorCoeff S (E.cell.ψ t) s n) * h
  have one t : HasSum (fun a : Fin N × (SectorSpin N × SectorFreq N) => c (t,a))
        ((E.foldedWeight t:ℂ) * ∑ i, tagCross S i (l • m) (E.cell.ψ t) (E.cell.ψ t)) := by
    have s := ss.prod_factor t
    apply s.hasSum_iff.mpr
    rw [s.tsum_prod' fun i => (tag t i).summable, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (tag t i).tsum_eq
  apply ss.hasSum_iff.mpr
  rw [ss.tsum_prod' fun t => (one t).summable]
  convert (E.density_mode (-m)).tsum_eq using 1
  apply tsum_congr
  intro t
  simp only [(one t).tsum_eq, foldedWeight, neg_neg, Complex.ofReal_mul, mul_assoc]

/-! ## The intensive tagged Hessian cost and the folded graph bound -/

/-- Per-primitive-cell trace of all diagonal Cartesian tagged second derivatives of the
ground columns, weighted by the ensemble (ground twin of `GibbsCell.tagHessianCost`). -/
def tagHessianCost (E : GroundCell M l hl) (t : ℕ) : ℝ :=
  ((l:ℝ)^3)⁻¹ * E.weight t *
    ∑ i : Fin N, ∑ j : Fin 3, ‖WardPilot.second S (E.cell.ψ t) i j‖^2

theorem tagHessianCost_nonneg (E : GroundCell M l hl) (t : ℕ) : 0 ≤ E.tagHessianCost t :=
  mul_nonneg (mul_nonneg (by positivity) (E.weight_nonneg t))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end GroundCell

private theorem ground_tag_graph_row (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (i : Fin N) :
    let D j := WardPilot.second S u i j
    let f (p : SectorSpin N × SectorFreq N) := ((1+(S).kin 0 (p.2 i))*‖sectorCoeff S u p.1 p.2‖)^2
    Summable f ∧ (∑' p, f p) ≤ 2*(‖u‖^2 + ∑ j, ‖D j‖^2) := by
  intro D f
  have total := ((diagonal_mass S u).add (hasSum_sum (s := (Finset.univ : Finset (Fin 3)))
    (fun j _ => diagonal_mass S (D j)))).mul_left 2
  have bound (p : SectorSpin N × SectorFreq N) :
      f p ≤ 2*(‖sectorCoeff S u p.1 p.2‖^2 + ∑ j, ‖sectorCoeff S (D j) p.1 p.2‖^2) := by
    let k j := (S).momentum 0 (p.2 i) j
    let v := ‖sectorCoeff S u p.1 p.2‖
    have het (j) : ‖sectorCoeff S (D j) p.1 p.2‖^2 = (k j)^4*v^2 := by
      rw [show D j = WardPilot.second S u i j from rfl, GateKinetic.second_coefficient S u hu]
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, k, v]
      ring
    have power : ((S).kin 0 (p.2 i))^2 ≤ ∑ j, k j^4 := kin_sq_le_quartic S (p.2 i)
    have key : (1+(S).kin 0 (p.2 i))^2 ≤ 2*(1+∑ j, k j^4) := by
      nlinarith [sq_nonneg ((S).kin 0 (p.2 i)-1), power]
    calc f p = (1+(S).kin 0 (p.2 i))^2*v^2 := by simp only [f, mul_pow, v]
      _ ≤ 2*(1+∑ j, k j^4)*v^2 := mul_le_mul_of_nonneg_right key (sq_nonneg v)
      _ = _ := by
        simp only [het]
        rw [← Finset.sum_mul]
        ring
  have hs := Summable.of_nonneg_of_le (fun p => sq_nonneg _) bound total.summable
  exact ⟨hs, (hs.tsum_le_tsum bound total.summable).trans_eq total.tsum_eq⟩

/-- The folded, weighted Fourier bound costs one tagged Hessian and the primitive mass
(ground twin of `GibbsCell.folded_amplitude_graph`). -/
theorem GroundCell.folded_amplitude_graph (E : GroundCell M l hl)
    (hc : Summable E.tagHessianCost) :
    let Z (a : TaggedCoefficientIndex N) :=
      (primitiveWeight (tagBlock l a) * ‖E.tagFourierAmplitude a‖)^2
    Summable Z ∧ (∑' a, Z a) ≤
      2*(19+2*(kinCoercConst Λ)⁻¹)^2*((M.q:ℝ) + ∑' t, E.tagHessianCost t) := by
  intro Z
  let C := 19+2*(kinCoercConst Λ)⁻¹
  let w t := E.foldedWeight t
  let D t i j := WardPilot.second S (E.cell.ψ t) i j
  have wn t : 0 ≤ w t := E.foldedWeight_nonneg t
  have one t i : Summable (fun p : SectorSpin N × SectorFreq N => Z (t,i,p)) ∧
      (∑' p : SectorSpin N × SectorFreq N, Z (t,i,p)) ≤ (2*C^2)*w t*(1+∑ j, ‖D t i j‖^2) := by
    obtain ⟨hs,hb⟩ := ground_tag_graph_row (E.cell.ψ t) (E.cell.graph t) i
    let factor := C^2*w t
    have upper (p : SectorSpin N × SectorFreq N) :
        Z (t,i,p) ≤ factor*((1+(S).kin 0 (p.2 i))*‖sectorCoeff S (E.cell.ψ t) p.1 p.2‖)^2 := by
      have q := pow_le_pow_left₀ (primitiveWeight_pos _).le (quotient_weight_kinetic Λ hl (p.2 i)) 2
      change (primitiveWeight (tagQuotient l (p.2 i))*‖E.tagFourierAmplitude (t,i,p)‖)^2 ≤ _
      rw [mul_pow, E.tagFourierAmplitude_sq]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right q (mul_nonneg (wn t) (sq_nonneg _))
        _ = _ := by dsimp only [factor, C, w]; ring
    have ss := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) upper (hs.mul_left factor)
    refine ⟨ss, (ss.tsum_le_tsum upper (hs.mul_left factor)).trans ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg C) (wn t))).trans_eq
      (by simp only [E.cell.ortho.norm_eq_one t, one_pow, D]; ring)
  have oneSum t : Summable (fun p : Fin N × (SectorSpin N × SectorFreq N) => Z (t,p)) :=
    (summable_prod_of_nonneg (f := fun p : Fin N × (SectorSpin N × SectorFreq N) => Z (t,p))
      (fun _ => sq_nonneg _)).mpr ⟨fun i => (one t i).1, (hasSum_fintype _).summable⟩
  have rb t : (∑' p : Fin N × (SectorSpin N × SectorFreq N), Z (t,p)) ≤
      (2*C^2)*((N:ℝ)*w t + E.tagHessianCost t) := by
    rw [(oneSum t).tsum_prod' fun i => (one t i).1, tsum_fintype]
    apply (Finset.sum_le_sum (fun i _ => (one t i).2)).trans_eq
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, GroundCell.tagHessianCost, D, w,
      GroundCell.foldedWeight]
    ring
  have mass : HasSum (fun t => (N:ℝ)*w t) (M.q:ℝ) := by
    have h := E.weight_sum.mul_left (M.q:ℝ)
    rw [mul_one] at h
    apply h.congr_fun
    intro t
    dsimp only [w, GroundCell.foldedWeight]
    field_simp [show (l:ℝ) ≠ 0 by positivity]
  have bud := (mass.add hc.hasSum).mul_left (2*C^2)
  have rs := Summable.of_nonneg_of_le
    (fun t => tsum_nonneg fun p : Fin N × (SectorSpin N × SectorFreq N) => sq_nonneg _) rb bud.summable
  have joint : Summable Z :=
    (summable_prod_of_nonneg (f := Z) (fun _ => sq_nonneg _)).mpr ⟨oneSum, rs⟩
  exact ⟨joint, (joint.tsum_prod' oneSum).le.trans ((rs.tsum_le_tsum rb bud.summable).trans_eq bud.tsum_eq)⟩

/-- **Ground density regularity from the tagged Hessian.** The constants depend only on the
primitive lattice, the motif charge and the intensive Hessian budget `H` (ground twin of
`folded_density_of_intensive_hessian`). -/
theorem ground_folded_density_of_hessian (Λ : Lattice) (M : NeutralMotif Λ) (H : ℝ) :
    ∃ U K : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl),
      Summable E.tagHessianCost → (∑' t, E.tagHessianCost t) ≤ H →
      ∃ (D : C(Cell,ℝ)) (g : Cell → ℝ), E.primitiveDensity =ᵐ[μcell] D ∧
        (∀ x, |D x| ≤ U) ∧ IsLaplacian Λ E.primitiveDensity g ∧
        MemLp g 2 μcell ∧ lpNorm g 2 μcell ≤ K := by
  let R := ∑' n : Mode, ((primitiveWeight n)^2)⁻¹
  let C := 2*(19+2*(kinCoercConst Λ)⁻¹)^2
  let Eb := (Λ.vol^2)⁻¹*(16*R*(C*((M.q:ℝ)+H))^2)
  obtain ⟨A,hA,regular⟩ := folded_density_synthesis Λ
  refine ⟨(Eb+R)/2, A*Real.sqrt Eb, ?_⟩
  intro l hl E hs hh
  let q := tagBlock (count := M.q*l^3) l
  let e := taggedFrequencyShift (count := M.q*l^3) l
  let u := E.tagFourierAmplitude
  let c n := coeff (fun x => (E.primitiveDensity x:ℂ)) n
  let z n := (Λ.vol:ℂ)*c (-n)
  obtain ⟨energy,eb⟩ := E.folded_amplitude_graph hs
  obtain ⟨fc,fb⟩ := folded_coherence_square q e (tagBlock_shift hl) u z
    E.tagFourierAmplitude_density energy
  have scale n : (primitiveWeight n*‖c n‖)^2 =
      (Λ.vol^2)⁻¹*(primitiveWeight n*‖z n‖)^2 := by
    dsimp only [z,c]
    rw [GridMinimizer.coeff_real_neg, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (vol_pos Λ).le]
    field_simp [(vol_pos Λ).ne']
  have sc : Summable (fun n => (primitiveWeight n*‖c n‖)^2) := by
    simpa only [scale] using fc.mul_left (Λ.vol^2)⁻¹
  have massBound : (∑' i, (primitiveWeight (q i) * ‖u i‖)^2) ≤ C*((M.q:ℝ)+H) :=
    eb.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by positivity))
  have be : (∑' n, (primitiveWeight n*‖c n‖)^2) ≤ Eb := by
    simp only [scale, tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    exact fb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (tsum_nonneg fun _ => sq_nonneg _) massBound 2)
      (mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)))
  have : IsFiniteMeasure E.primitiveMeasure := ⟨by simp [E.mass]⟩
  have hd : Integrable E.primitiveDensity (cellMeasure Λ) := Measure.integrable_toReal_rnDeriv
  exact regular ((integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos Λ))
    ENNReal.ofReal_ne_top).mp hd) sc be


/-! ## Each ground cell has a continuous density -/

/-- A Laplacian pair is insensitive to changing the density on a null set. -/
theorem isLaplacian_of_ae_eq {L : Lattice} {ρ ρ' g : Cell → ℝ} (h : ρ =ᵐ[μcell] ρ')
    (hρ : IsLaplacian L ρ g) : IsLaplacian L ρ' g := by
  refine ⟨hρ.1.congr h, hρ.2.1, fun n => ?_⟩
  rw [hρ.2.2 n]
  congr 1
  unfold coeff
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

namespace GroundCell

/-- The weighted levels of a ground cell form a finite set: they all have the minimal
energy, and `exp (-β E_n)` is summable. -/
theorem weight_support_finite (E : GroundCell M l hl) : {n | E.weight n ≠ 0}.Finite := by
  obtain ⟨n₀, h₀⟩ := E.exists_weighted
  let f := fun n => Real.exp (-E.cell.levels.β * E.cell.levels.energy n)
  let c := f n₀
  have hc : 0 < c := Real.exp_pos _
  have ev := E.cell.levels.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  apply (Filter.eventually_cofinite.mp ev).subset
  intro n hn
  simp only [Set.mem_ofPred_eq, not_lt]
  have e : E.cell.levels.energy n = E.cell.levels.energy n₀ :=
    le_antisymm (E.ground n hn n₀) (E.ground n₀ h₀ n)
  simp only [f, c, e, le_refl]

theorem tagHessianCost_summable (E : GroundCell M l hl) : Summable E.tagHessianCost := by
  classical
  apply summable_of_ne_finset_zero (s := E.weight_support_finite.toFinset)
  intro n hn
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
  simp [tagHessianCost, hn]

/-- A continuous representative of the folded density is an `IsDensity` witness. -/
theorem isDensity_of_ae_eq (E : GroundCell M l hl) {D : Cell → ℝ} (hD : Continuous D)
    (h : E.primitiveDensity =ᵐ[μcell] D) : E.IsDensity D := by
  have : Measure.IsOpenPosMeasure μcell := isOpenPosMeasure_μcell
  have hmax : (fun x => max (D x) 0) =ᵐ[μcell] D := by
    filter_upwards [h] with x hx
    rw [← hx]
    exact max_eq_left (E.primitiveDensity_nonneg x)
  have heq := (Continuous.ae_eq_iff_eq μcell (hD.max continuous_const) hD).1 hmax
  have nonneg (x : Cell) : 0 ≤ D x := by
    have := congrFun heq x
    rw [← this]; exact le_max_right _ _
  refine ⟨hD, nonneg, ?_⟩
  rw [E.primitiveDensity_represents, cellMeasure, withDensity_smul_measure, physDensityMeasure]
  have hv : (fun x => ENNReal.ofReal (Λ.vol * D x)) =
      ENNReal.ofReal Λ.vol • fun x => ENNReal.ofReal (D x) := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul]; exact ENNReal.ofReal_mul (vol_pos Λ).le
  rw [hv, withDensity_smul _ (hD.measurable.ennreal_ofReal)]
  congr 1
  exact withDensity_congr_ae (h.mono fun x hx => by simp only [hx])

/-- **Each ground cell has a continuous density**. The tagged Hessian
of a ground cell is a finite sum, and the folded density regularity gives a continuous
representative. -/
theorem exists_isDensity (E : GroundCell M l hl) : ∃ u : Cell → ℝ, E.IsDensity u := by
  obtain ⟨U, K, reg⟩ := ground_folded_density_of_hessian Λ M (∑' t, E.tagHessianCost t)
  obtain ⟨D, g, hD, -⟩ := reg E E.tagHessianCost_summable le_rfl
  exact ⟨D, E.isDensity_of_ae_eq D.continuous hD⟩

/-- The continuous physical density of a ground cell. -/
def density (E : GroundCell M l hl) : Cell → ℝ := Classical.choose E.exists_isDensity

theorem isDensity_density (E : GroundCell M l hl) : E.IsDensity E.density :=
  Classical.choose_spec E.exists_isDensity

/-- Any `IsDensity` witness is a version of the Radon–Nikodym density. -/
theorem IsDensity.ae_eq_primitiveDensity {E : GroundCell M l hl} {u : Cell → ℝ}
    (hu : E.IsDensity u) : E.primitiveDensity =ᵐ[μcell] u := by
  obtain ⟨U, K, reg⟩ := ground_folded_density_of_hessian Λ M (∑' t, E.tagHessianCost t)
  obtain ⟨D, g, hD, -⟩ := reg E E.tagHessianCost_summable le_rfl
  rw [hu.unique (E.isDensity_of_ae_eq D.continuous hD)]
  exact hD

end GroundCell

/-- A physical ground sequence built from ensembles alone: the densities are the continuous
densities of `GroundCell.exists_isDensity`. -/
def GroundSequence.ofCells (size : ℕ → ℕ) (size_pos : ∀ j, 1 ≤ size j)
    (size_tendsto : Tendsto size atTop atTop) (ensemble : ∀ j, GroundCell M (size j) (size_pos j)) :
    GroundSequence M where
  size := size
  size_pos := size_pos
  size_tendsto := size_tendsto
  ensemble := ensemble
  density j := (ensemble j).density
  isDensity j := (ensemble j).isDensity_density

/-! ## The uniform `H²` premise from the uniform tagged Hessian -/

/-- **Ground uniform tagged Hessian.** The intensive tagged Hessian trace of every ground
ensemble is bounded independently of the supercell size (ground twin of
`UniformTaggedHessian`). -/
def GroundUniformTaggedHessian (M : NeutralMotif Λ) : Prop :=
  ∃ H : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    Summable E.tagHessianCost ∧ (∑' t, E.tagHessianCost t) ≤ H

/-- **T2 from the uniform tagged Hessian.** -/
theorem groundUniformH2_of_tagHessian (M : NeutralMotif Λ) (hH : GroundUniformTaggedHessian M) :
    GroundUniformH2 M := by
  obtain ⟨H, hev⟩ := hH
  obtain ⟨U, K, reg⟩ := ground_folded_density_of_hessian Λ M H
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  refine ⟨max U K, L₀, fun l hl hlL E u hu => ?_⟩
  obtain ⟨hs, hb⟩ := hL₀ l hlL hl E
  obtain ⟨D, g, hD, hDU, lap, hg, hgK⟩ := reg E hs hb
  have huD : u = D := hu.unique (E.isDensity_of_ae_eq D.continuous hD)
  subst huD
  refine ⟨?_, g, isLaplacian_of_ae_eq hD lap, ?_⟩
  · have hb := eLpNorm_le_of_ae_bound (p := 2) (μ := μcell) (C := max U K)
      (f := ⇑D) D.continuous.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs (D x)).trans_le ((hDU x).trans (le_max_left _ _)))
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hb
  · rw [← ofReal_lpNorm hg]
    exact ENNReal.ofReal_le_ofReal (hgK.trans (le_max_right _ _))

end ThermalCrystals.Ground
