module

public import ThermalCrystals.Ground.ExteriorMultiplier
public import ThermalCrystals.Ground.TagCoordinates
public import ThermalCrystals.Ground.WeightedMask
public import ThermalCrystals.Ground.JointPotential
public import ThermalCrystals.Ground.TwoTagFixedSuccessorEquation
public import ThermalCrystals.Ground.TwoTagGaugedEnergyGraph

/-! # The equation of the column near two tags

The column, cut off near the two tags and gauged once in the second tag, is a column of finite
energy. Tested against columns that vanish near the holes it solves the column equation: its source
is the pole of the first tag, the change of the potential, a multiple of the column, and the drift
of the second tag (`weak_equation`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier Transport ColumnRegularity LiftRegularity

section Pairing

variable {S : Lattice} {n : ℕ} {s : Set (SectorConfig n)} [CompactSpace s] {J : Rep n}

/-- A multiplier on the exterior, paired with a column that the mask fixes. -/
theorem inner_exteriorMult (hJ : ∀ q ∉ s, J q = 0) (G : C(s, ℝ)) {V : SectorConfig n → ℝ}
    (eq : ∀ q : s, G q = V q.val) (f v : ColumnSpace' S n) (fixed : symbolMult S J v = v) :
    inner ℂ (exteriorMult S hJ G f) v =
      ∫ p, (V p.2.2.2 : ℂ) * (conj (f p) * v p) ∂twoTagColumnMeasure S n := by
  rw [L2.inner_def]
  have hv := symbolMult_ae J v
  rw [fixed] at hv
  refine integral_congr_ae ?_
  filter_upwards [symbolMult_ae (zeroExtension hJ G) f, hv] with p h h'
  rw [exteriorMult_apply, h]
  by_cases hp : p.2.2.2 ∈ s
  · rw [zeroExtension_of_mem hJ G hp, eq ⟨_, hp⟩]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    conv_rhs => rw [h']
    ring
  · have zero : v p = 0 := by rw [h', hJ _ hp, Complex.ofReal_zero, zero_mul]
    rw [zero, inner_zero_right, mul_zero, mul_zero]

end Pairing

section Algebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem inner_flip (x y : K) : (inner ℂ x y).re = (inner ℂ y x).re :=
  inner_re_symm (𝕜 := ℂ) x y

private theorem inner_real_smul (x y : K) (a : ℝ) :
    (inner ℂ (a • x) y).re = a * (inner ℂ x y).re := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

private theorem source_inner (E X D v : K) (A C e t : ℝ) :
    t + (inner ℂ X v).re - C * (inner ℂ E v).re + (inner ℂ v D).re - (inner ℂ v (A • E)).re -
        (inner ℂ v (e • E)).re =
      t - (inner ℂ (A • E + -X + (C + e) • E - D) v).re := by
  rw [inner_flip v D, inner_flip v (A • E), inner_flip v (e • E), inner_sub_left, inner_add_left,
    inner_add_left, inner_neg_left, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.neg_re,
    inner_real_smul, inner_real_smul, inner_real_smul]
  ring

end Algebra

section Assembly

attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : F →L[ℝ] H}

private theorem inner_column {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (f g : Column 6 V) : inner ℝ f g = ∫ z, (inner ℂ (f z) (g z)).re :=
  L2.inner_def (𝕜 := ℝ) f g

private theorem kinetic_eq (f g : Column 6 H) {raw : Euclid 6 → H}
    (h : ⇑f =ᵐ[(volume : Measure (Euclid 6))] raw) :
    (∫ z, inner ℂ (g z) (raw z)).re = inner ℝ f g := by
  have int : Integrable (fun z => inner ℂ (g z) (raw z)) (volume : Measure (Euclid 6)) :=
    (L2.integrable_inner (𝕜 := ℂ) g f).congr (h.mono fun z hz => congrArg (inner ℂ (g z)) hz)
  rw [inner_column]
  refine (integral_re int).symm.trans (integral_congr_ae ?_)
  filter_upwards [h] with z hz
  rw [← hz]
  exact inner_re_symm (𝕜 := ℂ) (g z) (f z)

private theorem re_split {a q d p m : ℂ} (h : a + q + d - p - m = 0) :
    a.re + (q + d - p - m).re = 0 := by
  rw [← Complex.add_re, ← Complex.zero_re, ← h]
  congr 1
  ring

/-- Four integrals over pairs of tags as one integral over the six-dimensional chart. -/
private theorem flat_integral {q d p m : Phys × Phys → ℂ} (hq : Integrable q volume)
    (hd : Integrable d volume) (hp : Integrable p volume) (hm : Integrable m volume) :
    Integrable (fun z : Euclid 6 => (q (jointTagCoords z)).re + (d (jointTagCoords z)).re -
      (p (jointTagCoords z)).re - (m (jointTagCoords z)).re) volume ∧
    ((∫ z, q z) + (∫ z, d z) - (∫ z, p z) - (∫ z, m z)).re =
      ∫ z : Euclid 6, ((q (jointTagCoords z)).re + (d (jointTagCoords z)).re -
        (p (jointTagCoords z)).re - (m (jointTagCoords z)).re) := by
  have total : Integrable (q + d - p - m) (volume : Measure (Phys × Phys)) :=
    ((hq.add hd).sub hp).sub hm
  refine ⟨(jointTagCoords_preserving.integrable_comp_of_integrable total).re, ?_⟩
  rw [← integral_add' hq hd, ← integral_sub' (hq.add hd) hp,
      ← integral_sub' ((hq.add hd).sub hp) hm]
  refine (integral_re total).symm.trans ?_
  exact (jointTagCoords_preserving.integral_comp
    jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding _).symm

private theorem kinetic_sum (w θ : energyGraph 6 I) {raw : Fin 6 → Euclid 6 → H}
    (hraw : ∀ j, ⇑(energyGradient I j w) =ᵐ[(volume : Measure (Euclid 6))] raw j) :
    ((2:ℂ)⁻¹ * (∑ j, ∫ z, inner ℂ (energyGradient I j θ z) (raw j z))).re =
      (1/2:ℝ) * ∑ j, inner ℝ (energyGradient I j w) (energyGradient I j θ) := by
  rw [show (2:ℂ)⁻¹ = ((1/2:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => kinetic_eq _ _ (hraw j))

attribute [local instance] GraphTransport.graphInner in
/-- The parts of the tested equation, read on the six-dimensional chart. -/
theorem weak_of_parts (w θ : energyGraph 6 I) {raw : Fin 6 → Euclid 6 → H}
    (hraw : ∀ j, ⇑(energyGradient I j w) =ᵐ[(volume : Measure (Euclid 6))] raw j)
    {q d p m : Phys × Phys → ℂ}
    (parts : Integrable q volume ∧ Integrable d volume ∧ Integrable p volume ∧ Integrable m volume ∧
      (2:ℂ)⁻¹ * (∑ j, ∫ z, inner ℂ (energyGradient I j θ z) (raw j z)) +
        (∫ z, q z) + (∫ z, d z) - (∫ z, p z) - (∫ z, m z) = 0)
    (Φ : Euclid 6 → H)
    (read : ∀ᵐ z ∂(volume : Measure (Euclid 6)), ∀ y, jointTagCoords.symm y = z →
      jointTagCoords z = y → (q y).re + (d y).re - (p y).re - (m y).re =
        (inner ℂ (energyTransverse I w z) (energyTransverse I θ z)).re -
          (inner ℂ (Φ z) (energyValue I θ z)).re) :
    inner ℝ w θ = ∫ z, (inner ℂ (Φ z) (energyValue I θ z)).re := by
  obtain ⟨hq, hd, hp, hm, signed⟩ := parts
  have real := re_split signed
  have flat := flat_integral hq hd hp hm
  rw [kinetic_sum w θ hraw, flat.2] at real
  have left : Integrable (fun z => (inner ℂ (energyTransverse I w z) (energyTransverse I θ z)).re)
      (volume : Measure (Euclid 6)) :=
    (L2.integrable_inner (𝕜 := ℂ) (energyTransverse I w) (energyTransverse I θ)).re
  have right := integral_sub left flat.1
  rw [energy_inner, inner_column, eq_neg_of_add_eq_zero_left real, ← sub_eq_add_neg, ← right]
  refine integral_congr_ae ?_
  filter_upwards [read] with z hz
  rw [hz _ (jointTagCoords.symm_apply_apply z) rfl, sub_sub_cancel]

end Assembly

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2
local notation "P" => Phys × Phys

/-- A two-hole mask vanishes outside the exterior of every smaller hole. -/
theorem twoHoleMaskRep_eq_zero (c R : Phys) {δ δ' : ℝ} (hδ : 0 < δ) (le : δ' ≤ δ)
    (q : SectorConfig nₛ) (hq : q ∉ HoleExterior M l hl c R δ') :
    twoHoleMaskRep (M := M) (hl := hl) c R δ q = 0 := by
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  have small : δ' / (l : ℝ) ≤ δ / (l : ℝ) := div_le_div_of_nonneg_right le lpos.le
  change ¬ ∀ i, 2 * (δ' / (l : ℝ)) ≤ dist (reducePosition S c) (q i).1 ∧
    2 * (δ' / (l : ℝ)) ≤ dist (reducePosition S R) (q i).1 at hq
  push Not at hq
  obtain ⟨i, hi⟩ := hq
  refine Finset.prod_eq_zero (Finset.mem_univ i) (twoHoleFactor_eq_zero_of_near
      (div_pos hδ lpos) ?_)
  by_cases h : 2 * (δ' / (l : ℝ)) ≤ dist (reducePosition S c) (q i).1
  · exact .inr ((hi h).trans_le (by linarith))
  · exact .inl ((lt_of_not_ge h).trans_le (by linarith))

section Form

variable {n : ℕ} {hN : M.q * l ^ 3 = n + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {X Y : Cell}
  {δ' C b : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ' C}
  {s : Set (SectorConfig n)} [CompactSpace s] {J : Rep n}

/-- The form at a displaced pair of tags is the inner product of the form space, plus the change of
the potential, minus the shift. -/
theorem regularForm_eq (mat : JointPotentialMatrix Q b) {z : P} (hz : ‖z‖ ≤ b)
    (hJ : ∀ q ∉ s, J q = 0) (G : C(s, ℝ))
    (value : ∀ q : s, G q = Γ.twoHolePotentialIncrement hN gr X Y z q.val) (u v : Q.Carrier)
    (fixed : symbolMult S J (Q.evaluation v) = Q.evaluation v) :
    (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
        z.1 z.2 (Q.evaluation u) (Q.evaluation v)).re =
      (inner ℂ u v).re + (inner ℂ (exteriorMult S hJ G (Q.evaluation u)) (Q.evaluation v)).re -
        C * (inner ℂ (Q.evaluation u) (Q.evaluation v)).re := by
  have jet := (mat.jets 0 Fin.elim0 z hz u v).2.1 rfl
  simp only [iteratedFDeriv_zero_apply] at jet
  rw [inner_exteriorMult hJ G value _ _ fixed, ← jet, referenceChartPair, twoHoleShiftedFormPair,
    Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- The regular form is real-linear in its first vector. -/
theorem regularForm_smul (z : P) (u v : ColumnSpace' S n) (a : ℝ) :
    Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
        z.1 z.2 (a • u) v =
      a * Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X)
        (twoHoleSiteCharge M l hl Y) z.1 z.2 u v := by
  have h := Γ.twoHoleShiftedFormPair_smul hN gr X Y 0 z.1 z.2 u v (a : ℂ) 1
  rw [twoHoleShiftedFormPair, twoHoleShiftedFormPair, Complex.ofReal_zero, zero_mul, zero_mul,
    add_zero, add_zero, one_smul, mul_one, Complex.conj_ofReal] at h
  exact h

/-- The regular form vanishes when its second vector is zero. -/
theorem regularForm_zero_right (z : P) (u : ColumnSpace' S n) :
    Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
      z.1 z.2 u 0 = 0 := by
  have h := Γ.twoHoleShiftedFormPair_smul hN gr X Y 0 z.1 z.2 u 0 1 0
  rw [twoHoleShiftedFormPair, twoHoleShiftedFormPair, Complex.ofReal_zero, zero_mul, zero_mul,
    add_zero, add_zero, one_smul, mul_zero, zero_mul, zero_smul] at h
  exact h

/-- The terms of the tested equation at one pair of tags. -/
theorem source_eq (mat : JointPotentialMatrix Q b) {z : P} (hz : ‖z‖ ≤ b)
    (hJ : ∀ q ∉ s, J q = 0) (G : C(s, ℝ))
    (value : ∀ q : s, G q = Γ.twoHolePotentialIncrement hN gr X Y z q.val) (u v : Q.Carrier)
    (fixed : symbolMult S J (Q.evaluation v) = Q.evaluation v) {f D : ColumnSpace' S n} {a A e : ℝ}
    (hu : Q.evaluation u = a • f) :
    (a • conj (Γ.twoHoleRegularFormPair hN gr X Y (twoHoleSiteCharge M l hl X)
        (twoHoleSiteCharge M l hl Y) z.1 z.2 f (Q.evaluation v))).re +
      (inner ℂ (Q.evaluation v) D).re - (inner ℂ (Q.evaluation v) (A • Q.evaluation u)).re -
        (inner ℂ (Q.evaluation v) (e • Q.evaluation u)).re =
      (inner ℂ u v).re - (inner ℂ (A • Q.evaluation u + (-exteriorMult S hJ G) (Q.evaluation u) +
        (C + e) • Q.evaluation u - D) (Q.evaluation v)).re := by
  have form := Γ.regularForm_eq mat hz hJ G value u v fixed
  rw [hu, regularForm_smul, Complex.re_ofReal_mul, ← hu] at form
  rw [Complex.smul_re, Complex.conj_re, smul_eq_mul, form]
  exact source_inner _ _ _ _ _ _ _ _

end Form

section Rows

variable (hn : 2 ≤ M.q * l ^ 3)
  (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
    ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (c R : Phys)
  (cut : FieldTagCutoffs (Λ.supercell l hl)) (z : Phys × Phys)

private theorem pair_lift :
    ((Λ.supercell l hl).lift id (z.1 + c), (Λ.supercell l hl).lift id (z.2 + R)) =
      (reducePosition S c + greenProjection S z.1, reducePosition S R + greenProjection S z.2) := by
  change (reducePosition S (z.1 + c), reducePosition S (z.2 + R)) = _
  simp only [reducePosition_eq_greenProjection, greenProjection_add, add_comm]

/-- The cut column in the second tag. -/
theorem chartYSlice_eq :
    Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (z.1 + c) z.2 =
      (cut.χ (z.1 + c) * cut.η (z.2 + R)) •
        T (Γ.twoColumn hn (reducePosition S c + greenProjection S z.1, reducePosition S R +
            greenProjection S z.2)) := by
  rw [Γ.twoColumn_eq_twoLevelColumn hn, ← pair_lift (hl := hl) c R z]
  exact T.map_smul_of_tower _ _

/-- The gradient of the cut column in the second tag, where the cutoff is constant. -/
theorem chartYSliceD_eq (hy : cut.η =ᶠ[𝓝 (z.2 + R)] fun _ => 1) (k : Fin 3) :
    Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ (z.1 + c) k z.2 =
      (cut.χ (z.1 + c) * cut.η (z.2 + R)) •
        T (Γ.twoColumnGradSecond hn k
          (reducePosition S c + greenProjection S z.1, reducePosition S R + greenProjection S z.2)) := by
  have flat : gradientComponent cut.η k (z.2 + R) = 0 := by
    change gradient cut.η (z.2 + R) k = 0
    rw [hy.gradient_eq, gradient_fun_const]
    rfl
  have zero : Γ.chartYSlice hn T R cut.χ (gradientComponent cut.η k) Γ.cell.ψ (z.1 + c) z.2 = 0 := by
    change T ((cut.χ (z.1 + c) * gradientComponent cut.η k (z.2 + R)) • _) = 0
    rw [flat, mul_zero, zero_smul, map_zero]
  change Γ.chartYSlice hn T R cut.χ (gradientComponent cut.η k) Γ.cell.ψ (z.1 + c) z.2 +
    Γ.chartYSlice hn T R cut.χ cut.η (secondTagGradient hn Γ.cell.ψ k) (z.1 + c) z.2 = _
  rw [zero, zero_add, ← pair_lift (hl := hl) c R z]
  exact T.map_smul_of_tower _ _

/-- The drift of the second tag, read from the gradient of the gauged column. -/
theorem drift_eq {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (T : K →L[ℂ] K)
    (ζ m : ℝ) {u f : Phys → K} {du df : Fin 3 → Phys → K} (y : Phys) (hf : f y = m • T (u y))
    (hd : ∀ k, df k y = m • T (du k y)) :
    m • T (ζ • ∑ k, cuspDirection k y • cuspGaugeD ζ u du k y) =
      ζ • ∑ k, (y k / ‖y‖) • cuspGaugeD ζ f df k y := by
  rw [T.map_smul_of_tower, map_sum, smul_comm, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [T.map_smul_of_tower, smul_comm]
  refine congrArg _ ?_
  rw [cuspGaugeD, cuspGaugeD, hf, hd, map_add, T.map_smul_of_tower, T.map_smul_of_tower,
    T.map_smul_of_tower]
  module

end Rows

end GroundCell

end ThermalCrystals.Ground
