module

public import ThermalCrystals.Ground.GaussianMass
public import ThermalCrystals.KatoLp

/-!
# Calculus of the Gaussian mass of a tagged column

The periodic column density has finite mass on each lattice cell.  A shifted Gaussian lattice
sum therefore dominates every Gaussian moment used here.  This gives finiteness, positivity, and
differentiation under the integral sign for the Gaussian mass.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The nonnegative part of the distance after allowing for the center shift. -/
def gaussShift (b : ℝ) (k : ℤ) : ℝ := max (|(k : ℝ)| - b) 0

theorem summable_gaussShift {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Summable fun k : ℤ => Real.exp (-(a * gaussShift b k ^ 2)) := by
  let B : ℤ := ⌈b⌉
  let s := Finset.Icc (-2 * B) (2 * B)
  have hB : b ≤ (B : ℝ) := Int.le_ceil _
  have hfin : Summable fun k : ℤ => if k ∈ s then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := s) fun _ hk => ite_eq_right hk
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    ((summable_exp_neg_mul_int_sq (a := a / 4) (by positivity)).add hfin)
  by_cases hk : k ∈ s
  · have hle : Real.exp (-(a * gaussShift b k ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le (sq_nonneg _)))
    simp only [hk, ite_true]
    exact hle.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  · have hk' : k < -2 * B ∨ 2 * B < k := by
      simp only [s, Finset.mem_Icc, not_and, not_le] at hk
      omega
    have habs : 2 * b ≤ |(k : ℝ)| := by
      rcases hk' with hk' | hk'
      · have hkr : (k : ℝ) < 0 := by
          have hB0 : (0 : ℝ) ≤ B := by exact_mod_cast Int.ceil_nonneg hb
          have hB0int : 0 ≤ B := Int.ceil_nonneg hb
          exact_mod_cast (show k < 0 by omega)
        rw [abs_of_neg hkr]
        have hk2 : (2 * B : ℤ) ≤ -k := by omega
        have hk2r : ((2 * B : ℤ) : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hk2
        push_cast at hk2r
        linarith
      · have hkr : (0 : ℝ) < (k : ℝ) := by
          have hB0 : (0 : ℝ) ≤ B := by exact_mod_cast Int.ceil_nonneg hb
          have hB0int : 0 ≤ B := Int.ceil_nonneg hb
          exact_mod_cast (show 0 < k by omega)
        rw [abs_of_pos hkr]
        have hk2 : (2 * B : ℤ) ≤ k := by omega
        have hk2r : ((2 * B : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        push_cast at hk2r
        linarith
    have hshift : gaussShift b k = |(k : ℝ)| - b := max_eq_left (by linarith)
    have hsq : (k : ℝ) ^ 2 / 4 ≤ gaussShift b k ^ 2 := by
      rw [hshift]
      have hhalf : |(k : ℝ)| / 2 ≤ |(k : ℝ)| - b := by linarith
      have hpow := pow_le_pow_left₀ (show 0 ≤ |(k : ℝ)| / 2 by positivity) hhalf 2
      calc
        (k : ℝ) ^ 2 / 4 = |(k : ℝ)| ^ 2 / 4 := by rw [sq_abs]
        _ = (|(k : ℝ)| / 2) ^ 2 := by ring
        _ ≤ (|(k : ℝ)| - b) ^ 2 := hpow
    simp only [hk, ite_false, add_zero]
    apply Real.exp_le_exp.2
    nlinarith

/-- A bound on the displacement of the Gaussian center in lattice coordinates. -/
def gaussCenterBound (L : Lattice) (c : Phys) : ℝ :=
  1 + ∑ i : Fin 3, |toCoord L c i|

theorem gaussCenterBound_nonneg (L : Lattice) (c : Phys) : 0 ≤ gaussCenterBound L c := by
  unfold gaussCenterBound
  positivity

/-- A product Gaussian majorizing the weight on a translated lattice cell. -/
def gaussCellMajorant (L : Lattice) (c : Phys) (r : ℝ) (m : Fin 3 → ℤ) : ℝ :=
  ∏ i : Fin 3, Real.exp (-((6 * (invCoordLip L + 1) ^ 2 * r ^ 2)⁻¹ *
    gaussShift (gaussCenterBound L c) (m i) ^ 2))

theorem summable_gaussCellMajorant (L : Lattice) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Summable (gaussCellMajorant L c r) := by
  have hK : 0 < invCoordLip L + 1 := by
    have := invCoordLip_nonneg L
    linarith
  let a := (6 * (invCoordLip L + 1) ^ 2 * r ^ 2)⁻¹
  have ha : 0 < a := by positivity
  let f : ℤ → ℝ := fun k => Real.exp (-(a * gaussShift (gaussCenterBound L c) k ^ 2))
  have h1 : Summable f := summable_gaussShift ha (gaussCenterBound_nonneg L c)
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * f p.2.1 * f p.2.2 := by
    simpa [mul_assoc] using h1.mul_of_nonneg h23 (fun _ => (Real.exp_pos _).le)
      (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hsum : Summable fun n : Fin 3 → ℤ => f (n 0) * f (n 1) * f (n 2) :=
    (fin3IntEquivProd.summable_iff
      (f := fun p : ℤ × (ℤ × ℤ) => f p.1 * f p.2.1 * f p.2.2)).mpr h123
  refine hsum.congr fun n => ?_
  simp only [gaussCellMajorant, a, f, Fin.prod_univ_three]

theorem gaussKernel_le_gaussCellMajorant (L : Lattice) (c : Phys) {r : ℝ} (hr : 0 < r)
    (m : Fin 3 → ℤ) {y : Phys} (hy : y ∈ fromCoord L '' cellCube m) :
    gaussKernel r (y - c) ≤ gaussCellMajorant L c r m := by
  obtain ⟨θ, hθ, rfl⟩ := hy
  have hcoord (i : Fin 3) : |θ i - toCoord L c i| ≤
      (invCoordLip L + 1) * ‖fromCoord L θ - c‖ := by
    have h := abs_toCoord_sub_le L (fromCoord L θ) c i
    rw [toCoord_fromCoord] at h
    simpa [dist_eq_norm] using h.trans (mul_le_mul_of_nonneg_right
      (by linarith [invCoordLip_nonneg L]) dist_nonneg)
  have hshift (i : Fin 3) : gaussShift (gaussCenterBound L c) (m i) ≤
      (invCoordLip L + 1) * ‖fromCoord L θ - c‖ := by
    have hθi := hθ i
    have hsub : |(m i : ℝ) - θ i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hθi.1, hθi.2]
    have htri : |(m i : ℝ) - toCoord L c i| ≤
        |(m i : ℝ) - θ i| + |θ i - toCoord L c i| := by
      convert abs_add_le ((m i : ℝ) - θ i) (θ i - toCoord L c i) using 1;
        congr 1; ring
    have hc : |toCoord L c i| ≤ ∑ j : Fin 3, |toCoord L c j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (toCoord L c j)) (Finset.mem_univ i)
    have hm : |(m i : ℝ)| - gaussCenterBound L c ≤ |θ i - toCoord L c i| := by
      have habs := abs_sub_abs_le_abs_sub (m i : ℝ) (toCoord L c i)
      unfold gaussCenterBound
      linarith
    exact max_le (hm.trans (hcoord i))
      (mul_nonneg (by linarith [invCoordLip_nonneg L]) (norm_nonneg _))
  have hsum : ∑ i : Fin 3, gaussShift (gaussCenterBound L c) (m i) ^ 2 ≤
      3 * (invCoordLip L + 1) ^ 2 * ‖fromCoord L θ - c‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin 3, ((invCoordLip L + 1) * ‖fromCoord L θ - c‖) ^ 2 := by
        apply Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (le_max_right _ _) (hshift i) 2
      _ = _ := by simp; ring
  let a := (6 * (invCoordLip L + 1) ^ 2 * r ^ 2)⁻¹
  have hK : 0 < invCoordLip L + 1 := by
    have := invCoordLip_nonneg L
    linarith
  have ha : 0 < a := by positivity
  have hid : a * (3 * (invCoordLip L + 1) ^ 2 * ‖fromCoord L θ - c‖ ^ 2) =
      ‖fromCoord L θ - c‖ ^ 2 / (2 * r ^ 2) := by
    dsimp [a]
    field_simp
    ring
  rw [gaussKernel, gaussCellMajorant, ← Real.exp_sum]
  apply Real.exp_le_exp.2
  calc
    -(‖fromCoord L θ - c‖ ^ 2) / (2 * r ^ 2) =
        -(a * (3 * (invCoordLip L + 1) ^ 2 * ‖fromCoord L θ - c‖ ^ 2)) := by rw [hid, neg_div]
    _ ≤ -(a * ∑ i : Fin 3, gaussShift (gaussCenterBound L c) (m i) ^ 2) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hsum ha.le)
    _ = ∑ i : Fin 3, -(a * gaussShift (gaussCenterBound L c) (m i) ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_neg_distrib]

private theorem cellIntegral_lift_ofReal (L : Lattice) (m : Fin 3 → ℤ) {ρ : Cell → ℝ}
    (hρ : Measurable ρ) :
    ∫⁻ y in fromCoord L '' cellCube m, L.lift (fun θ => ENNReal.ofReal (ρ θ)) y =
      ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂cellMeasure L := by
  calc
    _ = ENNReal.ofReal |L.A.det| * ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂μcell :=
      setLIntegral_lift_cellImage L m (ENNReal.measurable_ofReal.comp hρ)
    _ = _ := by rw [cellMeasure, lintegral_smul_measure, smul_eq_mul, Lattice.vol]

private theorem lintegral_gauss_shifted_ofReal_lt_top (L : Lattice) (c : Phys) {r : ℝ}
    (hr : 0 < r) {ρ : Cell → ℝ} (hρ : Measurable ρ)
    (hfin : ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂cellMeasure L < ∞) :
    ∫⁻ x : Phys, ENNReal.ofReal (gaussKernel r x) * L.lift (fun θ => ENNReal.ofReal (ρ θ)) (c + x) < ∞ := by
  let f : Phys → ℝ≥0∞ := fun y => ENNReal.ofReal (gaussKernel r (y - c)) *
    L.lift (fun θ => ENNReal.ofReal (ρ θ)) y
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (by fun_prop [gaussKernel])).mul
      ((ENNReal.measurable_ofReal.comp hρ).comp (measurable_liftId L))
  have hmp : MeasurePreserving (fun x : Phys => c + x) volume volume :=
    measurePreserving_add_left volume c
  have hfc : (fun x : Phys => ENNReal.ofReal (gaussKernel r x) *
      L.lift (fun θ => ENNReal.ofReal (ρ θ)) (c + x)) = fun x => f (c + x) := by
    funext x
    simp [f]
  rw [hfc, hmp.lintegral_comp hf]
  have hcover : (univ : Set Phys) = ⋃ m : Fin 3 → ℤ, fromCoord L '' cellCube m := by
    ext y
    simp only [mem_univ, mem_iUnion, true_iff]
    refine ⟨fun i => ⌈toCoord L y i⌉ - 1, toCoord L y, fun i => ?_, fromCoord_toCoord L y⟩
    have h1 : toCoord L y i ≤ (⌈toCoord L y i⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈toCoord L y i⌉ : ℝ) - 1 < toCoord L y i := by
      linarith [Int.ceil_lt_add_one (toCoord L y i)]
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [← setLIntegral_univ, hcover,
    lintegral_iUnion (fun m => measurableSet_cellImage L m) (pairwiseDisjoint_cellImage L)]
  calc
    (∑' m, ∫⁻ y in fromCoord L '' cellCube m, f y) ≤
        ∑' m, ENNReal.ofReal (gaussCellMajorant L c r m) *
          ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂cellMeasure L := by
      apply tsum_le_tsum fun m => ?_
      calc
        (∫⁻ y in fromCoord L '' cellCube m, f y) ≤
            ∫⁻ y in fromCoord L '' cellCube m, ENNReal.ofReal (gaussCellMajorant L c r m) *
              L.lift (fun θ => ENNReal.ofReal (ρ θ)) y := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (measurableSet_cellImage L m)] with y hy
          have hk := gaussKernel_le_gaussCellMajorant L c hr m hy
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hk) _
        _ = ENNReal.ofReal (gaussCellMajorant L c r m) *
              ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂cellMeasure L := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            cellIntegral_lift_ofReal L m hρ]
    _ = (∑' m, ENNReal.ofReal (gaussCellMajorant L c r m)) *
          ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂cellMeasure L := ENNReal.tsum_mul_right
    _ < ∞ := ENNReal.mul_lt_top (summable_gaussCellMajorant L c hr).tsum_ofReal_lt_top hfin

private theorem lintegral_gauss_shifted_ofReal_pos (L : Lattice) (c : Phys) (r : ℝ)
    {ρ : Cell → ℝ} (hρ : Measurable ρ)
    (hpos : ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂cellMeasure L ≠ 0) :
    ∫⁻ x : Phys, ENNReal.ofReal (gaussKernel r x) * L.lift (fun θ => ENNReal.ofReal (ρ θ)) (c + x) ≠ 0 := by
  let f : Phys → ℝ≥0∞ := fun y => ENNReal.ofReal (gaussKernel r (y - c)) *
    L.lift (fun θ => ENNReal.ofReal (ρ θ)) y
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (by fun_prop [gaussKernel])).mul
      ((ENNReal.measurable_ofReal.comp hρ).comp (measurable_liftId L))
  have hmp : MeasurePreserving (fun x : Phys => c + x) volume volume :=
    measurePreserving_add_left volume c
  have hfc : (fun x : Phys => ENNReal.ofReal (gaussKernel r x) *
      L.lift (fun θ => ENNReal.ofReal (ρ θ)) (c + x)) = fun x => f (c + x) := by
    funext x
    simp [f]
  rw [hfc, hmp.lintegral_comp hf]
  intro hzero
  have hae : f =ᵐ[volume] 0 := (lintegral_eq_zero_iff hf).1 hzero
  have hcell : ∫⁻ y in fromCoord L '' cellCube 0, L.lift (fun θ => ENNReal.ofReal (ρ θ)) y = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_of_ae hae] with y hy
    have hk : ENNReal.ofReal (gaussKernel r (y - c)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (gaussKernel_pos _ _)).ne'
    exact (mul_eq_zero.1 hy).resolve_left hk
  rw [cellIntegral_lift_ofReal L 0 hρ] at hcell
  exact hpos hcell

private theorem integrable_gauss_shifted (L : Lattice) (c : Phys) {r : ℝ} (hr : 0 < r)
    {ρ : Cell → ℝ} (hρ : Measurable ρ) (hρ0 : ∀ θ, 0 ≤ ρ θ)
    (hfin : ∫⁻ θ, ENNReal.ofReal (ρ θ) ∂cellMeasure L < ∞) :
    Integrable (fun x : Phys => gaussKernel r x * L.lift ρ (c + x)) volume := by
  have hρlift : Measurable fun x : Phys => L.lift ρ (c + x) :=
    hρ.comp ((measurable_liftId L).comp (measurable_const.add measurable_id))
  have hk : Measurable (fun x : Phys => gaussKernel r x) := by fun_prop [gaussKernel]
  have hm : Measurable (fun x : Phys => gaussKernel r x * L.lift ρ (c + x)) := hk.mul hρlift
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (μ := volume) (ae_of_all _ fun x =>
    mul_nonneg (gaussKernel_pos r x).le (hρ0 _))).2
  simp only [ENNReal.ofReal_mul (gaussKernel_pos _ _).le]
  change (∫⁻ x : Phys, ENNReal.ofReal (gaussKernel r x) *
    L.lift (fun θ => ENNReal.ofReal (ρ θ)) (c + x)) < ∞
  exact lintegral_gauss_shifted_ofReal_lt_top L c hr hρ hfin

theorem hasDerivAt_gaussKernel (x : Phys) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => gaussKernel s x) (‖x‖ ^ 2 / r ^ 3 * gaussKernel r x) r := by
  have hden : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * r) r := by
    convert (hasDerivAt_const r (2 : ℝ)).mul (hasDerivAt_pow 2 r) using 1; ring
  have harg : HasDerivAt (fun s : ℝ => -(‖x‖ ^ 2) / (2 * s ^ 2)) (‖x‖ ^ 2 / r ^ 3) r := by
    convert (hasDerivAt_const r (-(‖x‖ ^ 2))).div hden (by positivity) using 1
    field_simp [hr.ne']
    ring
  simpa only [gaussKernel, mul_comm] using harg.exp

theorem norm_gaussKernel_deriv_le {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (r / 2) (2 * r))
    (x : Phys) : ‖‖x‖ ^ 2 / s ^ 3 * gaussKernel s x‖ ≤ (8 / r) * gaussKernel (4 * r) x := by
  have hs0 : 0 < s := by linarith [hs.1]
  let q := ‖x‖ ^ 2
  let u := q / (4 * s ^ 2)
  have hu : u * Real.exp (-u) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one u).trans (Real.exp_le_one_iff.2 (by norm_num))
  have hid : q / s ^ 3 * gaussKernel s x =
      (4 / s) * (u * Real.exp (-u)) * Real.exp (-q / (4 * s ^ 2)) := by
    rw [gaussKernel]
    change q / s ^ 3 * Real.exp (-q / (2 * s ^ 2)) = _
    have hexp : Real.exp (-q / (2 * s ^ 2)) =
        Real.exp (-u) * Real.exp (-q / (4 * s ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [u]
      ring
    rw [hexp]
    dsimp [u]
    field_simp [hs0.ne']
  have htail : Real.exp (-q / (4 * s ^ 2)) ≤ gaussKernel (4 * r) x := by
    rw [gaussKernel]
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have hsq : s ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hs0.le hs.2.le 2
    nlinarith
  have hc : 4 / s ≤ 8 / r := (div_le_div_iff₀ hs0 hr).2 (by nlinarith [hs.1])
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (gaussKernel_pos _ _).le), hid]
  calc
    (4 / s) * (u * Real.exp (-u)) * Real.exp (-q / (4 * s ^ 2)) ≤
        (4 / s) * 1 * gaussKernel (4 * r) x := by gcongr
    _ ≤ (8 / r) * gaussKernel (4 * r) x := by
      gcongr
      · exact (gaussKernel_pos _ _).le
      · simpa using hc

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The real density obtained by squaring the norm of the tagged column. -/
private def realColumnDensity (E : GroundCell M l hl) : Cell → ℝ := fun y => ‖E.column y‖ ^ 2

private theorem measurable_realColumnDensity (E : GroundCell M l hl) :
    Measurable (realColumnDensity E) :=
  (E.column_stronglyMeasurable.norm.pow 2).measurable

private theorem ofReal_realColumnDensity (E : GroundCell M l hl) (y : Cell) :
    ENNReal.ofReal (realColumnDensity E y) = ‖E.column y‖ₑ ^ 2 := by
  rw [realColumnDensity, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem ofReal_lift_realColumnDensity (E : GroundCell M l hl) (x : Phys) :
    ENNReal.ofReal ((Λ.supercell l hl).lift (realColumnDensity E) x) =
      (Λ.supercell l hl).lift (fun y => ‖E.column y‖ₑ ^ 2) x :=
  ofReal_realColumnDensity E ((Λ.supercell l hl).lift id x)

private theorem lintegral_realColumnDensity (E : GroundCell M l hl) :
    ∫⁻ θ, ENNReal.ofReal (realColumnDensity E θ) ∂cellMeasure (Λ.supercell l hl) =
      (M.q * l ^ 3 : ℕ) := by
  simpa only [ofReal_realColumnDensity] using E.lintegral_column_one

/-- The Gaussian mass is finite at every positive radius. -/
theorem gaussMass_lt_top (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    E.gaussMass c r < ∞ := by
  rw [gaussMass]
  simpa only [ofReal_realColumnDensity] using
    lintegral_gauss_shifted_ofReal_lt_top (Λ.supercell l hl) c hr
      (measurable_realColumnDensity E) (by rw [lintegral_realColumnDensity]; exact ENNReal.natCast_lt_top _)

/-- The Gaussian mass is strictly positive: the tagged column has total mass `N > 0`. -/
theorem gaussMass_pos (E : GroundCell M l hl) (c : Phys) (r : ℝ) : 0 < E.gaussMass c r := by
  rw [gaussMass]
  apply pos_iff_ne_zero.2
  simpa only [ofReal_realColumnDensity] using
    lintegral_gauss_shifted_ofReal_pos (Λ.supercell l hl) c r
      (measurable_realColumnDensity E)
      (by
        rw [lintegral_realColumnDensity]
        have hN : 0 < M.q * l ^ 3 := Nat.mul_pos M.q_pos (pow_pos (by omega) 3)
        exact_mod_cast hN.ne')

private theorem gaussMass_toReal_eq (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    (E.gaussMass c r).toReal = ∫ x : Phys, gaussKernel r x *
      (Λ.supercell l hl).lift (realColumnDensity E) (c + x) := by
  have hfin : ∫⁻ θ, ENNReal.ofReal (realColumnDensity E θ) ∂cellMeasure (Λ.supercell l hl) < ∞ := by
    rw [lintegral_realColumnDensity]
    exact ENNReal.natCast_lt_top _
  have hint := integrable_gauss_shifted (Λ.supercell l hl) c hr
    (measurable_realColumnDensity E) (fun y => sq_nonneg ‖E.column y‖) hfin
  have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x =>
    mul_nonneg (gaussKernel_pos r x).le (sq_nonneg ‖E.column _‖))
  have hof' : ENNReal.ofReal (∫ x : Phys, gaussKernel r x *
      (Λ.supercell l hl).lift (realColumnDensity E) (c + x)) = E.gaussMass c r := by
    rw [gaussMass]
    simpa only [ENNReal.ofReal_mul (gaussKernel_pos _ _).le,
      ofReal_lift_realColumnDensity] using hof
  calc
    (E.gaussMass c r).toReal = (ENNReal.ofReal (∫ x : Phys, gaussKernel r x *
        (Λ.supercell l hl).lift (realColumnDensity E) (c + x))).toReal :=
      congrArg ENNReal.toReal hof'.symm
    _ = _ := ENNReal.toReal_ofReal (integral_nonneg fun x =>
      mul_nonneg (gaussKernel_pos r x).le (sq_nonneg ‖E.column _‖))

/-- Differentiation of the real Gaussian mass under the integral sign. -/
theorem hasDerivAt_gaussMass (E : GroundCell M l hl) (c : Phys) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => (E.gaussMass c s).toReal)
      (∫ x : Phys, (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => ‖E.column y‖ ^ 2) (c + x)) r := by
  let S := Λ.supercell l hl
  have hρ0 : ∀ θ, 0 ≤ realColumnDensity E θ := fun θ => sq_nonneg _
  have hfin : ∫⁻ θ, ENNReal.ofReal (realColumnDensity E θ) ∂cellMeasure S < ∞ := by
    rw [lintegral_realColumnDensity]
    exact ENNReal.natCast_lt_top _
  have hint (t : ℝ) (ht : 0 < t) : Integrable (fun x : Phys => gaussKernel t x *
      S.lift (realColumnDensity E) (c + x)) volume :=
    integrable_gauss_shifted S c ht (measurable_realColumnDensity E) hρ0 hfin
  have hρlift : Measurable fun x : Phys => S.lift (realColumnDensity E) (c + x) :=
    (measurable_realColumnDensity E).comp
      ((measurable_liftId S).comp (measurable_const.add measurable_id))
  have hFmeas (t : ℝ) : AEStronglyMeasurable (fun x : Phys => gaussKernel t x *
      S.lift (realColumnDensity E) (c + x)) volume := by
    have hk : Measurable (fun x : Phys => gaussKernel t x) := by fun_prop [gaussKernel]
    exact (hk.mul hρlift).aestronglyMeasurable
  have hF'meas : AEStronglyMeasurable (fun x : Phys => (‖x‖ ^ 2 / r ^ 3) * gaussKernel r x *
      S.lift (realColumnDensity E) (c + x)) volume := by
    have hk : Measurable (fun x : Phys => gaussKernel r x) := by fun_prop [gaussKernel]
    have hc : Measurable (fun x : Phys => ‖x‖ ^ 2 / r ^ 3) := by fun_prop
    exact ((hc.mul hk).mul hρlift).aestronglyMeasurable
  have hbound : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      ‖(‖x‖ ^ 2 / s ^ 3) * gaussKernel s x * S.lift (realColumnDensity E) (c + x)‖ ≤
        (8 / r) * (gaussKernel (4 * r) x * S.lift (realColumnDensity E) (c + x)) := by
    apply ae_of_all
    intro x s hs
    have hd : ‖S.lift (realColumnDensity E) (c + x)‖ =
        S.lift (realColumnDensity E) (c + x) :=
      Real.norm_of_nonneg (hρ0 (S.lift id (c + x)))
    calc
      _ = ‖‖x‖ ^ 2 / s ^ 3 * gaussKernel s x‖ * S.lift (realColumnDensity E) (c + x) := by
        rw [norm_mul, hd]
      _ ≤ ((8 / r) * gaussKernel (4 * r) x) * S.lift (realColumnDensity E) (c + x) :=
        mul_le_mul_of_nonneg_right (norm_gaussKernel_deriv_le hr hs x) (hρ0 _)
      _ = _ := by ring
  have hdiff : ∀ᵐ x : Phys, ∀ s ∈ Ioo (r / 2) (2 * r),
      HasDerivAt (fun t => gaussKernel t x * S.lift (realColumnDensity E) (c + x))
        ((‖x‖ ^ 2 / s ^ 3) * gaussKernel s x * S.lift (realColumnDensity E) (c + x)) s := by
    apply ae_of_all
    intro x s hs
    exact (hasDerivAt_gaussKernel x (by linarith [hs.1])).mul_const _
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (x : Phys) => gaussKernel t x * S.lift (realColumnDensity E) (c + x))
    (F' := fun (t : ℝ) (x : Phys) => (‖x‖ ^ 2 / t ^ 3) * gaussKernel t x *
      S.lift (realColumnDensity E) (c + x))
    (x₀ := r) (s := Ioo (r / 2) (2 * r))
    (bound := fun x : Phys => (8 / r) *
      (gaussKernel (4 * r) x * S.lift (realColumnDensity E) (c + x)))
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall hFmeas) (hint r hr)
    hF'meas hbound ((hint (4 * r) (by positivity)).const_mul (8 / r)) hdiff
  apply hD.2.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show r / 2 < r by linarith) (show r < 2 * r by linarith)] with s hs
  exact gaussMass_toReal_eq E c (by linarith [hs.1])

end GroundCell
end ThermalCrystals.Ground
