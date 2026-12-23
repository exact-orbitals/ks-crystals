module

public import ThermalCrystals.Ground.OneHoleHeldForm
public import ThermalCrystals.Ground.NuclearCutoffLoss
public import ThermalCrystals.Ground.ColumnChartKernel
public import ThermalCrystals.Ground.ColumnChartGradient
public import ThermalCrystals.Ground.ColumnChartEquation

/-! The remaining-count-weighted selected spectator has a weak gradient obtained from the gradient
of the state in the selected electron. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting

namespace NuclearSelection

variable {S : Lattice} {n m : ℕ}

/-- Use the sector representatives for scalar integration by parts. -/
private def raw (hn : n = m + 1) (v : ColumnSpace S n) (θ : Cell) (p : TwoColumnIndex m) : ℂ :=
  (Real.sqrt n : ℂ) * columnSlice v p.1 p.2.1 (tagJoin hn ((θ, p.2.2.1), p.2.2.2))

private theorem selection_data (hn : n = m + 1) (v : ColumnSpace S n) :
    StronglyMeasurable (uncurry (raw hn v)) ∧
    MemLp (uncurry (raw hn v)) 2 ((cellMeasure S).prod (twoTagColumnMeasure S m)) ∧
    curryL2 (twoTagColumnMeasure S m) (raw hn v) =ᵐ[cellMeasure S] holdOneMoreL2 S hn v := by
  let F (p : ColumnIndex n) := columnSlice v p.1 p.2.1 p.2.2
  have hm : Measurable F := measurable_from_prod_countable_right fun k =>
    measurable_from_prod_countable_right fun σ =>
      (Lp.stronglyMeasurable (columnSlice v k σ)).measurable
  have hr : StronglyMeasurable (uncurry (raw hn v)) :=
    stronglyMeasurable_const.mul (hm.comp (measurable_holdOneMore hn)).stronglyMeasurable
  have hf : StronglyMeasurable (uncurry (holdOneMoreFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_holdOneMore hn))
  have hF : F =ᵐ[columnMeasure S n] ⇑v := by
    apply ae_columnMeasure_iff.mpr
    exact columnSlice_ae v
  have hslice : ∀ᵐ θ ∂cellMeasure S,
      raw hn v θ =ᵐ[twoTagColumnMeasure S m] holdOneMoreFun S hn v θ := by
    filter_upwards [ae_holdOneMore (S := S) hn hF] with θ he
    exact he.mono fun p hp => congrArg ((Real.sqrt n : ℂ) * ·) hp
  have heq : uncurry (raw hn v) =ᵐ[(cellMeasure S).prod (twoTagColumnMeasure S m)]
      uncurry (holdOneMoreFun S hn v) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hr.measurable hf.measurable)).mpr hslice
  refine ⟨hr, ?_, ?_⟩
  · refine MemLp.ae_eq heq.symm ?_
    apply (memLp_two_iff_lintegral hf.aestronglyMeasurable).mpr
    rw [lintegral_eNorm_sq_holdOneMoreFun S hn v]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
      (ENNReal.pow_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top))
  · filter_upwards [hslice, ae_memLp_holdOneMoreFun S hn v] with θ he hv
    exact Lp.ext (((coeFn_curryL2 (hv.ae_eq he.symm)).trans he).trans (coeFn_curryL2 hv).symm)

private theorem cutoff_weak (hn : n = m + 1) (v : ColumnSpace S n)
    (D : Fin 3 → ColumnSpace S n)
    (hv : ∀ k σ, sectorMemH1 S (columnSlice v k σ))
    (hD : ∀ a k σ, columnSlice (D a) k σ =
      hardySectorGradient S (columnSlice v k σ) (tagIndex hn) a)
    (b : Fin 3 → ℝ) (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (compact : HasCompactSupport χ) (inside : tsupport χ ⊆ hardyChartRegion S b) :
    HasHilbertWeakGradient (fun x => χ x • holdOneMoreL2 S hn v (reducePosition S x))
      (fun a x => gradient χ x a • holdOneMoreL2 S hn v (reducePosition S x) +
        χ x • holdOneMoreL2 S hn (D a) (reducePosition S x)) := by
  have h := selection_data hn v
  have g (a) := selection_data hn (D a)
  have key : HasHilbertWeakGradient
      (fun x => χ x • curryL2 (twoTagColumnMeasure S m) (raw hn v) (S.lift id x))
      (fun a x => gradient χ x a • curryL2 (twoTagColumnMeasure S m) (raw hn v) (S.lift id x) +
        χ x • curryL2 (twoTagColumnMeasure S m) (raw hn (D a)) (S.lift id x)) := by
    refine ColumnChart.weakGradient_of_entries (ν := twoTagColumnMeasure S m) S b χ smooth compact inside
      (raw hn v) (fun a => raw hn (D a)) h.1 (fun a => (g a).1) h.2.1
      (fun a => (g a).2.1) ?_
    refine ae_columnMeasure' fun k => ae_prod_of_forall_countable fun σ => ?_
    simp only [raw, hD]
    exact ColumnChart.weighted_entry hn b χ smooth compact inside (Real.sqrt n : ℂ)
      (columnSlice v k σ) (hv k σ)
  have h0 := ae_reducePosition_of_ae_cellMeasure S h.2.2
  have h1 (a) := ae_reducePosition_of_ae_cellMeasure S (g a).2.2
  intro φ hφ hc w
  refine Eq.trans (integral_congr_ae ?_) ((key φ hφ hc w).trans (congrArg Neg.neg
    (integral_congr_ae ?_)))
  · filter_upwards [h0] with x hx
    exact congrArg (fun u => fderiv ℝ φ x w • χ x • u) hx.symm
  · filter_upwards [h0, ae_all_iff.mpr h1] with x hx hx'
    apply congrArg (φ x • ·)
    exact Finset.sum_congr rfl fun a _ => congrArg (w a • ·)
      (congrArg₂ (· + ·) (congrArg (gradient χ x a • ·) hx) (congrArg (χ x • ·) (hx' a)))

/-- The cutoff is one on a neighbourhood of the full closed ball. The
larger chart needs only a supercell fitting condition. -/
private theorem local_jet (hn : n = m + 1) (v : ColumnSpace S n)
    (D : Fin 3 → ColumnSpace S n)
    (hv : ∀ k σ, sectorMemH1 S (columnSlice v k σ))
    (hD : ∀ a k σ, columnSlice (D a) k σ =
      hardySectorGradient S (columnSlice v k σ) (tagIndex hn) a)
    (y : Phys) {r₀ : ℝ} (hr₀ : 0 < r₀) (hfit : Transport.ChartFits S (2 * r₀)) :
    IsHilbertSobolevJetOn (ball y (3 * r₀)) 1 (fun w x =>
      holdOneMoreL2 S hn (match w with | [] => v | a :: _ => D a) (reducePosition S x)) := by
  let b := Transport.centredChart S y
  obtain ⟨χ, hs, hc, ht, hle, hone⟩ := exists_cutoff_eq_one_on_compact
    (isCompact_closedBall y (3 * r₀)) (isOpen_ball (x := y) (ε := 2 * (2 * r₀)))
    (closedBall_subset_ball (by linarith))
  have hi : tsupport χ ⊆ hardyChartRegion S b :=
    ht.trans (ball_subset_closedBall.trans (Transport.closedBall_subset_chartRegion hfit y))
  have h1 {x : Phys} (hx : x ∈ ball y (3 * r₀)) := hone x (ball_subset_closedBall hx)
  constructor
  · intro w _
    let u := match w with | [] => v | a :: _ => D a
    have hu := ColumnChart.cutoff_memLp S b (memLp_holdOneMoreL2 S hn u) χ hs hc hi
    refine (hu.mono_measure Measure.restrict_le_self).ae_eq ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Phys))
      (show MeasurableSet (ball y (3 * r₀)) from measurableSet_ball)] with x hx
    change χ x • holdOneMoreL2 S hn u (reducePosition S x) =
      holdOneMoreL2 S hn u (reducePosition S x)
    rw [h1 hx, one_smul]
  · intro w hw φ hφ hcs hφs e
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    have h := cutoff_weak hn v D hv hD b χ hs hc hi φ hφ hcs e
    have left (x : Phys) :
        fderiv ℝ φ x e • holdOneMoreL2 S hn v (reducePosition S x) =
          fderiv ℝ φ x e • χ x • holdOneMoreL2 S hn v (reducePosition S x) := by
      by_cases hx : x ∈ ball y (3 * r₀)
      · rw [h1 hx, one_smul]
      · have hz : x ∉ tsupport φ := fun h => hx (hφs h)
        simp only [fderiv_of_notMem_tsupport ℝ hz, zero_apply, zero_smul]
    have right (x : Phys) :
        φ x • (∑ i : Fin 3, e i •
          (gradient χ x i • holdOneMoreL2 S hn v (reducePosition S x) +
            χ x • holdOneMoreL2 S hn (D i) (reducePosition S x))) =
        φ x • (∑ i : Fin 3, e i • holdOneMoreL2 S hn (D i) (reducePosition S x)) := by
      by_cases hx : x ∈ ball y (3 * r₀)
      · have hslice (i : Fin 3) :
            gradient χ x i • holdOneMoreL2 S hn v (reducePosition S x) +
              χ x • holdOneMoreL2 S hn (D i) (reducePosition S x) =
            holdOneMoreL2 S hn (D i) (reducePosition S x) := by
          have hzero : gradient χ x i = 0 := by
            rw [fderiv_eq_zero_of_eq_one hle (h1 hx), PiLp.zero_apply]
          rw [hzero, zero_smul, zero_add, h1 hx, one_smul]
        simp only [hslice]
      · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
        simp only [hz, zero_smul]
    change (∫ x, fderiv ℝ φ x e • holdOneMoreL2 S hn v (reducePosition S x)) =
      -∫ x, φ x • ∑ i : Fin 3, e i • holdOneMoreL2 S hn (D i) (reducePosition S x)
    calc
      _ = ∫ x, fderiv ℝ φ x e • χ x • holdOneMoreL2 S hn v (reducePosition S x) :=
        integral_congr_ae (ae_of_all _ left)
      _ = -∫ x, φ x • ∑ i : Fin 3, e i •
          (gradient χ x i • holdOneMoreL2 S hn v (reducePosition S x) +
            χ x • holdOneMoreL2 S hn (D i) (reducePosition S x)) := h
      _ = _ := congrArg Neg.neg (integral_congr_ae (ae_of_all _ right))

end NuclearSelection

/-- The spectator operator domain of a masked trace identifies the count-weighted selected weak
derivative on an open neighbourhood of the nuclear ball. -/
theorem oneHoleNuclear_selected_weighted_weak_jet
    {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c y : Phys) (Z : ℝ) {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (k : ℕ) (a : Fin (2 * k + 1)) (hn : spectators M l = (spectators M l - 1) + 1)
    (hfit : Transport.ChartFits (Λ.supercell l hl) (2 * r₀))
    (hdom : SpectatorOperatorDomain E (reducePosition (Λ.supercell l hl) c)
      (oneHoleMaskedTrace E c Z δ k a)) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let z := oneHoleMaskedTrace E c Z δ k a
    ∃ D : Fin n → Fin 3 → ColumnSpace S n,
      (∀ i d j σ, columnSlice (D i d) j σ = hardySectorGradient S (columnSlice z j σ) i d) ∧
      IsHilbertSobolevJetOn (ball y (3 * r₀)) 1 (fun w x =>
        nuclearRestCountMul S (n - 1) y (2 * r₀)
          (holdOneMoreL2 S hn (match w with | [] => z | d :: _ => D (tagIndex hn) d)
            (reducePosition S x))) := by
  intro S n z
  have hz : OneHoleFormDomain (reducePosition S c) (δ / (l : ℝ)) z := by
    refine ⟨hdom.fermion, hdom.memH1, hdom.kin_summable, ?_⟩
    exact oneHoleSmoothMask_exterior S n (reducePosition S c)
      (div_pos hδ (by exact_mod_cast (show 0 < l by omega))) _
  have hmem : z ∈ Set.range (oneHoleExteriorEmbed S n (reducePosition S c) (δ / (l : ℝ))) := by
    rw [range_oneHoleExteriorEmbed]
    exact hz
  obtain ⟨U, hU⟩ := hmem
  let D (i : Fin n) (d : Fin 3) := U.val (some (i, d))
  have hD (i d j σ) : columnSlice (D i d) j σ =
      hardySectorGradient S (columnSlice z j σ) i d := by
    have hbase : U.val none = z := hU
    rw [← hbase]
    exact ((oneHoleExteriorGraph_slice U j σ).2 i d).symm
  exact ⟨D, hD, (NuclearSelection.local_jet hn z (D (tagIndex hn)) hz.memH1
    (hD (tagIndex hn)) y hr₀ hfit).map_clm (nuclearRestCountMul S (n - 1) y (2 * r₀))⟩

end ThermalCrystals.Ground
