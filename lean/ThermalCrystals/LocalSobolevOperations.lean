module

public import ThermalCrystals.LocalSobolev

/-! Sums and real-linear images of functions in `H²(U)`. -/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals
variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']

/-- A function in `L²(U)` times a continuous function with compact support in `U` is integrable.
-/
theorem integrable_local_test {f : Phys → 𝕜} {U : Set Phys} (hU : IsOpen U)
    (hf : MemLp f 2 (volume.restrict U)) {φ : Phys → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => φ x • f x) volume := by
  have hf0 : MemLp (U.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hf
  have hh := (hf0.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_smul_left_of_hasCompactSupport hφ hc
  apply hh.congr
  exact ae_of_all _ (fun x => by
    by_cases hx : x ∈ U
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (f := φ) (fun ht => hx (hs ht))])

/-- A continuous real-linear map `L` increases the `L²` norm by at most the factor `‖L‖`. -/
theorem norm_toLp_map_le {μ : Measure Phys} {f : Phys → 𝕜} (hf : MemLp f 2 μ)
    (L : 𝕜 →L[ℝ] 𝕜') :
    ‖(hf.continuousLinearMap_comp L).toLp (fun x => L (f x))‖ ≤ ‖L‖ * ‖hf.toLp f‖ := by
  have he : (hf.continuousLinearMap_comp L).toLp (fun x => L (f x)) = L.compLp (hf.toLp f) := by
    apply Lp.ext
    filter_upwards [(hf.continuousLinearMap_comp L).coeFn_toLp, L.coeFn_compLp (hf.toLp f), hf.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2, h3]
  rw [he]
  exact L.norm_compLp_le _

/-- Weak partial derivatives commute with continuous real-linear maps. -/
theorem HasWeakPartialOn.map {f g : Phys → 𝕜} {U : Set Phys} {i : Fin 3}
    (h : HasWeakPartialOn f g U i) (hU : IsOpen U) (L : 𝕜 →L[ℝ] 𝕜') :
    HasWeakPartialOn (fun x => L (f x)) (fun x => L (g x)) U i := by
  refine ⟨h.1.continuousLinearMap_comp L, h.2.1.continuousLinearMap_comp L, ?_⟩
  intro φ hφ hc hs
  let ei := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hd : Continuous (fun x => fderiv ℝ φ x ei) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := ei))).continuous
  have iD := integrable_local_test hU h.1 hd
    (hc.fderiv_apply ℝ ei) ((tsupport_fderiv_apply_subset ℝ ei).trans hs)
  have iG := integrable_local_test hU h.2.1 hφ.continuous hc hs
  have eD := L.integral_comp_comm iD
  have eG := L.integral_comp_comm iG
  simp only [map_smul] at eD eG
  rw [eD, eG, h.2.2 φ hφ hc hs, map_neg]

/-- Weak partial derivatives are additive. -/
theorem HasWeakPartialOn.add {f g f' g' : Phys → 𝕜} {U : Set Phys} {i : Fin 3}
    (h : HasWeakPartialOn f g U i) (h' : HasWeakPartialOn f' g' U i) (hU : IsOpen U) :
    HasWeakPartialOn (f + f') (g + g') U i := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
  intro φ hφ hc hs
  have hd : Continuous (fun x => fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hdc := hc.fderiv_apply ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hds := (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).trans hs
  have iD := integrable_local_test hU h.1 hd hdc hds
  have iD' := integrable_local_test hU h'.1 hd hdc hds
  have iG := integrable_local_test hU h.2.1 hφ.continuous hc hs
  have iG' := integrable_local_test hU h'.2.1 hφ.continuous hc hs
  simp only [Pi.add_apply, smul_add]
  rw [integral_add iD iD', integral_add iG iG', h.2.2 φ hφ hc hs, h'.2.2 φ hφ hc hs]
  abel

/-- The derivatives of `L ∘ f` for a continuous real-linear map `L`. -/
def H2Data.map {f : Phys → 𝕜} {U : Set Phys} (d : H2Data f U)
    (L : 𝕜 →L[ℝ] 𝕜') : H2Data (fun x => L (f x)) U where
  isOpen := d.isOpen
  first := fun i x => L (d.first i x)
  second := fun i j x => L (d.second i j x)
  memL2 := d.memL2.continuousLinearMap_comp L
  firstL2 := fun i => (d.firstL2 i).continuousLinearMap_comp L
  secondL2 := fun i j => (d.secondL2 i j).continuousLinearMap_comp L
  weak_first := fun i => (d.weak_first i).map d.isOpen L
  weak_second := fun i j => (d.weak_second i j).map d.isOpen L

/-- The `H²` norm of `L ∘ f` is at most `‖L‖` times that of `f`. -/
theorem H2Data.map_norm_le {f : Phys → 𝕜} {U : Set Phys} (d : H2Data f U)
    (L : 𝕜 →L[ℝ] 𝕜') : (d.map L).norm ≤ ‖L‖ * d.norm := by
  calc
    _ ≤ ‖L‖ * ‖d.memL2.toLp f‖ + (∑ i, ‖L‖ * ‖(d.firstL2 i).toLp (d.first i)‖) +
        (∑ i, ∑ j, ‖L‖ * ‖(d.secondL2 i j).toLp (d.second i j)‖) := by
      exact add_le_add (add_le_add (norm_toLp_map_le d.memL2 L)
        (Finset.sum_le_sum (fun i _ => norm_toLp_map_le (d.firstL2 i) L)))
        (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => norm_toLp_map_le (d.secondL2 i j) L)))
    _ = _ := by simp only [← Finset.mul_sum, H2Data.norm]; ring

/-- The derivatives of a sum. -/
def H2Data.add {f g : Phys → 𝕜} {U : Set Phys} (d : H2Data f U) (e : H2Data g U) :
    H2Data (f + g) U where
  isOpen := d.isOpen
  first := fun i => d.first i + e.first i
  second := fun i j => d.second i j + e.second i j
  memL2 := d.memL2.add e.memL2
  firstL2 := fun i => (d.firstL2 i).add (e.firstL2 i)
  secondL2 := fun i j => (d.secondL2 i j).add (e.secondL2 i j)
  weak_first := fun i => (d.weak_first i).add (e.weak_first i) d.isOpen
  weak_second := fun i j => (d.weak_second i j).add (e.weak_second i j) d.isOpen

/-- The triangle inequality for the `H²` norm. -/
theorem H2Data.add_norm_le {f g : Phys → 𝕜} {U : Set Phys} (d : H2Data f U) (e : H2Data g U) :
    (d.add e).norm ≤ d.norm + e.norm := by
  have hn {a b : Phys → 𝕜} (ha : MemLp a 2 (volume.restrict U)) (hb : MemLp b 2 (volume.restrict U)) :
      ‖(ha.add hb).toLp (a + b)‖ ≤ ‖ha.toLp a‖ + ‖hb.toLp b‖ := by
    rw [MemLp.toLp_add]
    exact norm_add_le _ _
  calc
    _ ≤ (‖d.memL2.toLp f‖ + ‖e.memL2.toLp g‖) +
        (∑ i, (‖(d.firstL2 i).toLp (d.first i)‖ + ‖(e.firstL2 i).toLp (e.first i)‖)) +
        (∑ i, ∑ j, (‖(d.secondL2 i j).toLp (d.second i j)‖ + ‖(e.secondL2 i j).toLp (e.second i j)‖)) := by
      exact add_le_add (add_le_add (hn d.memL2 e.memL2)
        (Finset.sum_le_sum (fun i _ => hn (d.firstL2 i) (e.firstL2 i))))
        (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hn (d.secondL2 i j) (e.secondL2 i j))))
    _ = _ := by simp only [Finset.sum_add_distrib, H2Data.norm]; ring

end ThermalCrystals
