import ThermalCrystals.Ground.G1PhysicalT2BandStatements

/-! # The actual degree bands supplied by the physical 2B (`twoHole_conormal_tail_2B_statement`) shell data -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary ColumnEngine

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

/-- Consecutive physical 2B tails differ by exactly the actual gauged
partial wave, before either mask or weight is applied. -/
theorem g1_tail_sub_tail_succ (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (ζ : ℝ)
    (d : ℕ) (z : Phys × Phys) :
    E.twoHoleGaugedAngularTail hN c R ζ d z - E.twoHoleGaugedAngularTail hN c R ζ (d+1) z =
      E.g1GaugedBand hN c R ζ d z := by
  simp only [twoHoleGaugedAngularTail, twoHoleAngularTail, Finset.sum_range_succ,
    ← smul_sub, g1GaugedBand]
  congr 1
  abel

/-- Split the frozen physical G1 source multiplier at its output degree.
The low-degree pieces are precisely the differences read from 2B, not
separately postulated Sobolev representatives. -/
theorem g1_BMultiplier_angular_split (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (ζ δ : ℝ) (k : ℕ) (z : Phys × Phys) :
    E.twoHoleBMultiplier hN g c R δ z.1 z.2 (E.twoHoleGaugedColumn hN c R ζ z) =
      E.twoHoleBMultiplier hN g c R δ z.1 z.2 (E.twoHoleGaugedAngularTail hN c R ζ k z) +
      ∑ d ∈ Finset.range k,
        E.twoHoleBMultiplier hN g c R δ z.1 z.2 (E.g1GaugedBand hN c R ζ d z) := by
  rw [← map_sum, ← map_add]
  congr 1
  simp only [twoHoleGaugedColumn, twoHoleGaugedAngularTail, twoHoleAngularTail,
    g1GaugedBand, ← Finset.smul_sum, ← smul_add, sub_add_cancel]

end GroundCell

private theorem g1_local_y_jet_sub {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : ℝ} {A B : List (Fin 3) → Phys → H}
    (hA : IsHilbertSobolevJetOn (ball 0 s) 2 A) (hB : IsHilbertSobolevJetOn (ball 0 s) 2 B) :
    IsHilbertSobolevJetOn (ball 0 s) 2 (fun w y => A w y - B w y) where
  memLp w hw := (hA.memLp w hw).sub (hB.memLp w hw)
  weak w hw φ hφ hc hs v := by
    let D : Phys → ℝ := fun x => fderiv ℝ φ x v
    have hD : Continuous D := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (hφ.continuous_fderiv (by simp))
    have hDs : tsupport D ⊆ ball (0 : Phys) s := (tsupport_fderiv_apply_subset ℝ v).trans hs
    have iA := DyadicAssembly.integrable_test_smul measurableSet_ball (hA.memLp w hw.le)
      hD (hc.fderiv_apply ℝ v) hDs
    have iB := DyadicAssembly.integrable_test_smul measurableSet_ball (hB.memLp w hw.le)
      hD (hc.fderiv_apply ℝ v) hDs
    have lpA : MemLp (fun x => ∑ i : Fin 3, v i • A (i::w) x) 2 (volume.restrict (ball 0 s)) :=
      memLp_finsetSum Finset.univ fun i _ => (hA.memLp (i::w) (by simpa using hw)).const_smul _
    have lpB : MemLp (fun x => ∑ i : Fin 3, v i • B (i::w) x) 2 (volume.restrict (ball 0 s)) :=
      memLp_finsetSum Finset.univ fun i _ => (hB.memLp (i::w) (by simpa using hw)).const_smul _
    have jA := DyadicAssembly.integrable_test_smul measurableSet_ball lpA hφ.continuous hc hs
    have jB := DyadicAssembly.integrable_test_smul measurableSet_ball lpB hφ.continuous hc hs
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [integral_sub iA iB, integral_sub jA jB, hA.weak w hw φ hφ hc hs v,
      hB.weak w hw φ hφ hc hs v]
    abel

private theorem g1_T2_slice_memLp {H : Type*} [NormedAddCommGroup H]
    {A Y : Set Phys} {f : Phys × Phys → H}
    (hf : MemLp f 2 (volume.restrict (A ×ˢ Y))) :
    ∀ᵐ y ∂(volume : Measure Phys).restrict Y, MemLp (fun x => f (x,y)) 2 (volume.restrict A) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
  filter_upwards [(hf.integrable_norm_pow (by norm_num)).prod_left_ae,
    hf.aestronglyMeasurable.prodMk_right] with y hy₁ hy₂
  exact (memLp_two_iff_integrable_sq_norm hy₂).2 hy₁

private theorem g1_conormal_sub_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : ConormalGenerator} {A U : Set Phys} (hA : MeasurableSet A) (hAU : A ⊆ U)
    {f f' g g' : Phys → H} (wf : V.WeakDerivativeOn U f g) (wf' : V.WeakDerivativeOn U f' g')
    (hf : MemLp f 2 (volume.restrict A)) (hf' : MemLp f' 2 (volume.restrict A))
    (hg : MemLp g 2 (volume.restrict A)) (hg' : MemLp g' 2 (volume.restrict A)) :
    V.WeakDerivativeOn A (fun x => f x - f' x) (fun x => g x - g' x) := by
  intro φ hφ hc hs
  let D : Phys → ℝ := fun x => V.testDerivative φ x + V.div * φ x
  have hDs : tsupport D ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hne
    apply hx
    have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hne
    have hfz (i : Fin 3) : fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
      let vi : Phys := EuclideanSpace.single i 1
      let di : Phys → ℝ := fun z => fderiv ℝ φ z vi
      have hsub : tsupport di ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (f := φ) vi
      have hout : x ∉ tsupport di := fun hxv => hne (hsub hxv)
      change di x = 0
      exact image_eq_zero_of_notMem_tsupport hout
    simp [D, ConormalGenerator.testDerivative, hz, hfz]
  let d (i : Fin 3) (x : Phys) : ℝ := fderiv ℝ φ x (EuclideanSpace.single i 1)
  have hd (i : Fin 3) : Continuous (d i) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hDc : Continuous D := (continuous_finsetSum Finset.univ fun i _ =>
    (V.coeff i).continuous.mul (hd i)).add (continuous_const.mul hφ.continuous)
  have hDcomp : HasCompactSupport D := hc.of_isClosed_subset (isClosed_tsupport D) hDs
  have i := DyadicAssembly.integrable_test_smul hA hf hDc hDcomp (hDs.trans hs)
  have i' := DyadicAssembly.integrable_test_smul hA hf' hDc hDcomp (hDs.trans hs)
  have j := DyadicAssembly.integrable_test_smul hA hg hφ.continuous hc hs
  have j' := DyadicAssembly.integrable_test_smul hA hg' hφ.continuous hc hs
  change (∫ x, D x • (f x - f' x)) = -∫ x, φ x • (g x - g' x)
  simp only [smul_sub]
  rw [integral_sub i i', integral_sub j j', show (∫ x, D x • f x) = _ from wf φ hφ hc (hs.trans hAU),
    show (∫ x, D x • f' x) = _ from wf' φ hφ hc (hs.trans hAU)]
  abel

/-- Exact physical T2 readout for a low mode in G1. It takes neighbouring
rows from the same 2B cell, adds the field power that pays the first-tag
multiplier, and reads one padded rung below the G1 output mask. The K
part retains the y-jet, the weak conormal row on each physical shell, and
its normalized shell rate. -/
theorem g1_physical_T2_band_holds : g1_physical_T2_band_statement := by
  intro Λ M c R Z ζ m₀ j₀ q_max ε δ r s r_obs η ρ C_shift C l hl E hN
    h hC hqmax d hd i hi w S K W J
  obtain ⟨_, _, rows, _⟩ := h
  have hp0 : 0 ≤ 1 + w.exponents.1 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
  have hp2 : 1 + w.exponents.1 ≤ 2 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
  have hq0 : 0 ≤ w.exponents.2 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
  have hq : w.exponents.2 ≤ q_max := by
    have : w.exponents.2 ≤ 1 := by cases w <;> norm_num [TwoHoleWeightW1.exponents]
    exact this.trans hqmax
  obtain ⟨u, _, hbase, _, hw, hy, _, hmass⟩ :=
    rows d (by omega) (i+1) (by omega) _ _ hp0 hp2 hq0 hq
  obtain ⟨v, _, hbase', _, hw', hy', _, hmass'⟩ :=
    rows (d+1) (by omega) (i+1) (by omega) _ _ hp0 hp2 hq0 hq
  refine ⟨fun σ wy z => u σ wy z - v σ wy z, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hbase, hbase'] with z hz hz' hx hy
    rw [hz hx hy, hz' hx hy]
    change J (W (E.twoHoleGaugedAngularTail hN c R ζ d z)) -
      J (W (E.twoHoleGaugedAngularTail hN c R ζ (d+1) z)) = _
    rw [← map_sub J, ← map_sub W, E.g1_tail_sub_tail_succ hN c R ζ d z]
  · intro σ hσ
    filter_upwards [hy σ hσ, hy' σ hσ] with x hx hx'
    exact g1_local_y_jet_sub hx hx'
  · intro σ wy hσ hwy t ht htr ht1 A
    obtain ⟨hu, hQu, hBu⟩ := hmass σ wy hσ hwy t ht htr
    obtain ⟨hv, hQv, hBv⟩ := hmass' σ wy hσ hwy t ht htr
    refine ⟨hu.sub hv, ?_⟩
    let μ := (volume : Measure (Phys × Phys)).restrict (A ×ˢ ball 0 s)
    let U := u σ wy
    let V := v σ wy
    have hiU := hu.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hiV := hv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hiD := (hu.sub hv).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have hdom : (∫ z, ‖U z - V z‖ ^ 2 ∂μ) ≤ 2 * ((∫ z, ‖U z‖ ^ 2 ∂μ) + ∫ z, ‖V z‖ ^ 2 ∂μ) := by
      rw [← integral_add hiU hiV, ← integral_const_mul]
      exact integral_mono hiD ((hiU.add hiV).const_mul 2) fun z =>
        ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U z) (V z)) 2)).trans
          (by nlinarith [sq_nonneg (‖U z‖ - ‖V z‖)])
    have hM0 := Real.rpow_nonneg ht.le (-(3 : ℝ))
    have boundU : t ^ (-(3 : ℝ)) * (∫ z, ‖U z‖ ^ 2 ∂μ) ≤ (C * t ^ ((d : ℝ) - ε)) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (integral_mono hiU (hiU.add
        ((hQu.integrable_norm_pow (by norm_num)).const_mul (t ^ 2))) ?_) hM0).trans hBu
      intro z; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have boundV : t ^ (-(3 : ℝ)) * (∫ z, ‖V z‖ ^ 2 ∂μ) ≤ (C * t ^ ((d : ℝ) - ε)) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (integral_mono hiV (hiV.add
        ((hQv.integrable_norm_pow (by norm_num)).const_mul (t ^ 2))) ?_) hM0).trans (hBv.trans ?_)
      · intro z; exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [Nat.cast_add, Nat.cast_one, show (d : ℝ) + 1 - ε = ((d : ℝ) - ε) + 1 by ring,
          Real.rpow_add ht, Real.rpow_one, ← mul_assoc]
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) ht1) 2
    change t ^ (-(3 : ℝ)) * (∫ z, ‖U z - V z‖ ^ 2 ∂μ) ≤ _
    calc
      _ ≤ t ^ (-(3 : ℝ)) * (2 * ((∫ z, ‖U z‖ ^ 2 ∂μ) + ∫ z, ‖V z‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hdom hM0
      _ = 2 * (t ^ (-(3 : ℝ)) * (∫ z, ‖U z‖ ^ 2 ∂μ) +
            t ^ (-(3 : ℝ)) * (∫ z, ‖V z‖ ^ 2 ∂μ)) := by ring
      _ ≤ 2 * ((C * t ^ ((d : ℝ) - ε)) ^ 2 + (C * t ^ ((d : ℝ) - ε)) ^ 2) := by gcongr
      _ = _ := by ring
  · intro σ wy V hσ hwy t ht htr A
    have hσ' : (V::σ).length ≤ j₀ := by simpa using hσ
    have i₁ := g1_T2_slice_memLp (hmass σ wy hσ.le hwy t ht htr).1
    have i₂ := g1_T2_slice_memLp (hmass' σ wy hσ.le hwy t ht htr).1
    have j₁ := g1_T2_slice_memLp (hmass (V::σ) wy hσ' hwy t ht htr).1
    have j₂ := g1_T2_slice_memLp (hmass' (V::σ) wy hσ' hwy t ht htr).1
    have ho : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have hsub : A ⊆ ball (0 : Phys) r \ {0} := by
      rintro x ⟨hx₁, hx₂⟩
      exact ⟨mem_ball_zero_iff.mpr (hx₂.trans_le (by linarith)), by
        intro hzero
        have : x = 0 := hzero
        simp [this, not_lt.mpr (show 0 ≤ t/2 by positivity)] at hx₁⟩
    filter_upwards [hw wy hwy σ V hσ, hw' wy hwy σ V hσ, i₁, i₂, j₁, j₂]
      with y hdu hdv hu hv hu' hv'
    exact g1_conormal_sub_local ho.measurableSet hsub hdu hdv hu hv hu' hv'


end ThermalCrystals.Ground
