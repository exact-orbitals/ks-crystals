import Common.Analysis.Defs

/-! # Shared analysis lemmas: TestFnOps

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff

noncomputable section

namespace CoulombSystems

open RealAnalysis.C2WeakGradient

/-- The test-function core increases with the supporting set. -/
theorem testFns_mono {U U' : Set R3} (hUU' : U ⊆ U') : testFns U ⊆ testFns U' := by
  rintro ζ ⟨hζ, hζc, hζU⟩
  exact ⟨hζ, hζc, hζU.trans hUU'⟩

/-- Translation preserves smooth compact support, with the translated supporting set. -/
theorem testFns_translate {U : Set R3} {ζ : R3 → ℝ} (hζ : ζ ∈ testFns U) (a : R3) :
    (fun x => ζ (x - a)) ∈ testFns ((fun x => a + x) '' U) := by
  refine ⟨hζ.1.comp (contDiff_id.sub contDiff_const),
    hζ.2.1.comp_homeomorph (Homeomorph.subRight a), ?_⟩
  intro x hx
  have hx' : x - a ∈ tsupport ζ := by
    apply tsupport_comp_subset_preimage ζ (continuous_id.sub continuous_const)
    exact hx
  exact ⟨x - a, hζ.2.2 hx', by simp⟩

/-- The gradient commutes with translation. -/
theorem gradient_translate (ζ : R3 → ℝ) (a x : R3) :
    gradient (fun y => ζ (y - a)) x = gradient ζ (x - a) := by
  simp [gradient, fderiv_comp_sub]

/-- Nonzero dilation preserves smooth compact support on the whole space. -/
theorem testFns_dilate {U : Set R3} {ζ : R3 → ℝ} (hζ : ζ ∈ testFns U)
    {t : ℝ} (ht : t ≠ 0) : (fun x => ζ (t⁻¹ • x)) ∈ testFns univ := by
  exact ⟨hζ.1.comp (contDiff_id.const_smul t⁻¹),
    hζ.2.1.comp_smul (inv_ne_zero ht), subset_univ _⟩

/-- The gradient of a dilated function is the dilated gradient times the inverse scale. -/
theorem gradient_dilate (ζ : R3 → ℝ) (t : ℝ) (x : R3) :
    gradient (fun y => ζ (t⁻¹ • y)) x = t⁻¹ • gradient ζ (t⁻¹ • x) := by
  simp [gradient, fderiv_comp_smul]

private theorem exists_local_testFn_eq_one {U : Set R3} {x : R3} (hU : U ∈ 𝓝 x) :
    ∃ χ : R3 → ℝ, tsupport χ ⊆ U ∧ HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ {y | χ y = 1} ∈ 𝓝 x := by
  obtain ⟨f, hfU, hfc, hfd, -, hfx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  let χ : R3 → ℝ := fun y => Real.smoothTransition (2 * f y)
  have hχt : tsupport χ ⊆ tsupport f := by
    simpa [χ, Function.comp_def] using
      (tsupport_comp_subset (g := fun r => Real.smoothTransition (2 * r)) (by simp) f)
  have hχc : HasCompactSupport χ := by
    simpa [χ, Function.comp_def] using
      hfc.comp_left (g := fun r => Real.smoothTransition (2 * r)) (by simp)
  have hχd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hfd)
  have hnear : f ⁻¹' Ioi (1 / 2 : ℝ) ∈ 𝓝 x :=
    hfd.continuous.continuousAt (Ioi_mem_nhds (by rw [hfx]; norm_num))
  refine ⟨χ, hχt.trans hfU, hχc, hχd, fun y => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, ?_⟩
  filter_upwards [hnear] with y hy
  change (1 / 2 : ℝ) < f y at hy
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- Every compact subset of an open set has a smooth compactly supported cutoff, valued in
`[0,1]`, equal to one on a neighbourhood of the compact set. -/
theorem exists_testFns_eq_one {K U : Set R3} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ χ ∈ testFns U, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      {x | χ x = 1} ∈ 𝓝ˢ K := by
  choose χ hχU hχc hχd hχbounds hχone using
    fun x : K => exists_local_testFn_eq_one (hU.mem_nhds (hKU x.2))
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover_nhdsSet'
    (fun x hx => {y | χ ⟨x, hx⟩ y = 1}) (fun x hx => hχone ⟨x, hx⟩)
  let S : R3 → ℝ := fun y => ∑ i ∈ s, χ i y
  let φ : R3 → ℝ := fun y => Real.smoothTransition (S y)
  have hSd : ContDiff ℝ ∞ S := ContDiff.sum fun i _ => hχd i
  have hSU : tsupport S ⊆ ⋃ i ∈ s, tsupport (χ i) := by
    apply closure_minimal
    · intro y hy
      change S y ≠ 0 at hy
      by_contra h
      apply hy
      apply Finset.sum_eq_zero
      intro i hi
      exact image_eq_zero_of_notMem_tsupport
        (fun hi' => h (mem_iUnion₂.2 ⟨i, hi, hi'⟩))
    · exact s.finite_toSet.isClosed_biUnion fun i _ => isClosed_tsupport (χ i)
  have hSc : HasCompactSupport S :=
    (s.isCompact_biUnion fun i _ => hχc i).of_isClosed_subset (isClosed_tsupport S) hSU
  have hφt : tsupport φ ⊆ U := by
    have hφS : tsupport φ ⊆ tsupport S := by
      simpa [φ, Function.comp_def] using
        (tsupport_comp_subset Real.smoothTransition.zero S)
    exact hφS.trans (hSU.trans (iUnion₂_subset fun i _ => hχU i))
  refine ⟨φ, ⟨Real.smoothTransition.contDiff.comp hSd,
    hSc.comp_left Real.smoothTransition.zero, hφt⟩,
    fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  apply mem_of_superset hs
  intro y hy
  rcases mem_iUnion₂.1 hy with ⟨i, hi, hiy⟩
  change χ i y = 1 at hiy
  change Real.smoothTransition (S y) = 1
  apply Real.smoothTransition.one_of_one_le
  have hle : χ i y ≤ S y := by
    apply Finset.single_le_sum (fun j hj => (hχbounds j y).1) hi
  rwa [hiy] at hle

end CoulombSystems
