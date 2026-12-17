import ThermalCrystals.GibbsNonvacuity.TagEstimate
import ThermalCrystals.GibbsNonvacuity.GibbsCellOfKato

/-! # The quarter Kato bound for the actual torus Coulomb energy

Every term of `coulomb M l hl G` is `G((x i) - τ x)` with a tag `τ` that does not
depend on particle `i`: the partner `x j` (`j < i`) or a fixed nucleus. We split a
measurable square-integrable `G` into a bounded part and an L²-small tail. The bounded
part gives a multiple of `‖u‖`; the tail is controlled by the tagged estimate
`tag_bound` through `‖u‖ + 2 ‖T u‖`, with a coefficient as small as we like.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ThermalCrystals.GibbsNonvacuity

open PhysicalBoundary

variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)

/-- The number of Coulomb terms per particle, nuclear terms weighted by charge. -/
def coulombWeight : ℝ :=
  letI := M.fintypeSite
  ∑ i : Fin (M.q * l ^ 3), (((Finset.Iio i).card : ℝ) +
    ∑ _j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a)

theorem coulombWeight_nonneg : 0 ≤ coulombWeight M l := by
  letI := M.fintypeSite
  unfold coulombWeight
  exact Finset.sum_nonneg fun i _ => add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => (M.charge_pos a).le)

theorem coulomb_measurable {H : Cell → ℝ} (hH : Measurable H) :
    Measurable (coulomb M l hl H) := by
  classical
  letI := M.fintypeSite
  unfold coulomb
  simp only
  fun_prop

/-- Termwise reduction: a bound `B` for every tagged term gives `W · B`. -/
theorem coulomb_mul_le (H : Cell → ℝ) (u : SpaceSpinL2 (Λ.supercell l hl) (M.q * l ^ 3))
    (B : ℝ≥0∞)
    (hB : ∀ (i : Fin (M.q * l ^ 3)) (τ : (Fin (M.q * l ^ 3) → Cell × Fin 2) → Cell),
      Measurable τ → (∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x) →
      eLpNorm (fun x => (H ((x i).1 - τ x) : ℂ) * u x) 2
        (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)) ≤ B) :
    eLpNorm (fun x => (coulomb M l hl H x : ℂ) * u x) 2
        (fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)) ≤
      ENNReal.ofReal (coulombWeight M l) * B := by
  classical
  letI := M.fintypeSite
  set μ := fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)
  let nuc (j : Fin 3 → Fin l) (a : M.Site) : Cell :=
    toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a))
  let P (i j : Fin (M.q * l ^ 3)) : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℂ :=
    fun x => (H ((x i).1 - (x j).1) : ℂ) * u x
  let Q (i : Fin (M.q * l ^ 3)) (j : Fin 3 → Fin l) (a : M.Site) :
      (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℂ :=
    fun x => (H ((x i).1 - nuc j a) : ℂ) * u x
  have hsplit : (fun x => (coulomb M l hl H x : ℂ) * u x) =
      (∑ i, ∑ j ∈ Finset.Iio i, P i j) - ∑ i, ∑ j, ∑ a, (M.charge a : ℂ) • Q i j a := by
    funext x
    simp only [coulomb, P, Q, nuc, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
  have hP (i j : Fin (M.q * l ^ 3)) (hj : j ∈ Finset.Iio i) : eLpNorm (P i j) 2 μ ≤ B := by
    apply hB i (fun x => (x j).1) (measurable_fst.comp (measurable_pi_apply j))
    intro x θ
    have hji : j ≠ i := (Finset.mem_Iio.mp hj).ne
    simp only [Function.update_of_ne hji]
  have hQ (i : Fin (M.q * l ^ 3)) (j : Fin 3 → Fin l) (a : M.Site) :
      eLpNorm ((M.charge a : ℂ) • Q i j a) 2 μ ≤ ENNReal.ofReal (M.charge a) * B := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (M.charge_pos a)]
    gcongr
    exact hB i (fun _ => nuc j a) measurable_const (fun _ _ => rfl)
  rw [hsplit]
  calc eLpNorm ((∑ i, ∑ j ∈ Finset.Iio i, P i j) - ∑ i, ∑ j, ∑ a, (M.charge a : ℂ) • Q i j a) 2 μ
      ≤ eLpNorm (∑ i, ∑ j ∈ Finset.Iio i, P i j) 2 μ +
        eLpNorm (∑ i, ∑ j, ∑ a, (M.charge a : ℂ) • Q i j a) 2 μ := eLpNorm_sub_le (by norm_num)
    _ ≤ (∑ i, ∑ j ∈ Finset.Iio i, B) + ∑ i, ∑ j : Fin 3 → Fin l, ∑ a,
          ENNReal.ofReal (M.charge a) * B := by
        gcongr
        · refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun j hj => hP i j hj)
        · refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun j _ => ?_)
          exact (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun a _ => hQ i j a)
    _ = ENNReal.ofReal (coulombWeight M l) * B := by
        unfold coulombWeight
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => (M.charge_pos a).le)),
          Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [ENNReal.ofReal_add (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ => (M.charge_pos a).le),
          ENNReal.ofReal_natCast, add_mul, Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
            Finset.sum_nonneg fun a _ => (M.charge_pos a).le), Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => (M.charge_pos a).le), Finset.sum_mul]

/-! ## Bounded part plus small L² tail -/

theorem coulomb_add' (G H : Cell → ℝ) (x : Fin (M.q * l ^ 3) → Cell × Fin 2) :
    coulomb M l hl (G + H) x = coulomb M l hl G x + coulomb M l hl H x := by
  classical
  let _ := M.fintypeSite
  simp only [coulomb, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- **Quarter Kato bound** for the actual configuration Coulomb energy, for any
measurable square-integrable (periodic Green) function `G`. -/
theorem coulomb_kato_nonempty {G : Cell → ℝ} (hGm : Measurable G) (hG2 : MemLp G 2 μcell) :
    Nonempty (KatoQuarter (Λ.supercell l hl) (M.q * l ^ 3) (coulomb M l hl G)) := by
  classical
  set S := Λ.supercell l hl
  set μ := fermionConfigMeasure S (M.q * l ^ 3)
  set W := coulombWeight M l
  set s := Real.sqrt (tagConst S)
  have hW : 0 ≤ W := coulombWeight_nonneg M l
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε : ℝ := 1 / (8 * (W * s + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hWε : W * ε * s ≤ 1 / 8 := by
    have h1 : W * ε * s = (W * s) / (8 * (W * s + 1)) := by rw [hε_def]; field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨R, hR⟩ := hG2.eLpNorm_indicator_norm_ge_le (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨Gt, hGt⟩ : ∃ Gt : Cell → ℝ, Gt = {x | R ≤ ‖G x‖₊}.indicator G := ⟨_, rfl⟩
  rw [← hGt] at hR
  have hGtm : Measurable Gt := by
    rw [hGt]
    exact hGm.indicator (measurableSet_le measurable_const hGm.nnnorm.coe_nnreal_real)
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have hGb (θ : Cell) : |(G - Gt) θ| ≤ R' := by
    rw [hGt, Pi.sub_apply, Set.indicator_apply]
    split_ifs with h
    · simp [hR']
    · simp only [Set.mem_setOf_eq, not_le] at h
      rw [sub_zero]
      have : |G θ| = (‖G θ‖₊ : ℝ) := by simp [Real.norm_eq_abs]
      rw [this]
      exact h.le.trans (le_max_left _ _)
  have hGbm : Measurable (G - Gt) := hGm.sub hGtm
  have hGtc : Measurable fun θ => (Gt θ : ℂ) := Complex.measurable_ofReal.comp hGtm
  have hGtnorm : eLpNorm (fun θ => (Gt θ : ℂ)) 2 μcell = eLpNorm Gt 2 μcell :=
    eLpNorm_congr_norm_ae hGtc.aestronglyMeasurable hGtm.aestronglyMeasurable
      (Eventually.of_forall fun θ => by simp)
  set b := R' * W + 1 / 8
  have key (u : SpaceSpinL2 S (M.q * l ^ 3)) (hu : sectorMemH2 S u) :
      eLpNorm (fun x => (coulomb M l hl G x : ℂ) * u x) 2 μ ≤
        ENNReal.ofReal ((1 / 4) * ‖sectorKinOp S u hu‖ + b * ‖u‖) := by
    have hun : eLpNorm (⇑u) 2 μ = ENNReal.ofReal ‖u‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
    have hsplitV : (fun x => (coulomb M l hl G x : ℂ) * u x) =
        (fun x => (coulomb M l hl (G - Gt) x : ℂ) * u x) +
          (fun x => (coulomb M l hl Gt x : ℂ) * u x) := by
      funext x
      rw [Pi.add_apply, ← add_mul, ← Complex.ofReal_add, ← coulomb_add', sub_add_cancel]
    have hBb : ∀ (i : Fin (M.q * l ^ 3)) (τ : (Fin (M.q * l ^ 3) → Cell × Fin 2) → Cell),
        Measurable τ → (∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x) →
        eLpNorm (fun x => ((G - Gt) ((x i).1 - τ x) : ℂ) * u x) 2 μ ≤
          ENNReal.ofReal R' * ENNReal.ofReal ‖u‖ := by
      intro i τ hτm _
      rw [← hun]
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      · exact ((Complex.measurable_ofReal.comp (hGbm.comp
          ((measurable_fst.comp (measurable_pi_apply i)).sub hτm))).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable u)
      · refine Eventually.of_forall fun x => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hGb _) (norm_nonneg _)
    have hBt : ∀ (i : Fin (M.q * l ^ 3)) (τ : (Fin (M.q * l ^ 3) → Cell × Fin 2) → Cell),
        Measurable τ → (∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x) →
        eLpNorm (fun x => (Gt ((x i).1 - τ x) : ℂ) * u x) 2 μ ≤
          ENNReal.ofReal ε * ENNReal.ofReal (s * (‖u‖ + 2 * ‖sectorKinOp S u hu‖)) := by
      intro i τ hτm hτ
      refine (tag_bound S i τ hτm hτ (fun θ => (Gt θ : ℂ)) hGtc u hu).trans ?_
      rw [hGtnorm]
      gcongr
    have hA : 0 ≤ ‖u‖ + 2 * ‖sectorKinOp S u hu‖ := by positivity
    have hmb : AEStronglyMeasurable (fun x => (coulomb M l hl (G - Gt) x : ℂ) * u x) μ :=
      (Complex.measurable_ofReal.comp (coulomb_measurable M l hl hGbm)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u)
    calc eLpNorm (fun x => (coulomb M l hl G x : ℂ) * u x) 2 μ
        ≤ eLpNorm (fun x => (coulomb M l hl (G - Gt) x : ℂ) * u x) 2 μ +
          eLpNorm (fun x => (coulomb M l hl Gt x : ℂ) * u x) 2 μ := by
          rw [hsplitV]; exact eLpNorm_add_le (by norm_num)
      _ ≤ ENNReal.ofReal W * (ENNReal.ofReal R' * ENNReal.ofReal ‖u‖) +
          ENNReal.ofReal W * (ENNReal.ofReal ε *
            ENNReal.ofReal (s * (‖u‖ + 2 * ‖sectorKinOp S u hu‖))) :=
          add_le_add (coulomb_mul_le M l hl (G - Gt) u _ hBb) (coulomb_mul_le M l hl Gt u _ hBt)
      _ = ENNReal.ofReal (W * (R' * ‖u‖) + W * (ε * (s * (‖u‖ + 2 * ‖sectorKinOp S u hu‖)))) := by
          rw [ENNReal.ofReal_add (mul_nonneg hW (mul_nonneg hR' (norm_nonneg _)))
              (mul_nonneg hW (mul_nonneg hε.le (mul_nonneg hs hA))),
            ENNReal.ofReal_mul hW, ENNReal.ofReal_mul hW, ENNReal.ofReal_mul hR',
            ENNReal.ofReal_mul hε.le]
      _ ≤ ENNReal.ofReal ((1 / 4) * ‖sectorKinOp S u hu‖ + b * ‖u‖) := by
          apply ENNReal.ofReal_le_ofReal
          have h3 := mul_le_mul_of_nonneg_right hWε hA
          have h4 : W * (ε * (s * (‖u‖ + 2 * ‖sectorKinOp S u hu‖))) =
              W * ε * s * (‖u‖ + 2 * ‖sectorKinOp S u hu‖) := by ring
          rw [h4]
          have : b * ‖u‖ = R' * W * ‖u‖ + 1 / 8 * ‖u‖ := by ring
          nlinarith [norm_nonneg u, norm_nonneg (sectorKinOp S u hu)]
  exact ⟨{
    b := b
    b_nonneg := by positivity
    memLp := fun u hu => memLp_iff.mpr ((key u hu).trans_lt ENNReal.ofReal_lt_top)
    bound := fun u hu => by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (key u hu) }⟩

/-! ## A measurable even Green representative -/

private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi
  (fun _ : Fin 3 => AddCircle.haarAddCircle) (fun _ => AddCircle.haarAddCircle)
  (fun _ => Measure.measurePreserving_neg (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

theorem exists_even_green_measurable (Λ : Lattice) :
    ∃ G : Cell → ℝ, IsPeriodicGreen Λ G ∧ MemLp G 2 μcell ∧ Measurable G ∧
      ∀ θ, G (-θ) = G θ := by
  obtain ⟨G, hG, h2, he⟩ := periodicGreen_exists Λ
  set G' := h2.aestronglyMeasurable.mk G
  have hGG' : G =ᵐ[μcell] G' := h2.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable G' := h2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hneg : G' ∘ Neg.neg =ᵐ[μcell] G ∘ Neg.neg :=
    (Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae_eq_comp hGG'.symm
  have he' : ∀ᵐ θ ∂μcell, G' (-θ) = G' θ := by
    filter_upwards [hneg, he, hGG'] with θ h1 h2 h3
    simp only [Function.comp_apply] at h1
    rw [h1, h2, h3]
  refine ⟨evenPart G', isPeriodicGreen_congr (isPeriodicGreen_congr hG hGG') (evenPart_ae he'),
    (h2.ae_eq hGG').ae_eq (evenPart_ae he'), ?_, evenPart_neg G'⟩
  exact (hm.add (hm.comp measurable_neg)).div_const 2

/-! ## The warm theorem is not vacuous -/

/-- **Nonvacuity of the warm theorem.** For every neutral motif, supercell size `l`,
inverse temperature `β > 0` and spin trace sector `t`, there is a `GibbsCell` for the
actual torus Coulomb Hamiltonian in that sector. -/
theorem exists_gibbsCell {β : ℝ} (hβ : 0 < β) (t : SpinTrace (M.q * l ^ 3)) :
    ∃ B : GibbsCell M β l hl, B.trace = t := by
  obtain ⟨G, hG, h2, hm, heven⟩ := exists_even_green_measurable (Λ.supercell l hl)
  obtain ⟨K⟩ := coulomb_kato_nonempty M l hl hm h2
  obtain ⟨B, hB, -⟩ := exists_gibbsCell_of_kato M hβ l hl t hG heven K
  exact ⟨B, hB⟩

end ThermalCrystals.GibbsNonvacuity
