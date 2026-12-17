import ThermalCrystals.SharedTaggedHessianRelocProfile
import ThermalCrystals.GibbsShortRangeGreenTransfer

/-! # Splitting the relocation profile of the Coulomb energy

The relocation profile is subadditive up to the factor two in the
potential. With the smeared Green kernel `K_η = symmetricSmearPair S G η`
the actual Coulomb energy splits exactly as
`coulomb G = coulomb K_η + coulomb (G - K_η)`:

* the **smeared part** `coulomb K_η` is a smooth pair energy; its relocation
  profile is the far-field (field-difference) cost;
* the **short part** `coulomb (G - K_η)` is, almost everywhere, the
  nonnegative periodized short kernel minus a constant, supported within
  twice the smear radius of each pole.

`CoulombRelocationCost` therefore follows from one profile bound for each
part (`coulombRelocationCost_of_smear_split`). -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

/-! ## Subadditivity of the relocation profile -/

section Profile

variable {n : ℕ}

theorem relocDiff_aestronglyMeasurable (S' : Lattice) (hN : 1 ≤ n) {V : SectorConfig n → ℝ}
    (hV : AEStronglyMeasurable V (fermionConfigMeasure S' n)) :
    AEStronglyMeasurable (fun p : SectorConfig n × (Cell × Fin 2) => V (Function.update p.1 ⟨0, hN⟩ p.2) - V p.1)
      ((fermionConfigMeasure S' n).prod (spaceSpinMeasure S')) :=
  (hV.comp_quasiMeasurePreserving (quasiMeasurePreserving_update_zero S' hN)).sub
    (hV.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)

theorem enorm_add_sq_le (a b : ℝ) : ‖a + b‖ₑ^2 ≤ 2 * ‖a‖ₑ^2 + 2 * ‖b‖ₑ^2 := by
  have h (c : ℝ) : ‖c‖ₑ^2 = ENNReal.ofReal (c^2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [h, h, h, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

theorem relocProfile_add_le (S' : Lattice) (hN : 1 ≤ n) {V₁ V₂ : SectorConfig n → ℝ}
    (h₁ : AEStronglyMeasurable V₁ (fermionConfigMeasure S' n))
    (h₂ : AEStronglyMeasurable V₂ (fermionConfigMeasure S' n)) (U : Set Cell) (hU : MeasurableSet U) :
    ∀ᵐ x ∂fermionConfigMeasure S' n, relocProfile S' hN (fun z => V₁ z + V₂ z) U x ≤
      2 * relocProfile S' hN V₁ U x + 2 * relocProfile S' hN V₂ U x := by
  have m₁ := (relocDiff_aestronglyMeasurable S' hN h₁).prodMk_left
  have m₂ := (relocDiff_aestronglyMeasurable S' hN h₂).prodMk_left
  have hs : MeasurableSet (Prod.fst ⁻¹' U : Set (Cell × Fin 2)) := measurable_fst hU
  filter_upwards [m₁, m₂] with x hx₁ hx₂
  unfold relocProfile
  have f₁ : AEMeasurable (fun r => (Prod.fst ⁻¹' U).indicator
      (fun r => ‖V₁ (Function.update x ⟨0, hN⟩ r) - V₁ x‖ₑ^2) r) (spaceSpinMeasure S') :=
    (hx₁.aemeasurable.eNorm.pow_const 2).indicator hs
  have f₂ : AEMeasurable (fun r => (Prod.fst ⁻¹' U).indicator
      (fun r => ‖V₂ (Function.update x ⟨0, hN⟩ r) - V₂ x‖ₑ^2) r) (spaceSpinMeasure S') :=
    (hx₂.aemeasurable.eNorm.pow_const 2).indicator hs
  rw [← lintegral_const_mul'' _ f₁, ← lintegral_const_mul'' _ f₂, ← lintegral_add_left' (f₁.const_mul _)]
  refine lintegral_mono fun r => ?_
  by_cases hr : r ∈ Prod.fst ⁻¹' U
  · simp only [Set.indicator_of_mem hr]
    have e : V₁ (Function.update x ⟨0, hN⟩ r) + V₂ (Function.update x ⟨0, hN⟩ r) - (V₁ x + V₂ x) =
        (V₁ (Function.update x ⟨0, hN⟩ r) - V₁ x) + (V₂ (Function.update x ⟨0, hN⟩ r) - V₂ x) := by ring
    rw [e]
    exact enorm_add_sq_le _ _
  · simp [Set.indicator_of_notMem hr]

theorem relocProfile_aemeasurable (S' : Lattice) (hN : 1 ≤ n) {V : SectorConfig n → ℝ}
    (hV : AEStronglyMeasurable V (fermionConfigMeasure S' n)) (U : Set Cell) (hU : MeasurableSet U) :
    AEMeasurable (relocProfile S' hN V U) (fermionConfigMeasure S' n) := by
  have hs : MeasurableSet (Prod.fst ⁻¹' U : Set (Cell × Fin 2)) := measurable_fst hU
  have hF : AEMeasurable (fun p : SectorConfig n × (Cell × Fin 2) =>
      (Prod.fst ⁻¹' U).indicator (fun r => ‖V (Function.update p.1 ⟨0, hN⟩ r) - V p.1‖ₑ^2) p.2)
      ((fermionConfigMeasure S' n).prod (spaceSpinMeasure S')) := by
    have h := ((relocDiff_aestronglyMeasurable S' hN hV).aemeasurable.eNorm.pow_const 2).indicator
      (measurable_snd hs)
    refine h.congr (.of_forall fun p => ?_)
    by_cases hp : p.2.1 ∈ U <;> simp [Set.indicator, hp]
  exact hF.lintegral_prod_right'

end Profile

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

theorem GibbsCell.relocProfileCost_add_le (B : GibbsCell M β l hl) {V₁ V₂ : SectorConfig (M.q*l^3) → ℝ}
    (h₁ : AEStronglyMeasurable V₁ (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)))
    (h₂ : AEStronglyMeasurable V₂ (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)))
    (y : Phys) {a : ℝ} (ha : 0 < a) (t : ℕ) :
    B.relocProfileCost (fun z => V₁ z + V₂ z) y ha t ≤
      2 * B.relocProfileCost V₁ y ha t + 2 * B.relocProfileCost V₂ y ha t := by
  have hN := particles_pos M hl
  have hU : MeasurableSet (countWindow (Λ.supercell l hl) y (a/2)) := measurableSet_radialCoreBall _ y _
  let w (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ := ENNReal.ofReal ((1 + taggedCount (countWindow (Λ.supercell l hl) y (a/2)) x) *
      ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, hN⟩).1)^2)
  have hw : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul (measurable_const.add (measurable_taggedCount hU)) ?_)
    have hm : Measurable (fun x : SectorConfig (M.q*l^3) => (x ⟨0, hN⟩).1) := by fun_prop
    exact ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val.continuous.measurable.comp hm).pow_const 2
  have hψ : Measurable (fun x => ‖B.ψ t x‖ₑ^2) := (Lp.stronglyMeasurable (B.ψ t)).measurable.eNorm.pow_const 2
  have g₁ : AEMeasurable (fun x => w x * relocProfile (Λ.supercell l hl) hN V₁ (countWindow (Λ.supercell l hl) y (a/2)) x *
      ‖B.ψ t x‖ₑ^2) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) :=
    (hw.aemeasurable.mul (relocProfile_aemeasurable _ hN h₁ _ hU)).mul hψ.aemeasurable
  have g₂ : AEMeasurable (fun x => w x * relocProfile (Λ.supercell l hl) hN V₂ (countWindow (Λ.supercell l hl) y (a/2)) x *
      ‖B.ψ t x‖ₑ^2) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) :=
    (hw.aemeasurable.mul (relocProfile_aemeasurable _ hN h₂ _ hU)).mul hψ.aemeasurable
  unfold GibbsCell.relocProfileCost
  change _ * ∫⁻ x, w x * _ * _ ∂_ ≤ 2 * (_ * ∫⁻ x, w x * _ * _ ∂_) + 2 * (_ * ∫⁻ x, w x * _ * _ ∂_)
  rw [mul_left_comm 2, mul_left_comm 2, ← mul_add, ← lintegral_const_mul'' _ g₁, ← lintegral_const_mul'' _ g₂,
    ← lintegral_add_left' (g₁.const_mul _)]
  refine mul_le_mul' le_rfl (lintegral_mono_ae ((relocProfile_add_le _ hN h₁ h₂ _ hU).mono fun x hx => ?_))
  calc w x * relocProfile (Λ.supercell l hl) hN (fun z => V₁ z + V₂ z) (countWindow (Λ.supercell l hl) y (a/2)) x *
        ‖B.ψ t x‖ₑ^2
      ≤ w x * (2 * relocProfile (Λ.supercell l hl) hN V₁ (countWindow (Λ.supercell l hl) y (a/2)) x +
          2 * relocProfile (Λ.supercell l hl) hN V₂ (countWindow (Λ.supercell l hl) y (a/2)) x) * ‖B.ψ t x‖ₑ^2 := by
        gcongr
    _ = _ := by ring

/-! ## The profile bound at one radius -/

/-- The relocation profile bound of `V` at one window radius `a`. -/
def RelocationProfileBoundAt (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (V : CellPotential Λ M β)
    (W : ShellCost Λ M β) (k : ℕ) (a : ℝ) (ha : 0 < a) : Prop :=
  ∃ A C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
    ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * B.relocProfileCost (V l hl B) y ha t ≤
      ENNReal.ofReal (A + C * W l hl B y a ha J k)

/-- **Splitting the profile bound.** If `V = V₁ + V₂` with both parts
a.e.-measurable, the profile bounds of the parts give that of `V`. -/
theorem RelocationProfileBoundAt.add {V V₁ V₂ : CellPotential Λ M β} {W : ShellCost Λ M β} {k : ℕ}
    {a : ℝ} {ha : 0 < a}
    (hsum : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) x, V l hl B x = V₁ l hl B x + V₂ l hl B x)
    (m₁ : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      AEStronglyMeasurable (V₁ l hl B) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)))
    (m₂ : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl),
      AEStronglyMeasurable (V₂ l hl B) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)))
    (hW : ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ), 0 ≤ W l hl B y a ha J k)
    (b₁ : RelocationProfileBoundAt Λ M β V₁ W k a ha) (b₂ : RelocationProfileBoundAt Λ M β V₂ W k a ha) :
    RelocationProfileBoundAt Λ M β V W k a ha := by
  obtain ⟨A₁, C₁, hC₁, e₁⟩ := b₁
  obtain ⟨A₂, C₂, hC₂, e₂⟩ := b₂
  refine ⟨2 * max A₁ 0 + 2 * max A₂ 0, 2 * C₁ + 2 * C₂, by positivity, ?_⟩
  filter_upwards [e₁, e₂, hW] with l h₁ h₂ hWl hl B y J
  have hV : V l hl B = fun z => V₁ l hl B z + V₂ l hl B z := funext (hsum l hl B)
  have w0 := hWl hl B y J
  have r₁ : ENNReal.ofReal (A₁ + C₁ * W l hl B y a ha J k) ≤ ENNReal.ofReal (max A₁ 0 + C₁ * W l hl B y a ha J k) :=
    ENNReal.ofReal_le_ofReal (by linarith [le_max_left A₁ 0])
  have r₂ : ENNReal.ofReal (A₂ + C₂ * W l hl B y a ha J k) ≤ ENNReal.ofReal (max A₂ 0 + C₂ * W l hl B y a ha J k) :=
    ENNReal.ofReal_le_ofReal (by linarith [le_max_left A₂ 0])
  calc ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * B.relocProfileCost (V l hl B) y ha t
      ≤ ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
          (2 * B.relocProfileCost (V₁ l hl B) y ha t + 2 * B.relocProfileCost (V₂ l hl B) y ha t) := by
        gcongr with t _
        rw [hV]
        exact B.relocProfileCost_add_le (m₁ l hl B) (m₂ l hl B) y ha t
    _ = 2 * ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * B.relocProfileCost (V₁ l hl B) y ha t +
          2 * ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) * B.relocProfileCost (V₂ l hl B) y ha t := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ 2 * ENNReal.ofReal (max A₁ 0 + C₁ * W l hl B y a ha J k) +
          2 * ENNReal.ofReal (max A₂ 0 + C₂ * W l hl B y a ha J k) := by
        gcongr
        · exact (h₁ hl B y J).trans r₁
        · exact (h₂ hl B y J).trans r₂
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ## Measurability of the Coulomb energy -/

private theorem tag_shift (S' : Lattice) (c : Cell) :
    QuasiMeasurePreserving (fun x : Cell × Fin 2 => x.1 - c) (spaceSpinMeasure S') μcell := by
  have h : MeasurePreserving (fun p : Cell => p + -c) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_right _ _
  have hp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S') (cellMeasure S') :=
    Measure.quasiMeasurePreserving_fst
  have p : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S') μcell :=
    ⟨measurable_fst.aemeasurable, hp.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  simpa only [sub_eq_add_neg, Function.comp_def] using h.quasiMeasurePreserving.comp p

private theorem tag_difference (S' : Lattice) {n : ℕ} (i j : Fin n) (hne : j ≠ i) :
    QuasiMeasurePreserving (fun x : Fin n → Cell × Fin 2 => (x i).1 - (x j).1)
      (fermionConfigMeasure S' n) μcell := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    let f := fun t : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => t.1.1 - (t.2 k).1
    have hf : QuasiMeasurePreserving f ((spaceSpinMeasure S').prod (fermionConfigMeasure S' n)) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => tag_shift S' (y k).1)
    exact hf.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S') i).quasiMeasurePreserving

/-- The Coulomb energy of any a.e.-measurable kernel is a.e.-measurable on
configuration space. -/
theorem coulomb_aestronglyMeasurable (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : AEStronglyMeasurable G μcell) :
    AEStronglyMeasurable (coulomb M l hl G) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
  classical
  let _ := M.fintypeSite
  have e : coulomb M l hl G = fun x => (∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)) -
      ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
        M.charge b * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j b))) := by
    funext x; rfl
  rw [e]
  have h1 : AEStronglyMeasurable (fun x : SectorConfig (M.q*l^3) => ∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
    exact hG.comp_quasiMeasurePreserving (tag_difference _ i j (Finset.mem_Iio.mp hj).ne)
  have h2 : AEStronglyMeasurable (fun x : SectorConfig (M.q*l^3) => ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
        M.charge b * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j b))))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun b _ => ?_
    exact aestronglyMeasurable_const.mul (hG.comp_quasiMeasurePreserving ((tag_shift _ _).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (M.q*l^3) => spaceSpinMeasure (Λ.supercell l hl)) i)))
  exact h1.sub h2

/-- **`CoulombRelocationCost` from the anchor-free relocation profile cost** of
the actual Coulomb energy (wide cost). -/
theorem coulombRelocationCost_of_profile {k : ℕ}
    (h : RelocationProfileCost Λ M β (fun l hl B => coulomb M l hl B.green) wideCost k) :
    CoulombRelocationCost Λ M β wideCost k :=
  potentialRelocationCost_of_profile
    (fun l hl B => coulomb_aestronglyMeasurable M l hl B.green_eq.1.aestronglyMeasurable)
    (fun _ ha => wideCost_eventually_nonneg ha |>.mono fun _ h hl' B y J => h hl' B y J k) h

/-! ## The smear split -/

theorem smearPair_continuous (S' : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S' G) (η : NeutralSmear) :
    Continuous (smearPair S' G η) := by
  have c1 : Continuous (periodizedSmear S' η.profile) :=
    continuous_of_isSmoothCell (periodizedSmear_smooth S' η.smooth η.compact)
  have c2 : Continuous (smearedPotential S' G η [(1,0)]) :=
    continuous_of_isSmoothCell (smearedPotential_contDiff S' hG η _)
  have hc : Continuous (fun p : Cell × Cell => periodizedSmear S' η.profile (p.2 - p.1) *
      smearedPotential S' G η [(1,0)] p.2) :=
    (c1.comp (continuous_snd.sub continuous_fst)).mul (c2.comp continuous_snd)
  have := continuous_parametric_integral_of_continuous (μ := cellMeasure S') (s := univ)
    (f := fun d θ => periodizedSmear S' η.profile (θ - d) * smearedPotential S' G η [(1,0)] θ) hc isCompact_univ
  have e : smearPair S' G η = fun d => ∫ θ, periodizedSmear S' η.profile (θ - d) *
      smearedPotential S' G η [(1,0)] θ ∂cellMeasure S' := rfl
  rw [e]
  simpa only [Measure.restrict_univ] using this

theorem symmetricSmearPair_continuous (S' : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S' G)
    (η : NeutralSmear) : Continuous (symmetricSmearPair S' G η) :=
  ((smearPair_continuous S' hG η).add ((smearPair_continuous S' hG η).comp continuous_neg)).div_const 2

/-- The smeared (long-range) part of the Coulomb energy of a Gibbs cell. -/
def smearedCoulomb (η : NeutralSmear) : CellPotential Λ M β :=
  fun l hl B => coulomb M l hl (symmetricSmearPair (Λ.supercell l hl) B.green η)

/-- The short part of the Coulomb energy of a Gibbs cell: the Coulomb energy
of the kernel `G - K_η`. -/
def shortCoulomb (η : NeutralSmear) : CellPotential Λ M β :=
  fun l hl B => coulomb M l hl (fun θ => B.green θ - symmetricSmearPair (Λ.supercell l hl) B.green η θ)

theorem coulomb_smear_split (η : NeutralSmear) (B : GibbsCell M β l hl) (x : SectorConfig (M.q*l^3)) :
    coulomb M l hl B.green x = smearedCoulomb η l hl B x + shortCoulomb η l hl B x := by
  have e : B.green = symmetricSmearPair (Λ.supercell l hl) B.green η +
      fun θ => B.green θ - symmetricSmearPair (Λ.supercell l hl) B.green η θ := by
    funext θ; simp
  rw [e, coulomb_add]
  simp only [smearedCoulomb, shortCoulomb]

/-- **Short relocation profile bound.** For every smear
of radius at most `a/8`, the short part of the Coulomb energy has the
relocation profile bound on windows of every small radius `a`. -/
def ShortRelocationProfile (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ (η : NeutralSmear) (r : ℝ), GreenSmear r η.profile → 8 * r ≤ a →
    RelocationProfileBoundAt Λ M β (shortCoulomb η) W k a ha

/-- **Smeared relocation profile bound (the far-field
fluctuation cost).** On windows of every small radius `a` there is a smear of
radius at most `a/8` for which the smeared Coulomb energy has the relocation
profile bound. -/
def SmearedRelocationProfile (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ (η : NeutralSmear) (r : ℝ), GreenSmear r η.profile ∧ 8 * r ≤ a ∧
    RelocationProfileBoundAt Λ M β (smearedCoulomb η) W k a ha

/-- **`CoulombRelocationCost` from the short and the smeared profile bounds.** -/
theorem coulombRelocationCost_of_smear_split {k : ℕ} (hs : ShortRelocationProfile Λ M β wideCost k)
    (hf : SmearedRelocationProfile Λ M β wideCost k) : CoulombRelocationCost Λ M β wideCost k := by
  apply coulombRelocationCost_of_profile
  obtain ⟨a₁, ha₁, hs⟩ := hs
  obtain ⟨a₂, ha₂, hf⟩ := hf
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun a ha hle => ?_⟩
  obtain ⟨η, r, hη, hr, bf⟩ := hf a ha (hle.trans (min_le_right _ _))
  have bs := hs a ha (hle.trans (min_le_left _ _)) η r hη hr
  refine RelocationProfileBoundAt.add (V₁ := smearedCoulomb η) (V₂ := shortCoulomb η)
    (fun l hl B x => coulomb_smear_split η B x) (fun l hl B => ?_) (fun l hl B => ?_)
    (wideCost_eventually_nonneg ha |>.mono fun _ h hl' B y J => h hl' B y J k) bf bs
  · exact coulomb_aestronglyMeasurable M l hl
      (symmetricSmearPair_continuous _ B.green_eq η).measurable.aestronglyMeasurable
  · exact coulomb_aestronglyMeasurable M l hl (B.green_eq.1.aestronglyMeasurable.sub
      (symmetricSmearPair_continuous _ B.green_eq η).measurable.aestronglyMeasurable)

end ThermalCrystals.PhysicalBoundary
