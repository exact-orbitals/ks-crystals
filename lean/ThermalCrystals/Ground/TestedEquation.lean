module

public import ThermalCrystals.Ground.ModeEquation
public import ThermalCrystals.Ground.ProductEnergyTest

/-! # The column equation tested against one form vector

Let `f = P h` be the masked part of a solution `h` of the column equation, with two weak
derivatives in every coordinate, and let `v` be the form-valued function with `I v = f`. If a form
vector `Θ` is fixed by the mask, then for almost every point `z`
`⟨v, Θ⟩ - ½ ∑ᵢ ⟨∂ᵢ∂ᵢ f, IΘ⟩` is the pairing of the source with `IΘ` (`ColumnEquation.tested`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Functions

variable {n : ℕ} {U : Set (Euclid n)}

/-- A locally square-integrable real function with vanishing integral against every cutoff in `U`
vanishes almost everywhere in `U`. -/
theorem ae_zero_of_tests (openU : IsOpen U) {f : Euclid n → ℝ} (hf : LocallyL2 U f)
    (zero : ∀ φ : Cutoff n, tsupport (⇑φ) ⊆ U → ∫ z, φ z * f z = 0) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → f z = 0 := by
  have weak : HasWeakDerivative U 0 (fun _ => (0:ℝ)) f := fun φ hφ => by
    simp only [Multiset.card_zero, pow_zero, one_smul, smul_zero, integral_zero]
    exact (zero φ hφ).symm
  exact weak.unique openU hf locallyL2_zero (HasWeakDerivative.refl _)

end Functions

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {I : F →L[ℝ] H} {N P : H →L[ℝ] H} {U : Set (Euclid 6)} {κ ζ : ℝ} {g : Euclid 6 → H}
  {w : energyGraph 6 I}

/-- What the test vector `Θ` needs: the masks fix it, and the form pairing with `Θ` sees only the
masked part. -/
structure LocalTest (I : F →L[ℝ] H) (N P : H →L[ℝ] H) (Θ : F) : Prop where
  fixed : N (I Θ) = I Θ
  sym : ∀ x, inner ℝ (P x) (I Θ) = inner ℝ x (I Θ)
  form : ∀ x y, I y = P (I x) → inner ℝ y Θ = inner ℝ x Θ

variable {Θ : F}

theorem yGraphTest_gradient {n : ℕ} (I : F →L[ℝ] H) (φ : Cutoff n) (Θ : F) (i : Fin n) :
    energyGradient I i (yGraphTest I φ φ.contDiff φ.hasCompactSupport Θ) =
      jetColumn fun z => cutDeriv i φ z • I Θ := by
  change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • jetColumn fun z => cutDeriv i φ z • I Θ) = _
  rw [smul_smul, mul_inv_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_smul]

theorem jetColumn_cutoff {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (φ : Cutoff n) (x : V) :
    ⇑(jetColumn fun z => φ z • x) =ᵐ[volume] fun z => φ z • x :=
  jetColumn_ae ((φ.continuous.smul continuous_const).memLp_of_hasCompactSupport
    φ.hasCompactSupport.smul_right)

/-- The pairing of a column with a product test. -/
theorem inner_cutoff {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (u : Column n V) (φ : Cutoff n) (x : V) :
    inner ℝ u (jetColumn fun z => φ z • x) = ∫ z, φ z * inner ℝ (u z) x := by
  rw [L2.inner_def]
  refine integral_congr_ae ((jetColumn_cutoff φ x).mono fun z h => ?_)
  simp only [h, real_inner_smul_right]

/-- The product of a cutoff and a form vector. -/
def productTest (I : F →L[ℝ] H) (φ : Cutoff 6) (Θ : F) : energyGraph 6 I :=
  yGraphTest I φ φ.contDiff φ.hasCompactSupport Θ

theorem productTest_value (φ : Cutoff 6) :
    energyValue I (productTest I φ Θ) = jetColumn fun z => φ z • I Θ := by
  refine Lp.ext ?_
  filter_upwards [I.coeFn_compLpL (jetColumn fun z => φ z • Θ), jetColumn_cutoff φ Θ,
    jetColumn_cutoff φ (I Θ)] with z h₁ h₂ h₃
  exact h₁.trans (by rw [h₂, h₃, map_smul])

/-- The energy pairing with a product test. -/
theorem inner_productTest (w : energyGraph 6 I) (φ : Cutoff 6) :
    inner ℝ w (productTest I φ Θ) = (∫ z, φ z * inner ℝ (energyTransverse I w z) Θ) +
      (1/2:ℝ) * ∑ i, ∫ z, cutDeriv i φ z * inner ℝ (energyGradient I i w z) (I Θ) := by
  rw [energy_inner]
  refine congrArg₂ (· + ·) (inner_cutoff _ φ Θ) (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  exact (congrArg _ (yGraphTest_gradient I φ Θ i)).trans (inner_cutoff _ (cutDeriv i φ) (I Θ))

/-- The equation against the product of a cutoff and the test vector. -/
theorem ColumnEquation.product_test (eq : ColumnEquation I N U κ ζ g w) (fixed : N (I Θ) = I Θ)
    (φ : Cutoff 6) (hφ : tsupport (⇑φ) ⊆ U) :
    (∫ z, φ z * inner ℝ (energyTransverse I w z) Θ) +
        (1/2:ℝ) * ∑ i, ∫ z, cutDeriv i φ z * inner ℝ (energyGradient I i w z) (I Θ) =
      ∫ z, φ z * inner ℝ (g z + κ • energyValue I w z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z) (I Θ) := by
  obtain ⟨G, source, law⟩ := eq.source
  have value : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      energyValue I (productTest I φ Θ) z = φ z • I Θ := by
    rw [productTest_value]
    exact jetColumn_cutoff φ (I Θ)
  have key := law (productTest I φ Θ) ⟨tsupport (⇑φ), φ.hasCompactSupport, hφ,
    value.mono fun z h hz => h.trans (by rw [image_eq_zero_of_notMem_tsupport hz, zero_smul])⟩
    (value.mono fun z h => by rw [h, map_smul, fixed])
  rw [inner_productTest, productTest_value, inner_cutoff] at key
  refine key.trans (integral_congr_ae (source.mono fun z h => ?_))
  by_cases hz : z ∈ tsupport (⇑φ)
  · exact congrArg (fun x => φ z * inner ℝ x (I Θ)) (h (hφ hz))
  · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- Integration by parts against a product test, for the masked part. -/
private theorem gradient_test {S : Set (Multiset (Fin 6))} {J : Multiset (Fin 6) → Euclid 6 → H}
    (openU : IsOpen U) (t : LocalTest I N P Θ) (jet : LocalJet U S J) {i : Fin 6} (one : {i} ∈ S)
    (two : i ::ₘ {i} ∈ S)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → P (energyValue I w z) = J 0 z)
    (φ : Cutoff 6) (hφ : tsupport (⇑φ) ⊆ U) :
    ∫ z, cutDeriv i φ z * inner ℝ (energyGradient I i w z) (I Θ) =
      -∫ z, φ z * inner ℝ (J (i ::ₘ {i}) z) (I Θ) := by
  have weak := (jet.weak _ one).step (jet.weak _ two)
  have scalar := hasWeakDerivative_single.mp
    (weak.fibre (jet.mem _ one) (jet.mem _ two) (innerSLFlip ℝ (I Θ))) φ hφ
  refine Eq.trans (integral_congr_ae ?_) scalar
  filter_upwards [jet_gradient openU jet agree one] with z h
  by_cases hz : z ∈ tsupport (⇑φ)
  · change _ = cutDeriv i φ z * inner ℝ (J {i} z) (I Θ)
    rw [← h (hφ hz), t.sym]
  · have : cutDeriv i φ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_cutDeriv i φ h)
    simp only [this, zero_mul, zero_smul]

theorem abs_directionY_le (k : Fin 3) (z : Euclid 6) : |tagY z k / ‖tagY z‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (PiLp.norm_apply_le (tagY z) k) (norm_nonneg _)

theorem measurable_directionY (k : Fin 3) : Measurable fun z : Euclid 6 => tagY z k / ‖tagY z‖ :=
  (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp tagY.continuous).measurable).div
    tagY.continuous.norm.measurable

private theorem locallyL2_sum {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {W : Set (Euclid n)} {m : ℕ} {u : Fin m → Euclid n → V}
    (h : ∀ i, LocallyL2 W (u i)) : LocallyL2 W fun z => ∑ i, u i z :=
  LocallyL2.multisetSum Finset.univ.val fun i _ => h i

/-- The source of a column equation is locally square integrable. -/
theorem ColumnEquation.locallyL2 (eq : ColumnEquation I N U κ ζ g w) : LocallyL2 U g := by
  obtain ⟨G, source, -⟩ := eq.source
  have drift : LocallyL2 U fun z => ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z :=
    locallyL2_sum fun k =>
      LocallyL2.bounded (Lp.locallyL2 _) (measurable_directionY k) (abs_directionY_le k)
  have all := ((Lp.locallyL2 G (U := U)).add
    ((Lp.locallyL2 (energyValue I w)).fibre (-κ • ContinuousLinearMap.id ℝ H))).add
      (drift.fibre (ζ • ContinuousLinearMap.id ℝ H))
  refine all.congr (source.mono fun z h hz => ?_)
  simp only [h hz, _root_.smul_apply, ContinuousLinearMap.id_apply]
  module

/-- The source of the equation, written with the jet of the masked part. -/
def testedSource (κ ζ : ℝ) (g : Euclid 6 → H) (J : Multiset (Fin 6) → Euclid 6 → H) (z : Euclid 6) :
    H :=
  g z + κ • J 0 z - ζ • ∑ k, (tagY z k / ‖tagY z‖) • J {letterY k} z

theorem locallyL2_testedSource {S : Set (Multiset (Fin 6))} {J : Multiset (Fin 6) → Euclid 6 → H}
    (jet : LocalJet U S J) (one : ∀ i, {i} ∈ S) (hg : LocallyL2 U g) (κ ζ : ℝ) :
    LocallyL2 U (testedSource κ ζ g J) := by
  have zero : (0 : Multiset (Fin 6)) ∈ S := jet.lower (Multiset.zero_le {0}) (one 0)
  have drift : LocallyL2 U fun z => ∑ k, (tagY z k / ‖tagY z‖) • J {letterY k} z :=
    locallyL2_sum fun k =>
      LocallyL2.bounded (jet.mem _ (one _)) (measurable_directionY k) (abs_directionY_le k)
  have all := (hg.add ((jet.mem 0 zero).fibre (κ • ContinuousLinearMap.id ℝ H))).add
    (drift.fibre (-ζ • ContinuousLinearMap.id ℝ H))
  refine all.congr (.of_forall fun z _ => ?_)
  rw [testedSource, sub_eq_add_neg, ← neg_smul]
  rfl

/-- The source against the test vector does not see the mask. -/
private theorem source_test {S : Set (Multiset (Fin 6))} {J : Multiset (Fin 6) → Euclid 6 → H}
    (openU : IsOpen U) (t : LocalTest I N P Θ) (jet : LocalJet U S J) (one : ∀ i, {i} ∈ S)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → P (energyValue I w z) = J 0 z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      inner ℝ (g z + κ • energyValue I w z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z) (I Θ) =
        inner ℝ (testedSource κ ζ g J z) (I Θ) := by
  have gradient (k : Fin 3) := jet_gradient openU jet agree (one (letterY k))
  filter_upwards [agree, ae_all_iff.mpr gradient] with z h₁ h₂ hz
  simp only [testedSource, inner_sub_left, inner_add_left, real_inner_smul_left, sum_inner,
    ← h₁ hz, ← h₂ _ hz, t.sym]

/-- **The equation of the masked part against one form vector.** -/
theorem ColumnEquation.tested {S : Set (Multiset (Fin 6))} {J : Multiset (Fin 6) → Euclid 6 → H}
    {v : Euclid 6 → F} (eq : ColumnEquation I N U κ ζ g w) (openU : IsOpen U)
    (t : LocalTest I N P Θ) (jet : LocalJet U S J) (one : ∀ i, {i} ∈ S) (two : ∀ i, i ::ₘ {i} ∈ S)
    (agree : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → P (energyValue I w z) = J 0 z)
    (hv : LocallyL2 U v)
    (image : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U → I (v z) = J 0 z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      inner ℝ (v z) Θ - (1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ) =
        inner ℝ (testedSource κ ζ g J z) (I Θ) := by
  have form : LocallyL2 U fun z => inner ℝ (v z) Θ := hv.fibre (innerSLFlip ℝ Θ)
  have source : LocallyL2 U fun z => inner ℝ (testedSource κ ζ g J z) (I Θ) :=
    (locallyL2_testedSource jet one eq.locallyL2 κ ζ).fibre (innerSLFlip ℝ (I Θ))
  have second (i : Fin 6) : LocallyL2 U fun z => inner ℝ (J (i ::ₘ {i}) z) (I Θ) :=
    (jet.mem _ (two i)).fibre (innerSLFlip ℝ (I Θ))
  have laplace : LocallyL2 U fun z => (1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ) :=
    (locallyL2_sum second).fibre ((1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have transverse : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
      inner ℝ (energyTransverse I w z) Θ = inner ℝ (v z) Θ := by
    filter_upwards [I.coeFn_compLpL (energyTransverse I w), agree, image] with z h₁ h₂ h₃ hz
    exact (t.form _ _ ((h₃ hz).trans ((h₂ hz).symm.trans (congrArg P h₁)))).symm
  have zero := ae_zero_of_tests openU ((form.add (laplace.fibre (-ContinuousLinearMap.id ℝ ℝ))).add
    (source.fibre (-ContinuousLinearMap.id ℝ ℝ))) fun φ hφ => ?_
  · refine zero.mono fun z h hz => ?_
    have h := h hz
    simp only [_root_.neg_apply, ContinuousLinearMap.id_apply] at h
    linarith
  have law := eq.product_test t.fixed φ hφ
  have first : ∫ z, φ z * inner ℝ (energyTransverse I w z) Θ = ∫ z, φ z * inner ℝ (v z) Θ := by
    refine integral_congr_ae (transverse.mono fun z h => ?_)
    by_cases hz : z ∈ tsupport (⇑φ)
    · exact congrArg _ (h (hφ hz))
    · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have right : ∫ z, φ z * inner ℝ (g z + κ • energyValue I w z -
        ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z) (I Θ) =
      ∫ z, φ z * inner ℝ (testedSource κ ζ g J z) (I Θ) := by
    refine integral_congr_ae ((source_test (g := g) (κ := κ) (ζ := ζ) openU t jet one
      agree).mono fun z h => ?_)
    by_cases hz : z ∈ tsupport (⇑φ)
    · exact congrArg _ (h (hφ hz))
    · simp only [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  rw [first, right, Finset.sum_congr rfl fun i _ =>
    gradient_test openU t jet (one i) (two i) agree φ hφ, Finset.sum_neg_distrib] at law
  have int₁ : Integrable fun z => φ z * inner ℝ (v z) Θ := form.integrable hφ
  have int₂ (i : Fin 6) : Integrable fun z => φ z * inner ℝ (J (i ::ₘ {i}) z) (I Θ) :=
    (second i).integrable hφ
  have int₃ : Integrable fun z => φ z * inner ℝ (testedSource κ ζ g J z) (I Θ) :=
    source.integrable hφ
  have sum : ∫ z, φ z * ((1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ)) =
      (1/2:ℝ) * ∑ i, ∫ z, φ z * inner ℝ (J (i ::ₘ {i}) z) (I Θ) := by
    rw [← integral_finsetSum _ fun i _ => int₂ i, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have int₄ : Integrable fun z => φ z * ((1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ)) :=
    laplace.integrable hφ
  have split : ∫ z, φ z * (inner ℝ (v z) Θ +
      (-ContinuousLinearMap.id ℝ ℝ) ((1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ)) +
      (-ContinuousLinearMap.id ℝ ℝ) (inner ℝ (testedSource κ ζ g J z) (I Θ))) =
      ∫ z, (φ z * inner ℝ (v z) Θ - φ z * ((1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ))) -
        φ z * inner ℝ (testedSource κ ζ g J z) (I Θ) := by
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [_root_.neg_apply, ContinuousLinearMap.id_apply]
    ring
  have outer := integral_sub (f := fun z => φ z * inner ℝ (v z) Θ -
    φ z * ((1/2:ℝ) * ∑ i, inner ℝ (J (i ::ₘ {i}) z) (I Θ))) (int₁.sub int₄) int₃
  have within := integral_sub int₁ int₄
  refine split.trans (outer.trans ?_)
  linarith

end ThermalCrystals.Ground.LiftRegularity
