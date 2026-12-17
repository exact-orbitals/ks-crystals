import ThermalCrystals.SharedCountCalibratedPlacement
import ThermalCrystals.SharedCountCalibratedSelf
import ThermalCrystals.SharedCountSignedReadouts
import ThermalCrystals.SharedCountClassicalInputs

/-!
# Classical smear identity for the calibrated trial

For each crowded placement chart of a `CalibratedWindow`, an accepted old inside
list `z` and an exterior list `b`, the right side of
`GibbsIntegratedWindowTrial.Interactions` minus the old inside-involving point
energy equals `blobCoulombChange` at `x = chamberJoin e (z, b)` (evaluated with
the measurable even representative `evenGreen`) plus the chart bank error
`(C / l) * (n + 2) / 2`.

1. **Smear recentering and convolution identities** (`PhysicalBoundary`):
   `(blobRoot u a y q)^2 = blobProfile u a y (q - y)` recenters `periodizedSmear`
   by `X = greenProjection S y`; pairing one or two shifted `periodizedSmear`
   factors against any `μcell`-integrable Green kernel `G` yields `smearPotential`
   and `smearPotential` of `blobPairProfile`.
2. **Chart and `CalibratedWindow` classical identity** (`BlobBudget` and
   `PhysicalBoundary`): unordered-pair sum algebra converts the double blob sum
   into `labelPairs` plus diagonal self terms without assuming monotonicity of
   the chart enumeration, matching `blobCoulombChange`.
3. **Gate-support error bound, Borel measurability, and a.e. equivalence**
   (`PhysicalBoundary.CalibratedWindow`): bounds `(d.C / l) * (n + 2) / 2` by
   `(max 0 d.C * A) * K^(3/2)`, proves Borel measurability of the `evenGreen`
   `blobCoulombChange` for `placement_lintegral`, and identifies it almost
   everywhere with `w.trial.coulomb`.
-/

noncomputable section
open MeasureTheory Set Finset Filter Metric
open scoped Convolution ENNReal

namespace ThermalCrystals.PhysicalBoundary
open BlobBudget RadialCountGate

private instance classicalNegInvariant : μcell.IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

private instance classicalAddHaar : μcell.IsAddHaarMeasure := by
  unfold μcell
  infer_instance

private theorem toCell_sub_eq (u v : Fin 3 → ℝ) : toCell (u - v) = toCell u - toCell v := rfl

private theorem toCell_neg_eq (u : Fin 3 → ℝ) : toCell (-u) = -toCell u := rfl

private theorem fromCoord_add_eq (S : Lattice) (u v : Fin 3 → ℝ) :
    fromCoord S (u + v) = fromCoord S u + fromCoord S v := by
  simp only [fromCoord, Matrix.mulVec_add, WithLp.toLp_add]

private theorem fromCoord_sub_eq (S : Lattice) (u v : Fin 3 → ℝ) :
    fromCoord S (u - v) = fromCoord S u - fromCoord S v := by
  simp only [fromCoord, Matrix.mulVec_sub, WithLp.toLp_sub]

private theorem fromCoord_neg_eq (S : Lattice) (u : Fin 3 → ℝ) :
    fromCoord S (-u) = -fromCoord S u := by
  simp only [fromCoord, Matrix.mulVec_neg, WithLp.toLp_neg]

private theorem liftId_add (S : Lattice) (x y : Phys) :
    S.lift (id : Cell → Cell) (x + y) = S.lift id x + S.lift id y := by
  have he : (fun j => (x + y : Phys) j) = (fun j => x j) + fun j => y j := rfl
  ext i
  change ((S.A⁻¹.mulVec (fun j => (x + y : Phys) j) i : ℝ) : UnitAddCircle) =
    ((S.A⁻¹.mulVec (fun j => x j) i : ℝ) : UnitAddCircle) +
      ((S.A⁻¹.mulVec (fun j => y j) i : ℝ) : UnitAddCircle)
  rw [he, Matrix.mulVec_add, Pi.add_apply, AddCircle.coe_add]

private theorem liftId_neg (S : Lattice) (x : Phys) :
    S.lift (id : Cell → Cell) (-x) = -(S.lift id x) := by
  have he : (fun j => (-x : Phys) j) = -(fun j => x j) := rfl
  ext i
  change ((S.A⁻¹.mulVec (fun j => (-x : Phys) j) i : ℝ) : UnitAddCircle) =
    -((S.A⁻¹.mulVec (fun j => x j) i : ℝ) : UnitAddCircle)
  rw [he, Matrix.mulVec_neg, Pi.neg_apply, AddCircle.coe_neg]

/-! ### Smear recentering, parity, and `smearPotential` invariances -/

/-- **Recentering `(blobRoot u a y q)^2` in `periodizedSmear`.** When `y`
projects to `X` on the supercell torus, periodizing `(blobRoot u a y ·)^2`
shifts `periodizedSmear S (blobProfile u a y)` by `X`. -/
theorem periodizedSmear_blobRoot_sq (S : Lattice) (u : Phys → ℝ) (a : ℝ) (y : Phys)
    {X : Cell} (hX : greenProjection S y = X) (θ : Cell) :
    periodizedSmear S (fun q => (blobRoot u a y q) ^ 2) θ =
      periodizedSmear S (blobProfile u a y) (θ - X) := by
  obtain ⟨w, rfl⟩ := toCell_surjective θ
  subst hX
  have hproj : greenProjection S y = toCell (toCoord S y) := rfl
  rw [hproj, ← toCell_sub_eq, periodizedSmear_toCell, periodizedSmear_toCell]
  refine tsum_congr fun m => ?_
  simp only [blobProfile]
  congr 2
  rw [fromCoord_add_eq, fromCoord_add_eq, fromCoord_sub_eq, fromCoord_toCoord]
  abel

/-- **Evenness of `periodizedSmear`** for an even physical profile. -/
theorem periodizedSmear_neg_of_even (S : Lattice) {f : Phys → ℝ}
    (hf : ∀ x, f (-x) = f x) (θ : Cell) :
    periodizedSmear S f (-θ) = periodizedSmear S f θ := by
  obtain ⟨w, rfl⟩ := toCell_surjective θ
  rw [← toCell_neg_eq, periodizedSmear_toCell, periodizedSmear_toCell]
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [← hf (fromCoord S (w + _)), ← fromCoord_neg_eq]
  congr 2
  ext i
  change -w i + ((-m i : ℤ) : ℝ) = -(w i + (m i : ℝ))
  push_cast
  ring

private theorem sub_left_ae_cell (S : Lattice) {G G' : Cell → ℝ}
    (hGG' : G =ᵐ[μcell] G') (c : Cell) :
    ∀ᵐ θ ∂cellMeasure S, G (c - θ) = G' (c - θ) := by
  have mp : MeasurePreserving (fun θ : Cell => c - θ) μcell μcell := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left μcell c).comp (Measure.measurePreserving_neg μcell)
  exact Measure.smul_absolutelyContinuous (mp.quasiMeasurePreserving.ae hGG')

private theorem sub_right_ae_cell (S : Lattice) {G G' : Cell → ℝ}
    (hGG' : G =ᵐ[μcell] G') (c : Cell) :
    ∀ᵐ θ ∂cellMeasure S, G (θ - c) = G' (θ - c) := by
  have mp : MeasurePreserving (fun θ : Cell => θ - c) μcell μcell := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right μcell (-c)
  exact Measure.smul_absolutelyContinuous (mp.quasiMeasurePreserving.ae hGG')

private theorem sub_ae_prod_cell (S : Lattice) {G G' : Cell → ℝ}
    (hGG' : G =ᵐ[μcell] G') :
    ∀ᵐ Z : Cell × Cell ∂(cellMeasure S).prod (cellMeasure S),
      G (Z.1 - Z.2) = G' (Z.1 - Z.2) := by
  let μ := cellMeasure S
  let _ : μ.IsAddRightInvariant := by dsimp [μ, cellMeasure]; infer_instance
  have move := measurePreserving_sub_prod μ μ
  have fstQ : QuasiMeasurePreserving (Prod.fst : Cell × Cell → Cell) (μ.prod μ) μ :=
    Measure.quasiMeasurePreserving_fst
  have subQ : QuasiMeasurePreserving (fun Z : Cell × Cell => Z.1 - Z.2) (μ.prod μ) μ :=
    fstQ.comp move.quasiMeasurePreserving
  exact subQ.ae (Measure.smul_absolutelyContinuous hGG')

/-- **Almost-everywhere invariance of `smearPotential` in the Green kernel.** -/
theorem smearPotential_congr_ae (S : Lattice) {G G' : Cell → ℝ}
    (hGG' : G =ᵐ[μcell] G') (σ : Phys → ℝ) (d : Cell) :
    smearPotential S G σ d = smearPotential S G' σ d := by
  unfold smearPotential greenPhysicalConvolution
  exact integral_congr_ae ((sub_left_ae_cell S hGG' d).mono fun ζ hζ =>
    congrArg (· * greenPeriodize S σ ζ) hζ)

/-- **Evenness of `smearPotential`** for an even torus kernel and an even physical profile. -/
theorem smearPotential_even (S : Lattice) {G : Cell → ℝ} (hG : ∀ θ, G (-θ) = G θ)
    {σ : Phys → ℝ} (hσ : ∀ x, σ (-x) = σ x) (d : Cell) :
    smearPotential S G σ (-d) = smearPotential S G σ d := by
  unfold smearPotential greenPhysicalConvolution
  rw [integral_smul_measure, integral_smul_measure]
  congr 1
  have mpNeg : MeasurePreserving (MeasurableEquiv.neg Cell) μcell μcell :=
    Measure.measurePreserving_neg μcell
  rw [← mpNeg.integral_comp' (fun ζ => G (-d - ζ) * greenPeriodize S σ ζ)]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change G (-d - -ζ) * greenPeriodize S σ (-ζ) = G (d - ζ) * greenPeriodize S σ ζ
  have h1 : G (-d - -ζ) = G (d - ζ) := by
    have heq : -d - -ζ = -(d - ζ) := by abel
    rw [heq, hG]
  have h2 : greenPeriodize S σ (-ζ) = greenPeriodize S σ ζ := by
    rw [greenPeriodize_eq_periodizedSmear, periodizedSmear_neg_of_even S hσ]
  rw [h1, h2]

/-- **Commutativity of `blobPairProfile`.** -/
theorem blobPairProfile_comm (η₁ η₂ : Phys → ℝ) :
    blobPairProfile η₁ η₂ = blobPairProfile η₂ η₁ :=
  convolution_symm (ContinuousLinearMap.mul ℝ ℝ) (by ext; simp)

/-- **Pair-exchange symmetry of `smearPotential` on `blobPairProfile`** for an
even Green kernel and two radial smears. -/
theorem smearPotential_blobPairProfile_symm (S : Lattice) {G : Cell → ℝ}
    (hG : ∀ θ, G (-θ) = G θ) {a₁ a₂ : ℝ} {η₁ η₂ : Phys → ℝ}
    (hη₁ : GreenSmear a₁ η₁) (hη₂ : GreenSmear a₂ η₂) (X₁ X₂ : Cell) :
    smearPotential S G (blobPairProfile η₁ η₂) (X₁ - X₂) =
      smearPotential S G (blobPairProfile η₂ η₁) (X₂ - X₁) := by
  have hconv := greenSmear_convolution_data hη₂ hη₁
  have heven : ∀ x, blobPairProfile η₂ η₁ (-x) = blobPairProfile η₂ η₁ x :=
    fun x => hconv.radial (-x) x (norm_neg x)
  rw [blobPairProfile_comm η₁ η₂, show X₁ - X₂ = -(X₂ - X₁) by abel,
    smearPotential_even S hG heven]

/-! ### Physical pairing and two-smear / cross-term cell integrals -/

/-- **Physical-space representation of `smearPotential`** at any torus displacement `θ`. -/
theorem smearPotential_eq_phys_integral {S : Lattice} {G : Cell → ℝ}
    (hG : Integrable G μcell) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) (θ : Cell) :
    Integrable (fun y => η y * G (θ - S.lift id y)) volume ∧
      smearPotential S G η θ = ∫ y, η y * G (θ - S.lift id y) := by
  let g : Cell → ℝ := fun ζ => G (θ - ζ)
  have hg : Integrable g μcell := hG.comp_sub_left θ
  have hl := locallyIntegrable_lift_of_cell S (hg.smul_measure ENNReal.ofReal_ne_top)
  have hi := hl.integrable_smul_left_of_hasCompactSupport hη.smooth.continuous hη.hasCompactSupport'
  have hi' : Integrable (fun y => η y * G (θ - S.lift id y)) volume :=
    hi.congr (Eventually.of_forall fun _ => rfl)
  refine ⟨hi', ?_⟩
  have he := greenPeriodize_pairing S (g := g) hη.hasCompactSupport' hi
  unfold smearPotential greenPhysicalConvolution
  calc
    _ = ∫ ζ, greenPeriodize S η ζ • g ζ ∂(ENNReal.ofReal S.vol • μcell) := by
      simp only [g, smul_eq_mul, mul_comm]
    _ = _ := he

/-- **Left-subtracted 1-body smear integral** (`G(c - θ) * periodizedSmear S η (θ - X)`),
matching exterior electron interactions. -/
theorem integral_cell_smear_sub_left (S : Lattice) (G : Cell → ℝ) (η : Phys → ℝ)
    (c X : Cell) :
    (∫ θ, G (c - θ) * periodizedSmear S η (θ - X) ∂cellMeasure S) =
      smearPotential S G η (c - X) := by
  unfold cellMeasure smearPotential greenPhysicalConvolution
  rw [greenPeriodize_eq_periodizedSmear, integral_smul_measure, integral_smul_measure]
  congr 1
  have mp : MeasurePreserving (MeasurableEquiv.addRight X) μcell μcell :=
    measurePreserving_add_right μcell X
  rw [← mp.integral_comp' (fun θ => G (c - θ) * periodizedSmear S η (θ - X))]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change G (c - (ζ + X)) * periodizedSmear S η ((ζ + X) - X) =
    G ((c - X) - ζ) * periodizedSmear S η ζ
  have h1 : c - (ζ + X) = (c - X) - ζ := by abel
  have h2 : (ζ + X) - X = ζ := by abel
  rw [h1, h2]

/-- **Right-subtracted 1-body smear integral** (`G(θ - c) * periodizedSmear S η (θ - X)`),
matching clamped nuclear interactions for an even profile `η`. -/
theorem integral_cell_smear_sub_right (S : Lattice) (G : Cell → ℝ) {η : Phys → ℝ}
    (hη : ∀ x, η (-x) = η x) (c X : Cell) :
    (∫ θ, G (θ - c) * periodizedSmear S η (θ - X) ∂cellMeasure S) =
      smearPotential S G η (X - c) := by
  unfold cellMeasure smearPotential greenPhysicalConvolution
  rw [greenPeriodize_eq_periodizedSmear, integral_smul_measure, integral_smul_measure]
  congr 1
  let φ : Cell ≃ᵐ Cell := (MeasurableEquiv.neg Cell).trans (MeasurableEquiv.addLeft X)
  have mp : MeasurePreserving φ μcell μcell :=
    (measurePreserving_add_left μcell X).comp (Measure.measurePreserving_neg μcell)
  rw [← mp.integral_comp' (fun θ => G (θ - c) * periodizedSmear S η (θ - X))]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  change G ((X + -ζ) - c) * periodizedSmear S η ((X + -ζ) - X) =
    G ((X - c) - ζ) * periodizedSmear S η ζ
  have h1 : (X + -ζ) - c = (X - c) - ζ := by abel
  have h2 : (X + -ζ) - X = -ζ := by abel
  rw [h1, h2, periodizedSmear_neg_of_even S hη]

private theorem integrable_smear_pair_cell (S : Lattice) {G : Cell → ℝ}
    (hG : Integrable G μcell) {a₁ a₂ : ℝ} {η₁ η₂ : Phys → ℝ}
    (hη₁ : GreenSmear a₁ η₁) (hη₂ : GreenSmear a₂ η₂) (X₁ X₂ : Cell) :
    Integrable (fun Z : Cell × Cell =>
        G (Z.1 - Z.2) * (periodizedSmear S η₁ (Z.1 - X₁) * periodizedSmear S η₂ (Z.2 - X₂)))
      ((cellMeasure S).prod (cellMeasure S)) := by
  let μ := cellMeasure S
  let _ : μ.IsAddRightInvariant := by dsimp [μ, cellMeasure]; infer_instance
  have hGsub : Integrable (fun Z : Cell × Cell => G (Z.1 - Z.2)) (μ.prod μ) :=
    (measurePreserving_sub_prod μ μ).integrable_comp_of_integrable
      ((hG.smul_measure ENNReal.ofReal_ne_top).comp_fst μ)
  have hc₁ : Continuous (periodizedSmear S η₁) := by
    rw [← greenPeriodize_eq_periodizedSmear]
    exact greenPeriodize_continuous S hη₁.smooth hη₁.hasCompactSupport'
  have hc₂ : Continuous (periodizedSmear S η₂) := by
    rw [← greenPeriodize_eq_periodizedSmear]
    exact greenPeriodize_continuous S hη₂.smooth hη₂.hasCompactSupport'
  let ψ : C(Cell × Cell, ℝ) :=
    ⟨fun Z => periodizedSmear S η₁ (Z.1 - X₁) * periodizedSmear S η₂ (Z.2 - X₂),
      (hc₁.comp (continuous_fst.sub continuous_const)).mul
        (hc₂.comp (continuous_snd.sub continuous_const))⟩
  exact hGsub.mul_bdd ψ.continuous.aestronglyMeasurable
    (ae_of_all _ fun Z => ψ.norm_coe_le_norm Z)

/-- **Two-smear pair convolution identity on the supercell torus.** Integrating
`G(Z.1 - Z.2)` against two shifted periodized radial smears equals
`smearPotential S G (blobPairProfile η₁ η₂) (X₁ - X₂)`. -/
theorem integral_cell_smear_pair (S : Lattice) {G : Cell → ℝ} (hG : Integrable G μcell)
    {a₁ a₂ : ℝ} {η₁ η₂ : Phys → ℝ} (hη₁ : GreenSmear a₁ η₁) (hη₂ : GreenSmear a₂ η₂)
    (X₁ X₂ : Cell) :
    (∫ Z : Cell × Cell, G (Z.1 - Z.2) *
      (periodizedSmear S η₁ (Z.1 - X₁) * periodizedSmear S η₂ (Z.2 - X₂))
      ∂(cellMeasure S).prod (cellMeasure S)) =
      smearPotential S G (blobPairProfile η₁ η₂) (X₁ - X₂) := by
  let μ := cellMeasure S
  let _ : μ.IsAddRightInvariant := by dsimp [μ, cellMeasure]; infer_instance
  let d := X₁ - X₂
  -- Step 1: shift `(Z.1, Z.2) ↦ (ζ₁ + X₁, ζ₂ + X₂)` on `μ.prod μ` and apply Fubini
  let T : Cell × Cell ≃ᵐ Cell × Cell :=
    (MeasurableEquiv.addRight X₁).prodCongr (MeasurableEquiv.addRight X₂)
  have mpT : MeasurePreserving T (μ.prod μ) (μ.prod μ) :=
    (measurePreserving_add_right μ X₁).prod (measurePreserving_add_right μ X₂)
  have hshift :
      (∫ Z : Cell × Cell, G (Z.1 - Z.2) *
        (periodizedSmear S η₁ (Z.1 - X₁) * periodizedSmear S η₂ (Z.2 - X₂)) ∂μ.prod μ) =
      ∫ Z : Cell × Cell, G ((d + Z.1) - Z.2) *
        (periodizedSmear S η₁ Z.1 * periodizedSmear S η₂ Z.2) ∂μ.prod μ := by
    rw [← mpT.integral_comp' (fun Z => G (Z.1 - Z.2) *
      (periodizedSmear S η₁ (Z.1 - X₁) * periodizedSmear S η₂ (Z.2 - X₂)))]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    change G ((Z.1 + X₁) - (Z.2 + X₂)) *
      (periodizedSmear S η₁ ((Z.1 + X₁) - X₁) * periodizedSmear S η₂ ((Z.2 + X₂) - X₂)) = _
    have h1 : (Z.1 + X₁) - (Z.2 + X₂) = (d + Z.1) - Z.2 := by simp only [d]; abel
    have h2 : (Z.1 + X₁) - X₁ = Z.1 := by abel
    have h3 : (Z.2 + X₂) - X₂ = Z.2 := by abel
    rw [h1, h2, h3]
  have hint0 : Integrable (fun Z : Cell × Cell =>
      G ((d + Z.1) - Z.2) * (periodizedSmear S η₁ Z.1 * periodizedSmear S η₂ Z.2)) (μ.prod μ) := by
    have h := (mpT.integrable_comp_emb T.measurableEmbedding).mpr
      (integrable_smear_pair_cell S hG hη₁ hη₂ X₁ X₂)
    refine h.congr (ae_of_all _ fun Z => ?_)
    change G ((Z.1 + X₁) - (Z.2 + X₂)) *
      (periodizedSmear S η₁ ((Z.1 + X₁) - X₁) * periodizedSmear S η₂ ((Z.2 + X₂) - X₂)) = _
    have h1 : (Z.1 + X₁) - (Z.2 + X₂) = (d + Z.1) - Z.2 := by simp only [d]; abel
    have h2 : (Z.1 + X₁) - X₁ = Z.1 := by abel
    have h3 : (Z.2 + X₂) - X₂ = Z.2 := by abel
    rw [h1, h2, h3]
  rw [hshift, integral_prod _ hint0]
  -- Step 2: recognize the inner `Z.2` integral as `smearPotential S G η₂ (d + ζ₁)`
  have hinner (ζ₁ : Cell) :
      (∫ ζ₂, G ((d + ζ₁) - ζ₂) * (periodizedSmear S η₁ ζ₁ * periodizedSmear S η₂ ζ₂) ∂μ) =
        greenPeriodize S η₁ ζ₁ • smearPotential S G η₂ (d + ζ₁) := by
    have heq : (fun ζ₂ => G ((d + ζ₁) - ζ₂) * (periodizedSmear S η₁ ζ₁ * periodizedSmear S η₂ ζ₂)) =
        fun ζ₂ => periodizedSmear S η₁ ζ₁ * (G ((d + ζ₁) - ζ₂) * greenPeriodize S η₂ ζ₂) := by
      funext ζ₂
      rw [greenPeriodize_eq_periodizedSmear S η₂]
      ring
    rw [heq, integral_const_mul, ← greenPeriodize_eq_periodizedSmear S η₁, smul_eq_mul]
    rfl
  simp_rw [hinner]
  -- Step 3: unfold the outer `ζ₁` integral via `greenPeriodize_pairing`
  have hψ_cont : Continuous (fun ζ₁ : Cell => smearPotential S G η₂ (d + ζ₁)) := by
    have hc : Continuous (smearPotential S G η₂) :=
      greenPhysicalConvolution_continuous S hG
        (greenPeriodize_continuous S hη₂.smooth hη₂.hasCompactSupport')
    exact hc.comp (continuous_const.add continuous_id)
  have hψ_int : Integrable (fun ζ₁ : Cell => smearPotential S G η₂ (d + ζ₁)) μ :=
    hψ_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hψ_lift := (locallyIntegrable_lift_of_cell S hψ_int).integrable_smul_left_of_hasCompactSupport
    hη₁.smooth.continuous hη₁.hasCompactSupport'
  have hpair1 := greenPeriodize_pairing S (g := fun ζ₁ => smearPotential S G η₂ (d + ζ₁))
    hη₁.hasCompactSupport' hψ_lift
  change (∫ ζ₁, greenPeriodize S η₁ ζ₁ • smearPotential S G η₂ (d + ζ₁)
      ∂(ENNReal.ofReal S.vol • μcell)) = _
  rw [hpair1]
  -- Step 4: negate `x ↦ -x` on `Phys` using radiality of `η₁`, and expand `smearPotential S G η₂`
  have mpNegPhys : MeasurePreserving (MeasurableEquiv.neg Phys) volume volume :=
    Measure.measurePreserving_neg (volume : Measure Phys)
  rw [← mpNegPhys.integral_comp'
    (fun x => η₁ x • S.lift (fun ζ₁ => smearPotential S G η₂ (d + ζ₁)) x)]
  have hneg_step :
      (∫ x : Phys,
        η₁ ((MeasurableEquiv.neg Phys) x) •
          S.lift (fun ζ₁ => smearPotential S G η₂ (d + ζ₁)) ((MeasurableEquiv.neg Phys) x)) =
      ∫ x : Phys, ∫ w : Phys, η₁ x * η₂ (w - x) * G (d - S.lift id w) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [MeasurableEquiv.neg_apply]
    have heven₁ : η₁ (-x) = η₁ x := hη₁.radial (-x) x (norm_neg x)
    have hlift₁ : S.lift (fun ζ₁ => smearPotential S G η₂ (d + ζ₁)) (-x) =
        smearPotential S G η₂ (d - S.lift id x) := by
      change smearPotential S G η₂ (d + S.lift id (-x)) = _
      rw [liftId_neg, sub_eq_add_neg]
    have hshift_w :
        (∫ w : Phys, η₂ (w - x) * G (d - S.lift id w)) =
          ∫ y : Phys, η₂ y * G ((d - S.lift id x) - S.lift id y) := by
      rw [← integral_add_right_eq_self (fun w : Phys => η₂ (w - x) * G (d - S.lift id w)) x]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hsub : (y + x) - x = y := by abel
      have hadd : d - S.lift id (y + x) = (d - S.lift id x) - S.lift id y := by
        rw [liftId_add]
        abel
      rw [hsub, hadd]
    rw [smul_eq_mul, heven₁, hlift₁, (smearPotential_eq_phys_integral hG hη₂ (d - S.lift id x)).2,
      ← hshift_w, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)
  rw [hneg_step]
  -- Step 5: Fubini swap on `Phys × Phys` to refold `blobPairProfile η₁ η₂`
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Phys) a₂).exists_bound_of_continuousOn
    hη₂.smooth.continuous.continuousOn
  have hη₂_bound (z : Phys) : ‖η₂ z‖ ≤ max 0 M₂ := by
    by_cases hz : η₂ z = 0
    · simp [hz]
    · exact (hM₂ z (ball_subset_closedBall (hη₂.support_ball hz))).trans (le_max_right _ _)
  let gd : Cell → ℝ := fun ζ => G (d - ζ)
  have hgd : Integrable gd μ := (hG.comp_sub_left d).smul_measure ENNReal.ofReal_ne_top
  have hgd_loc : LocallyIntegrable (S.lift gd) volume := locallyIntegrable_lift_of_cell S hgd
  let χ : Phys → ℝ := (closedBall (0 : Phys) (a₁ + a₂)).indicator (fun w => ‖S.lift gd w‖)
  have hχ : Integrable χ volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hgd_loc.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have hH_int : Integrable (fun p : Phys × Phys => η₁ p.1 * η₂ (p.2 - p.1) * G (d - S.lift id p.2))
      (volume.prod volume) := by
    have haesm₁ : AEStronglyMeasurable (fun p : Phys × Phys => η₁ p.1 * η₂ (p.2 - p.1))
        (volume.prod volume) :=
      ((hη₁.smooth.continuous.comp continuous_fst).mul
        (hη₂.smooth.continuous.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable
    have haesm₂ : AEStronglyMeasurable (fun p : Phys × Phys => G (d - S.lift id p.2))
        (volume.prod volume) :=
      hgd_loc.aestronglyMeasurable.comp_snd
    refine ((hη₁.integrable.const_mul (max 0 M₂)).mul_prod hχ).mono' (haesm₁.mul haesm₂)
      (ae_of_all _ fun p => ?_)
    dsimp only [χ]
    by_cases h1 : η₁ p.1 = 0
    · simp [h1]
    · by_cases h2 : η₂ (p.2 - p.1) = 0
      · simp only [h2, mul_zero, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (le_max_left 0 M₂) (hη₁.nonneg p.1))
          (indicator_nonneg (fun _ _ => norm_nonneg _) _)
      · have hp1 : ‖p.1‖ < a₁ := mem_ball_zero_iff.mp (hη₁.support_ball h1)
        have hp2 : ‖p.2 - p.1‖ < a₂ := mem_ball_zero_iff.mp (hη₂.support_ball h2)
        have hmem : p.2 ∈ closedBall (0 : Phys) (a₁ + a₂) := by
          rw [mem_closedBall_zero_iff]
          have htri : ‖p.2‖ ≤ ‖p.1‖ + ‖p.2 - p.1‖ := by
            simpa only [add_sub_cancel] using norm_add_le p.1 (p.2 - p.1)
          linarith
        rw [indicator_of_mem hmem, norm_mul, norm_mul, Real.norm_of_nonneg (hη₁.nonneg p.1)]
        have hgd_eq : S.lift gd p.2 = G (d - S.lift id p.2) := rfl
        rw [hgd_eq]
        have hle1 : η₁ p.1 * ‖η₂ (p.2 - p.1)‖ ≤ max 0 M₂ * η₁ p.1 := by
          rw [mul_comm (max 0 M₂)]
          exact mul_le_mul_of_nonneg_left (hη₂_bound (p.2 - p.1)) (hη₁.nonneg p.1)
        exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg (G (d - S.lift id p.2)))
  rw [integral_integral_swap hH_int,
    (smearPotential_eq_phys_integral hG (greenSmear_convolution_data hη₁ hη₂) d).2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [integral_mul_const]
  rfl

/-! ### Unordered vs ordered pair sums without assuming monotonicity -/

/-- **Symmetric double sum over `Fin k`** in terms of strict lower-triangular pairs
`j < i` and the diagonal. -/
theorem unordered_double_sum {k : ℕ} (F : Fin k → Fin k → ℝ) (hF : ∀ i j, F i j = F j i) :
    (∑ i : Fin k, ∑ j : Fin k, F i j) =
      2 * (∑ i : Fin k, ∑ j ∈ Finset.Iio i, F i j) + ∑ i : Fin k, F i i := by
  classical
  have split (i : Fin k) :
      ∑ j, F i j = ∑ j ∈ Finset.Iio i, F i j + F i i + ∑ j ∈ Finset.Ioi i, F i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j => ¬ j < i)
      (fun j => j = i)]
    have e1 : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
    have e2 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => j = i) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => h ▸ ⟨lt_irrefl _, rfl⟩⟩
    have e3 : (Finset.univ.filter fun j => ¬ j < i).filter (fun j => ¬ j = i) = Finset.Ioi i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2),
        fun h => ⟨not_lt.mpr h.le, (ne_of_lt h).symm⟩⟩
    rw [e1, e2, e3, Finset.sum_singleton]
    ring
  have swap : ∑ i, ∑ j ∈ Finset.Ioi i, F i j = ∑ i, ∑ j ∈ Finset.Iio i, F i j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩)
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
          Finset.mem_Iio] at hp ⊢
        exact hp)
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioi,
          Finset.mem_Iio] at hp ⊢
        exact hp)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => hF _ _)
  simp_rw [split, Finset.sum_add_distrib, swap]
  ring

/-- **Reindexing `labelPairs I_lbl` along an arbitrary bijection `ι : Fin k ≃ ↥I_lbl`**
when `F` is symmetric on `I_lbl` (`ι` need not preserve the order on `Fin N`). -/
theorem labelPairs_sum_eq_Iio_on {N k : ℕ} {I_lbl : Finset (Fin N)} (ι : Fin k ≃ ↥I_lbl)
    (F : Fin N → Fin N → ℝ) (hF : ∀ p ∈ I_lbl, ∀ q ∈ I_lbl, F p q = F q p) :
    ∑ p ∈ labelPairs I_lbl, F p.1 p.2 =
      ∑ i : Fin k, ∑ j ∈ Finset.Iio i, F (ι i) (ι j) := by
  classical
  have h1 := unordered_double_sum (fun i j : Fin k => F (ι i) (ι j))
    (fun i j => hF (ι i) (ι i).property (ι j) (ι j).property)
  let e₀ : Fin I_lbl.card ≃o ↥I_lbl := I_lbl.orderIsoOfFin rfl
  have h2 := unordered_double_sum (fun a b : Fin I_lbl.card => F (e₀ a) (e₀ b))
    (fun a b => hF (e₀ a) (e₀ a).property (e₀ b) (e₀ b).property)
  have hdouble :
      (∑ i : Fin k, ∑ j : Fin k, F (ι i) (ι j)) =
        ∑ a : Fin I_lbl.card, ∑ b : Fin I_lbl.card, F (e₀ a) (e₀ b) := by
    let α : Fin k ≃ Fin I_lbl.card := ι.trans e₀.toEquiv.symm
    have hα (i : Fin k) : e₀ (α i) = ι i := e₀.toEquiv.apply_symm_apply (ι i)
    rw [← α.sum_comp (fun a => ∑ b : Fin I_lbl.card, F (e₀ a) (e₀ b))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← α.sum_comp (fun b => F (e₀ (α i)) (e₀ b))]
    refine Finset.sum_congr rfl fun j _ => by rw [hα i, hα j]
  have hdiag :
      (∑ i : Fin k, F (ι i) (ι i)) = ∑ a : Fin I_lbl.card, F (e₀ a) (e₀ a) := by
    let α : Fin k ≃ Fin I_lbl.card := ι.trans e₀.toEquiv.symm
    have hα (i : Fin k) : e₀ (α i) = ι i := e₀.toEquiv.apply_symm_apply (ι i)
    rw [← α.sum_comp (fun a => F (e₀ a) (e₀ a))]
    refine Finset.sum_congr rfl fun i _ => by rw [hα i]
  have hlbl :
      ∑ p ∈ labelPairs I_lbl, F p.1 p.2 =
        ∑ a : Fin I_lbl.card, ∑ b ∈ Finset.Iio a, F (e₀ a) (e₀ b) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun p hp =>
        ⟨e₀.symm ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩,
         e₀.symm ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩⟩)
      (fun q _ => ((e₀ q.2 : Fin N), (e₀ q.1 : Fin N)))
      (fun p hp => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio]
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact e₀.symm.lt_iff_lt.mpr hlt)
      (fun q hq => by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Iio] at hq
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(e₀ q.2).property, (e₀ q.1).property⟩,
           e₀.lt_iff_lt.mpr hq⟩)
      (fun p hp => by
        ext <;> simp)
      (fun q _ => by
        ext <;> simp)
      (fun p hp => by
        have hp1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        simp only [OrderIso.apply_symm_apply]
        exact hF p.1 hp1 p.2 hp2)
  linarith

end ThermalCrystals.PhysicalBoundary

/-! ### Left and right sides of `GibbsIntegratedWindowTrial.Interactions` -/

namespace ThermalCrystals.BlobBudget
open PhysicalBoundary CanonicalOccupations

private instance blobNegInvariant : μcell.IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

private instance blobAddHaar : μcell.IsAddHaarMeasure := by
  unfold μcell
  infer_instance

section ChartInteractions
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
  {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
  {e : Fin (n + 2) ⊕ Fin m ≃ Fin (M.q * l ^ 3)} {O : Set Phys} {E : Set (SectorConfig (n + 2))}
  {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n + 2) → ℝ} {y : E → Fin (n + 2) → Phys}

/-- The left side of `GibbsIntegratedWindowTrial.Interactions` at `(z, b)`:
the moment-weighted inside-pair and `chamberPotential` integrals of the chart bank. -/
def GibbsIntegratedWindowTrial.interactionsLHS
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (z : E) (b : SectorConfig m) : ℝ :=
  let S := Λ.supercell l hl
  let μ := cellMeasure S
  let p := Classical.choose h
  let F := Classical.choose (Classical.choose_spec h)
  let t := blobModeCount (max 1 (64 * U ^ 2)) (fun i => (a z i) ^ (-(6 / 5) : ℝ))
  let rows := fun i => (F t i z.val : Cell → ℝ)
  let q := fun I => p ⟨t, I⟩ z.val
  let two := fun Z : Cell × Cell => moment q (fun I => occupiedPair μ rows n I Z.1 Z.2)
  let one := fun θ => moment q (fun I => occupiedDensity μ rows (n + 1) I θ)
  (∫ Z : Cell × Cell, G (Z.1 - Z.2) * two Z ∂μ.prod μ) / 2 +
    (∫ θ, chamberPotential M hl G b θ * one θ ∂μ)

/-- The right side of `GibbsIntegratedWindowTrial.Interactions` at `(z, b)`:
the classical smeared-blob pair, exterior, and clamped-nuclear integrals plus
the chart bank remainder `(C / l) * (n + 2) / 2`. -/
def GibbsIntegratedWindowTrial.interactionsRHS
    (_h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (z : E) (b : SectorConfig m) : ℝ :=
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  let μ := cellMeasure S
  let ρ := fun θ => ∑ i, periodizedSmear S (fun x => (blobRoot u (a z i) (y z i) x) ^ 2) θ
  (∫ Z : Cell × Cell, G (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) / 2 +
    (∑ k, ∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) -
    (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      ∫ θ, G (θ - toCell (toCoord S (M.nuclearPosition l j s))) * ρ θ ∂μ) +
    (C / (l : ℝ)) * (n + 2 : ℝ) / 2

end ChartInteractions
end ThermalCrystals.BlobBudget

/-! ### Chart classical identity, `CalibratedWindow` specialization, error bound, and measurability -/

namespace ThermalCrystals.PhysicalBoundary
open BlobBudget RadialCountGate

private theorem chamberJoin_at {N k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N)
    (z : SectorConfig k) (b : SectorConfig m) (s : Fin k ⊕ Fin m) :
    chamberJoin e (z, b) (e s) = Sum.elim z b s := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e s) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  cases s <;> rfl

private theorem compl_insideLabels_eq {N k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) :
    (insideLabels e)ᶜ = Finset.univ.image (fun r : Fin m => e (.inr r)) := by
  classical
  ext p
  obtain ⟨s, rfl⟩ := e.surjective p
  simp only [Finset.mem_compl, insideLabels, Finset.mem_image, Finset.mem_univ, true_and]
  cases s with
  | inl i =>
    constructor
    · intro h
      exact (h ⟨i, rfl⟩).elim
    · rintro ⟨r, hr⟩
      cases e.injective hr
  | inr r =>
    constructor
    · intro _
      exact ⟨r, rfl⟩
    · rintro _ ⟨i, hi⟩
      cases e.injective hi

private def insideEquiv {N k m : ℕ} (e : Fin k ⊕ Fin m ≃ Fin N) :
    Fin k ≃ ↥(insideLabels e) :=
  Equiv.ofBijective
    (fun i : Fin k => ⟨e (.inl i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => Sum.inl.inj (e.injective (congrArg Subtype.val h)),
     fun p => by
       obtain ⟨i, _, hi⟩ := Finset.mem_image.mp p.property
       exact ⟨i, Subtype.ext hi⟩⟩

/-- **Classical identity on an arbitrary chart.** Subtracting the old inside-pair
and `chamberPotential` point energy from the right side of `Interactions` gives
`blobCoulombChange` at `x = chamberJoin e (z, b)` (for `Ge = evenGreen hG`)
plus `(C / l) * (n + 2) / 2`. -/
theorem interactionsRHS_sub_insidePoint_eq_blobCoulombChange
    {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    {n m : ℕ} (e : Fin (n + 2) ⊕ Fin m ≃ Fin (M.q * l ^ 3))
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun q => u q ^ 2))
    (a : Fin (n + 2) → ℝ) (ha : ∀ i, 0 < a i)
    (y : Fin (n + 2) → Phys) (z : SectorConfig (n + 2)) (b : SectorConfig m) (C : ℝ)
    (hz : ∀ i, greenProjection (Λ.supercell l hl) (y i) = (z i).1)
    (ρ_prof : Fin (M.q * l ^ 3) → Phys → ℝ)
    (hprof : ∀ i, ρ_prof (e (.inl i)) = blobProfile u (a i) (y i)) :
    letI := M.fintypeSite
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let Ge := evenGreen hG
    let x := chamberJoin e (z, b)
    let ρ := fun θ => ∑ i : Fin (n + 2),
      periodizedSmear S (fun q => (blobRoot u (a i) (y i) q) ^ 2) θ
    let rhs := (∫ Z : Cell × Cell, G (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) / 2 +
      (∑ k : Fin m, ∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) -
      (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        ∫ θ, G (θ - toCell (toCoord S (M.nuclearPosition l j s))) * ρ θ ∂μ) +
      (C / (l : ℝ)) * (n + 2 : ℝ) / 2
    rhs - ((∑ i : Fin (n + 2), ∑ j ∈ Finset.Iio i, Ge ((z i).1 - (z j).1)) +
        ∑ i : Fin (n + 2), chamberPotential M hl Ge b (z i).1) =
      blobCoulombChange M l hl Ge (insideLabels e) ρ_prof x +
        (C / (l : ℝ)) * (n + 2 : ℝ) / 2 := by
  classical
  let _ := M.fintypeSite
  intro S μ Ge x ρ rhs
  have hGGe : G =ᵐ[μcell] Ge := (evenGreen_ae hG).symm
  have hGe_int : Integrable Ge μcell := hG.1.congr hGGe
  have hGe_even : ∀ θ, Ge (-θ) = Ge θ := evenGreen_neg hG
  let η : Fin (n + 2) → Phys → ℝ := fun i => blobProfile u (a i) (y i)
  have hη (i : Fin (n + 2)) : GreenSmear (a i) (η i) := blobProfile_smear hsm (ha i) (y i)
  have hη_even (i : Fin (n + 2)) (q : Phys) : η i (-q) = η i q :=
    (hη i).radial (-q) q (norm_neg q)
  have hρ_eq (θ : Cell) : ρ θ = ∑ i : Fin (n + 2), periodizedSmear S (η i) (θ - (z i).1) :=
    Finset.sum_congr rfl fun i _ => periodizedSmear_blobRoot_sq S u (a i) (y i) (hz i) θ
  have hx_inl (i : Fin (n + 2)) : (x (e (.inl i))).1 = (z i).1 := by
    simp only [x, chamberJoin_at, Sum.elim_inl]
  have hx_inr (k : Fin m) : (x (e (.inr k))).1 = (b k).1 := by
    simp only [x, chamberJoin_at, Sum.elim_inr]
  have hinl_inj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (n + 2))),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin (n + 2))), e (.inl i₁) = e (.inl i₂) → i₁ = i₂ :=
    fun _ _ _ _ h => Sum.inl.inj (e.injective h)
  have hinr_inj : ∀ k₁ ∈ (Finset.univ : Finset (Fin m)),
      ∀ k₂ ∈ (Finset.univ : Finset (Fin m)), e (.inr k₁) = e (.inr k₂) → k₁ = k₂ :=
    fun _ _ _ _ h => Sum.inr.inj (e.injective h)
  -- (1) Pair integral in `rhs`
  have hpair_int :
      (∫ Z : Cell × Cell, G (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) / 2 =
        (∑ i : Fin (n + 2), ∑ j ∈ Finset.Iio i,
          smearPotential S Ge (blobPairProfile (η i) (η j)) ((z j).1 - (z i).1)) +
        ∑ i : Fin (n + 2), smearPotential S Ge (blobPairProfile (η i) (η i)) 0 / 2 := by
    have hae : (∫ Z : Cell × Cell, G (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) =
        ∫ Z : Cell × Cell, Ge (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ :=
      integral_congr_ae ((sub_ae_prod_cell S hGGe).mono fun Z hZ =>
        congrArg (· * (ρ Z.1 * ρ Z.2)) hZ)
    have hexpand : (fun Z : Cell × Cell => Ge (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2)) =
        fun Z => ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          Ge (Z.1 - Z.2) *
            (periodizedSmear S (η i) (Z.1 - (z i).1) * periodizedSmear S (η j) (Z.2 - (z j).1)) := by
      funext Z
      rw [hρ_eq Z.1, hρ_eq Z.2, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hsum_int :
        (∫ Z : Cell × Cell, Ge (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) =
          ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
            smearPotential S Ge (blobPairProfile (η i) (η j)) ((z j).1 - (z i).1) := by
      rw [hexpand, integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ =>
          integrable_smear_pair_cell S hGe_int (hη i) (hη j) (z i).1 (z j).1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ =>
        integrable_smear_pair_cell S hGe_int (hη i) (hη j) (z i).1 (z j).1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_cell_smear_pair S hGe_int (hη i) (hη j) (z i).1 (z j).1]
      have hconv := greenSmear_convolution_data (hη i) (hη j)
      have hev : ∀ q, blobPairProfile (η i) (η j) (-q) = blobPairProfile (η i) (η j) q :=
        fun q => hconv.radial (-q) q (norm_neg q)
      rw [show (z i).1 - (z j).1 = -((z j).1 - (z i).1) by abel,
        smearPotential_even S hGe_even hev]
    have hsym (i j : Fin (n + 2)) :
        smearPotential S Ge (blobPairProfile (η i) (η j)) ((z j).1 - (z i).1) =
          smearPotential S Ge (blobPairProfile (η j) (η i)) ((z i).1 - (z j).1) :=
      smearPotential_blobPairProfile_symm S hGe_even (hη i) (hη j) (z j).1 (z i).1
    rw [hae, hsum_int, unordered_double_sum _ hsym]
    simp only [sub_self, add_div, Finset.sum_div]
    ring
  -- (2) Exterior integral in `rhs`
  have hext_int :
      (∑ k : Fin m, ∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) =
        ∑ i : Fin (n + 2), ∑ k : Fin m, smearPotential S Ge (η i) ((b k).1 - (z i).1) := by
    have hterm (k : Fin m) (i : Fin (n + 2)) :
        Integrable (fun θ => Ge ((b k).1 - θ) * periodizedSmear S (η i) (θ - (z i).1)) μ := by
      have hc : Continuous (periodizedSmear S (η i)) := by
        rw [← greenPeriodize_eq_periodizedSmear]
        exact greenPeriodize_continuous S (hη i).smooth (hη i).hasCompactSupport'
      let ψ : C(Cell, ℝ) := ⟨fun θ => periodizedSmear S (η i) (θ - (z i).1),
        hc.comp (continuous_id.sub continuous_const)⟩
      exact ((hGe_int.comp_sub_left (b k).1).smul_measure ENNReal.ofReal_ne_top).mul_bdd
        ψ.continuous.aestronglyMeasurable (ae_of_all _ fun θ => ψ.norm_coe_le_norm θ)
    have heach (k : Fin m) :
        (∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) =
          ∑ i : Fin (n + 2), smearPotential S Ge (η i) ((b k).1 - (z i).1) := by
      have hae : (∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) = ∫ θ, Ge ((b k).1 - θ) * ρ θ ∂μ :=
        integral_congr_ae ((sub_left_ae_cell S hGGe (b k).1).mono fun θ hθ =>
          congrArg (· * ρ θ) hθ)
      have hexp : (fun θ => Ge ((b k).1 - θ) * ρ θ) =
          fun θ => ∑ i : Fin (n + 2), Ge ((b k).1 - θ) * periodizedSmear S (η i) (θ - (z i).1) := by
        funext θ
        rw [hρ_eq θ, Finset.mul_sum]
      rw [hae, hexp, integral_finsetSum _ fun i _ => hterm k i]
      exact Finset.sum_congr rfl fun i _ =>
        integral_cell_smear_sub_left S Ge (η i) (b k).1 (z i).1
    simp_rw [heach]
    exact Finset.sum_comm
  -- (3) Clamped-nuclear integral in `rhs`
  have hnuc_int :
      (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        ∫ θ, G (θ - toCell (toCoord S (M.nuclearPosition l j s))) * ρ θ ∂μ) =
      ∑ i : Fin (n + 2), ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        smearPotential S Ge (η i) ((z i).1 - nucleusCell M l hl j s) := by
    have hterm (j : Fin 3 → Fin l) (s : M.Site) (i : Fin (n + 2)) :
        Integrable (fun θ => Ge (θ - nucleusCell M l hl j s) *
          periodizedSmear S (η i) (θ - (z i).1)) μ := by
      have hc : Continuous (periodizedSmear S (η i)) := by
        rw [← greenPeriodize_eq_periodizedSmear]
        exact greenPeriodize_continuous S (hη i).smooth (hη i).hasCompactSupport'
      let ψ : C(Cell, ℝ) := ⟨fun θ => periodizedSmear S (η i) (θ - (z i).1),
        hc.comp (continuous_id.sub continuous_const)⟩
      exact ((hGe_int.comp_sub_right (nucleusCell M l hl j s)).smul_measure
        ENNReal.ofReal_ne_top).mul_bdd
        ψ.continuous.aestronglyMeasurable (ae_of_all _ fun θ => ψ.norm_coe_le_norm θ)
    have heach (j : Fin 3 → Fin l) (s : M.Site) :
        M.charge s * (∫ θ, G (θ - toCell (toCoord S (M.nuclearPosition l j s))) * ρ θ ∂μ) =
          ∑ i : Fin (n + 2), M.charge s *
            smearPotential S Ge (η i) ((z i).1 - nucleusCell M l hl j s) := by
      change M.charge s * (∫ θ, G (θ - nucleusCell M l hl j s) * ρ θ ∂μ) = _
      have hae : (∫ θ, G (θ - nucleusCell M l hl j s) * ρ θ ∂μ) =
          ∫ θ, Ge (θ - nucleusCell M l hl j s) * ρ θ ∂μ :=
        integral_congr_ae ((sub_right_ae_cell S hGGe (nucleusCell M l hl j s)).mono fun θ hθ =>
          congrArg (· * ρ θ) hθ)
      have hexp : (fun θ => Ge (θ - nucleusCell M l hl j s) * ρ θ) =
          fun θ => ∑ i : Fin (n + 2), Ge (θ - nucleusCell M l hl j s) *
            periodizedSmear S (η i) (θ - (z i).1) := by
        funext θ
        rw [hρ_eq θ, Finset.mul_sum]
      rw [hae, hexp, integral_finsetSum _ fun i _ => hterm j s i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (M.charge s * ·)
          (integral_cell_smear_sub_right S Ge (hη_even i) (nucleusCell M l hl j s) (z i).1)
    simp_rw [heach]
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
    exact Finset.sum_comm
  -- (4) Match each sum of `blobCoulombChange`
  let Fpair : Fin (M.q * l ^ 3) → Fin (M.q * l ^ 3) → ℝ := fun p q =>
    smearPotential S Ge (blobPairProfile (ρ_prof p) (ρ_prof q)) ((x q).1 - (x p).1) -
      Ge ((x q).1 - (x p).1)
  have hFpair_sym : ∀ p ∈ insideLabels e, ∀ q ∈ insideLabels e, Fpair p q = Fpair q p := by
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    simp only [Fpair, hprof]
    have hs := smearPotential_blobPairProfile_symm S hGe_even (hη i) (hη j)
      (x (e (.inl j))).1 (x (e (.inl i))).1
    have hg : Ge ((x (e (.inl j))).1 - (x (e (.inl i))).1) =
        Ge ((x (e (.inl i))).1 - (x (e (.inl j))).1) := by
      rw [← hGe_even, neg_sub]
    change _ - _ = smearPotential S Ge (blobPairProfile (η j) (η i))
      ((x (e (.inl i))).1 - (x (e (.inl j))).1) - _
    rw [hs, hg]
  have hbcc_pairs :
      (∑ p ∈ labelPairs (insideLabels e), Fpair p.1 p.2) =
        (∑ i : Fin (n + 2), ∑ j ∈ Finset.Iio i,
          smearPotential S Ge (blobPairProfile (η i) (η j)) ((z j).1 - (z i).1)) -
        (∑ i : Fin (n + 2), ∑ j ∈ Finset.Iio i, Ge ((z i).1 - (z j).1)) := by
    rw [labelPairs_sum_eq_Iio_on (insideEquiv e) Fpair hFpair_sym, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : ((insideEquiv e i : ↥(insideLabels e)) : Fin (M.q * l ^ 3)) = e (.inl i) := rfl
    have hj : ((insideEquiv e j : ↥(insideLabels e)) : Fin (M.q * l ^ 3)) = e (.inl j) := rfl
    rw [hi, hj]
    simp only [Fpair, hprof, hx_inl]
    have hg : Ge ((z j).1 - (z i).1) = Ge ((z i).1 - (z j).1) := by
      rw [← hGe_even, neg_sub]
    rw [hg]
  have hbcc_self :
      (∑ p ∈ insideLabels e,
        smearPotential S Ge (blobPairProfile (ρ_prof p) (ρ_prof p)) 0 / 2) =
      ∑ i : Fin (n + 2), smearPotential S Ge (blobPairProfile (η i) (η i)) 0 / 2 := by
    unfold insideLabels
    rw [Finset.sum_image hinl_inj]
    refine Finset.sum_congr rfl fun i _ => by simp only [hprof, η]
  have hbcc_ext :
      (∑ p ∈ insideLabels e, ∑ q ∈ (insideLabels e)ᶜ,
        (smearPotential S Ge (ρ_prof p) ((x q).1 - (x p).1) - Ge ((x q).1 - (x p).1))) =
      (∑ i : Fin (n + 2), ∑ k : Fin m, smearPotential S Ge (η i) ((b k).1 - (z i).1)) -
        (∑ i : Fin (n + 2), ∑ k : Fin m, Ge ((b k).1 - (z i).1)) := by
    rw [compl_insideLabels_eq e]
    unfold insideLabels
    rw [Finset.sum_image hinl_inj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image hinr_inj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by simp only [hprof, hx_inl, hx_inr, η]
  have hbcc_nuc :
      (∑ p ∈ insideLabels e, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        (smearPotential S Ge (ρ_prof p) ((x p).1 - nucleusCell M l hl j s) -
          Ge ((x p).1 - nucleusCell M l hl j s))) =
      (∑ i : Fin (n + 2), ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        smearPotential S Ge (η i) ((z i).1 - nucleusCell M l hl j s)) -
      (∑ i : Fin (n + 2), ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        Ge ((z i).1 - nucleusCell M l hl j s)) := by
    unfold insideLabels
    rw [Finset.sum_image hinl_inj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => by
      simp only [hprof, hx_inl, η]
      ring
  have hpot_sum :
      (∑ i : Fin (n + 2), chamberPotential M hl Ge b (z i).1) =
        (∑ i : Fin (n + 2), ∑ k : Fin m, Ge ((b k).1 - (z i).1)) -
        (∑ i : Fin (n + 2), ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
          M.charge s * Ge ((z i).1 - nucleusCell M l hl j s)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [chamberPotential, nucleusCell]
  dsimp only [rhs]
  unfold blobCoulombChange
  change ((∫ Z : Cell × Cell, G (Z.1 - Z.2) * (ρ Z.1 * ρ Z.2) ∂μ.prod μ) / 2 +
      (∑ k : Fin m, ∫ θ, G ((b k).1 - θ) * ρ θ ∂μ) -
      (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        ∫ θ, G (θ - toCell (toCoord S (M.nuclearPosition l j s))) * ρ θ ∂μ) +
      (C / (l : ℝ)) * (n + 2 : ℝ) / 2) -
    ((∑ i : Fin (n + 2), ∑ j ∈ Finset.Iio i, Ge ((z i).1 - (z j).1)) +
      ∑ i : Fin (n + 2), chamberPotential M hl Ge b (z i).1) =
    ((∑ p ∈ labelPairs (insideLabels e), Fpair p.1 p.2) +
      (∑ p ∈ insideLabels e,
        smearPotential S Ge (blobPairProfile (ρ_prof p) (ρ_prof p)) 0 / 2) +
      (∑ p ∈ insideLabels e, ∑ q ∈ (insideLabels e)ᶜ,
        (smearPotential S Ge (ρ_prof p) ((x q).1 - (x p).1) - Ge ((x q).1 - (x p).1))) -
      (∑ p ∈ insideLabels e, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        (smearPotential S Ge (ρ_prof p) ((x p).1 - nucleusCell M l hl j s) -
          Ge ((x p).1 - nucleusCell M l hl j s)))) +
      (C / (l : ℝ)) * (n + 2 : ℝ) / 2
  rw [hpair_int, hext_int, hnuc_int, hpot_sum, hbcc_pairs, hbcc_self, hbcc_ext, hbcc_nuc]
  ring

/-! ### Joint measurability of calibrated `smearPotential` and `blobCoulombChange` -/

/-- **Joint measurability of `smearPotential` on a single dilated blob `calProfile u a`.** -/
theorem measurable_calSmearPotential {S : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun x => u x ^ 2)) :
    Measurable fun p : ℝ × Cell => smearPotential S G (calProfile u p.1) p.2 := by
  let Gm := hG.aestronglyMeasurable.mk G
  have mGm : Measurable Gm := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have eGm : G =ᵐ[μcell] Gm := hG.aestronglyMeasurable.ae_eq_mk
  have iGm : Integrable Gm μcell := hG.congr eGm
  let η₀ : Phys → ℝ := fun q => u q ^ 2
  have hη₀ : Continuous η₀ := hsm.smooth.continuous
  let k : (ℝ × Cell) × Phys → ℝ := fun q =>
    (if 0 < q.1.1 then (q.1.1 ^ 3)⁻¹ * η₀ (q.1.1⁻¹ • q.2) else η₀ q.2) *
      Gm (q.1.2 - S.lift id q.2)
  have mk : Measurable k := by
    apply Measurable.mul
    · apply Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
      · exact (((measurable_fst.comp measurable_fst).pow_const 3).inv).mul
          (hη₀.measurable.comp (((measurable_fst.comp measurable_fst).inv).smul measurable_snd))
      · exact hη₀.measurable.comp measurable_snd
    · exact mGm.comp ((measurable_snd.comp measurable_fst).sub
        ((measurable_liftId S).comp measurable_snd))
  have hcal (a : ℝ) (y : Phys) :
      calProfile u a y = if 0 < a then (a ^ 3)⁻¹ * η₀ (a⁻¹ • y) else η₀ y := by
    unfold calProfile
    split_ifs with ha
    · exact blobProfile_eq ha 0 y
    · rfl
  have hfun : (fun p : ℝ × Cell => smearPotential S G (calProfile u p.1) p.2) =
      fun p => ∫ y, k (p, y) := by
    funext p
    rw [smearPotential_congr_ae S eGm,
      (smearPotential_eq_phys_integral iGm (calProfile_smear hsm p.1) p.2).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [k, hcal]
  rw [hfun]
  exact (mk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- **Joint measurability of `smearPotential` on a pair convolution
`blobPairProfile (calProfile u a₁) (calProfile u a₂)`.** -/
theorem measurable_calPairSmearPotential {S : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun x => u x ^ 2)) :
    Measurable fun p : (ℝ × ℝ) × Cell =>
      smearPotential S G (blobPairProfile (calProfile u p.1.1) (calProfile u p.1.2)) p.2 := by
  let Gm := hG.aestronglyMeasurable.mk G
  have mGm : Measurable Gm := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have eGm : G =ᵐ[μcell] Gm := hG.aestronglyMeasurable.ae_eq_mk
  have iGm : Integrable Gm μcell := hG.congr eGm
  let η₀ : Phys → ℝ := fun q => u q ^ 2
  have hη₀ : Continuous η₀ := hsm.smooth.continuous
  have hcal_eq (a : ℝ) (y : Phys) :
      calProfile u a y = if 0 < a then (a ^ 3)⁻¹ * η₀ (a⁻¹ • y) else η₀ y := by
    unfold calProfile
    split_ifs with ha
    · exact blobProfile_eq ha 0 y
    · rfl
  have mcal : Measurable (fun q : ℝ × Phys => calProfile u q.1 q.2) := by
    have heq : (fun q : ℝ × Phys => calProfile u q.1 q.2) =
        fun q => if 0 < q.1 then (q.1 ^ 3)⁻¹ * η₀ (q.1⁻¹ • q.2) else η₀ q.2 :=
      funext fun q => hcal_eq q.1 q.2
    rw [heq]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_
      (hη₀.measurable.comp measurable_snd)
    exact ((measurable_fst.pow_const 3).inv).mul
      (hη₀.measurable.comp (measurable_fst.inv.smul measurable_snd))
  -- Joint measurability of `((a₁, a₂), y) ↦ blobPairProfile (calProfile u a₁) (calProfile u a₂) y`
  let kconv : ((ℝ × ℝ) × Phys) × Phys → ℝ := fun q =>
    calProfile u q.1.1.1 q.2 * calProfile u q.1.1.2 (q.1.2 - q.2)
  have mkconv : Measurable kconv :=
    (mcal.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul
      (mcal.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  have mpair : Measurable (fun r : (ℝ × ℝ) × Phys =>
      blobPairProfile (calProfile u r.1.1) (calProfile u r.1.2) r.2) := by
    have heq : (fun r : (ℝ × ℝ) × Phys =>
        blobPairProfile (calProfile u r.1.1) (calProfile u r.1.2) r.2) =
        fun r => ∫ x, kconv (r, x) := by
      funext r
      simp only [blobPairProfile, convolution_def, ContinuousLinearMap.mul_apply', kconv]
    rw [heq]
    exact (mkconv.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  -- Joint measurability of the `smearPotential` integral over `y : Phys`
  let k : ((ℝ × ℝ) × Cell) × Phys → ℝ := fun q =>
    blobPairProfile (calProfile u q.1.1.1) (calProfile u q.1.1.2) q.2 *
      Gm (q.1.2 - S.lift id q.2)
  have mk : Measurable k :=
    (mpair.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (mGm.comp ((measurable_snd.comp measurable_fst).sub
        ((measurable_liftId S).comp measurable_snd)))
  have hfun : (fun p : (ℝ × ℝ) × Cell =>
      smearPotential S G (blobPairProfile (calProfile u p.1.1) (calProfile u p.1.2)) p.2) =
      fun p => ∫ y, k (p, y) := by
    funext p
    have hs := greenSmear_convolution_data (calProfile_smear hsm p.1.1) (calProfile_smear hsm p.1.2)
    rw [smearPotential_congr_ae S eGm, (smearPotential_eq_phys_integral iGm hs p.2).2]
  rw [hfun]
  exact (mk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- **Almost-everywhere invariance of `blobCoulombChange` under `G =ᵐ[μcell] G'`**
on `fermionConfigMeasure`, allowing configuration-dependent inside sets and blob profiles. -/
theorem blobCoulombChange_congr_ae {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G G' : Cell → ℝ} (hGG' : G =ᵐ[μcell] G')
    (I : SectorConfig (M.q * l ^ 3) → Finset (Fin (M.q * l ^ 3)))
    (ρ : SectorConfig (M.q * l ^ 3) → Fin (M.q * l ^ 3) → Phys → ℝ) :
    (fun x => blobCoulombChange M l hl G (I x) (ρ x) x) =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)]
      fun x => blobCoulombChange M l hl G' (I x) (ρ x) x := by
  let _ := M.fintypeSite
  have neg : (fun θ => G (-θ)) =ᵐ[μcell] fun θ => G' (-θ) :=
    (Measure.measurePreserving_neg μcell).quasiMeasurePreserving.ae_eq_comp hGG'
  filter_upwards [radial_kernel_arguments M l hl hGG', radial_kernel_arguments M l hl neg]
    with x h1 h2
  have hpair_G (i k : Fin (M.q * l ^ 3)) (hne : i ≠ k) :
      G ((x k).1 - (x i).1) = G' ((x k).1 - (x i).1) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.1 k i hlt
    · have e := h2.1 i k hgt
      simpa only [neg_sub] using e
  unfold blobCoulombChange
  dsimp only
  have s1 : (∑ p ∈ labelPairs (I x),
      (smearPotential (Λ.supercell l hl) G (blobPairProfile (ρ x p.1) (ρ x p.2))
          ((x p.2).1 - (x p.1).1) - G ((x p.2).1 - (x p.1).1))) =
      ∑ p ∈ labelPairs (I x),
        (smearPotential (Λ.supercell l hl) G' (blobPairProfile (ρ x p.1) (ρ x p.2))
            ((x p.2).1 - (x p.1).1) - G' ((x p.2).1 - (x p.1).1)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [smearPotential_congr_ae _ hGG', hpair_G p.1 p.2 hlt.ne]
  have s2 : (∑ i ∈ I x,
      smearPotential (Λ.supercell l hl) G (blobPairProfile (ρ x i) (ρ x i)) 0 / 2) =
      ∑ i ∈ I x,
        smearPotential (Λ.supercell l hl) G' (blobPairProfile (ρ x i) (ρ x i)) 0 / 2 :=
    Finset.sum_congr rfl fun i _ => by rw [smearPotential_congr_ae _ hGG']
  have s3 : (∑ i ∈ I x, ∑ k ∈ (I x)ᶜ,
      (smearPotential (Λ.supercell l hl) G (ρ x i) ((x k).1 - (x i).1) -
        G ((x k).1 - (x i).1))) =
      ∑ i ∈ I x, ∑ k ∈ (I x)ᶜ,
        (smearPotential (Λ.supercell l hl) G' (ρ x i) ((x k).1 - (x i).1) -
          G' ((x k).1 - (x i).1)) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
    have hne : i ≠ k := by
      rintro rfl
      exact (Finset.mem_compl.mp hk) hi
    rw [smearPotential_congr_ae _ hGG', hpair_G i k hne]
  have s4 : (∑ i ∈ I x, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
      (smearPotential (Λ.supercell l hl) G (ρ x i) ((x i).1 - nucleusCell M l hl j s) -
        G ((x i).1 - nucleusCell M l hl j s))) =
      ∑ i ∈ I x, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        (smearPotential (Λ.supercell l hl) G' (ρ x i) ((x i).1 - nucleusCell M l hl j s) -
          G' ((x i).1 - nucleusCell M l hl j s)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => ?_
    have hnuc : G ((x i).1 - nucleusCell M l hl j s) = G' ((x i).1 - nucleusCell M l hl j s) :=
      h1.2 i j s
    rw [smearPotential_congr_ae _ hGG', hnuc]
  rw [s1, s2, s3, s4]

/-! ### Helper decompositions for Borel measurability of `blobCoulombChange` -/

private def calSmearPotential (S : Lattice) (G : Cell → ℝ) (u : Phys → ℝ) (p : ℝ × Cell) : ℝ :=
  smearPotential S G (calProfile u p.1) p.2

private def calPairSmearPotential (S : Lattice) (G : Cell → ℝ) (u : Phys → ℝ)
    (p : (ℝ × ℝ) × Cell) : ℝ :=
  smearPotential S G (blobPairProfile (calProfile u p.1.1) (calProfile u p.1.2)) p.2

private def orderedLabelPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2

private def nuclearCalTerm {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (Ge : Cell → ℝ) (u : Phys → ℝ) (q : ℝ × Cell) : ℝ :=
  letI := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
    (calSmearPotential (Λ.supercell l hl) Ge u (q.1, q.2 - nucleusCell M l hl j s) -
      Ge (q.2 - nucleusCell M l hl j s))

private theorem blobCoulombChange_calProfile_eq {Λ : Lattice} (M : NeutralMotif Λ)
    (l : ℕ) (hl : 1 ≤ l) (O : Set Cell) (Ge : Cell → ℝ) (u : Phys → ℝ)
    (c : SectorConfig (M.q * l ^ 3) → Fin (M.q * l ^ 3) → ℝ)
    (x : SectorConfig (M.q * l ^ 3)) :
    blobCoulombChange M l hl Ge (radialCoreLabels O x) (fun i => calProfile u (c x i)) x =
      (∑ p ∈ orderedLabelPairs (M.q * l ^ 3),
        O.indicator (fun _ => (1 : ℝ)) (x p.1).1 *
        O.indicator (fun _ => (1 : ℝ)) (x p.2).1 *
        (calPairSmearPotential (Λ.supercell l hl) Ge u
          ((c x p.1, c x p.2), (x p.2).1 - (x p.1).1) - Ge ((x p.2).1 - (x p.1).1))) +
      (∑ i : Fin (M.q * l ^ 3), O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        (calSelfPotential (Λ.supercell l hl) Ge u (c x i) / 2)) +
      (∑ i : Fin (M.q * l ^ 3), ∑ k : Fin (M.q * l ^ 3),
        O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        Oᶜ.indicator (fun _ => (1 : ℝ)) (x k).1 *
        (calSmearPotential (Λ.supercell l hl) Ge u (c x i, (x k).1 - (x i).1) -
          Ge ((x k).1 - (x i).1))) -
      (∑ i : Fin (M.q * l ^ 3), O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        nuclearCalTerm M l hl Ge u (c x i, (x i).1)) := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  unfold blobCoulombChange nuclearCalTerm calSelfPotential calSmearPotential calPairSmearPotential
  have hmem (i : Fin (M.q * l ^ 3)) : i ∈ radialCoreLabels O x ↔ (x i).1 ∈ O := by
    simp [radialCoreLabels]
  have h1 :
      (∑ p ∈ labelPairs (radialCoreLabels O x),
        (smearPotential S Ge
          (blobPairProfile (calProfile u (c x p.1)) (calProfile u (c x p.2)))
          ((x p.2).1 - (x p.1).1) - Ge ((x p.2).1 - (x p.1).1))) =
      ∑ p ∈ orderedLabelPairs (M.q * l ^ 3),
        O.indicator (fun _ => (1 : ℝ)) (x p.1).1 *
        O.indicator (fun _ => (1 : ℝ)) (x p.2).1 *
        (smearPotential S Ge
          (blobPairProfile (calProfile u (c x p.1)) (calProfile u (c x p.2)))
          ((x p.2).1 - (x p.1).1) - Ge ((x p.2).1 - (x p.1).1)) := by
    have hflt : labelPairs (radialCoreLabels O x) =
        (orderedLabelPairs (M.q * l ^ 3)).filter
          fun p => p.1 ∈ radialCoreLabels O x ∧ p.2 ∈ radialCoreLabels O x := by
      ext p
      simp only [labelPairs, orderedLabelPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      tauto
    rw [hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · obtain ⟨hp1, hp2⟩ := hp
      simp [(hmem p.1).mp hp1, (hmem p.2).mp hp2]
    · by_cases h1' : (x p.1).1 ∈ O
      · have h2' : (x p.2).1 ∉ O := fun hh => hp ⟨(hmem p.1).mpr h1', (hmem p.2).mpr hh⟩
        simp [h2']
      · simp [h1']
  have h2 :
      (∑ i ∈ radialCoreLabels O x,
        smearPotential S Ge
          (blobPairProfile (calProfile u (c x i)) (calProfile u (c x i))) 0 / 2) =
      ∑ i : Fin (M.q * l ^ 3), O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        (smearPotential S Ge
          (blobPairProfile (calProfile u (c x i)) (calProfile u (c x i))) 0 / 2) := by
    simp only [radialCoreLabels, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi <;> simp [hi]
  have h3 :
      (∑ i ∈ radialCoreLabels O x, ∑ k ∈ (radialCoreLabels O x)ᶜ,
        (smearPotential S Ge (calProfile u (c x i)) ((x k).1 - (x i).1) -
          Ge ((x k).1 - (x i).1))) =
      ∑ i : Fin (M.q * l ^ 3), ∑ k : Fin (M.q * l ^ 3),
        O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        Oᶜ.indicator (fun _ => (1 : ℝ)) (x k).1 *
        (smearPotential S Ge (calProfile u (c x i)) ((x k).1 - (x i).1) -
          Ge ((x k).1 - (x i).1)) := by
    have hc_eq : (radialCoreLabels O x)ᶜ = Finset.univ.filter fun k => (x k).1 ∉ O := by
      ext k
      simp [hmem k]
    rw [hc_eq]
    simp only [radialCoreLabels, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk <;> simp [hi, hk]
    · symm
      exact Finset.sum_eq_zero fun k _ => by simp [hi]
  have h4 :
      (∑ i ∈ radialCoreLabels O x, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        (smearPotential S Ge (calProfile u (c x i))
          ((x i).1 - nucleusCell M l hl j s) -
          Ge ((x i).1 - nucleusCell M l hl j s))) =
      ∑ i : Fin (M.q * l ^ 3), O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
          (smearPotential S Ge (calProfile u (c x i))
            ((x i).1 - nucleusCell M l hl j s) -
            Ge ((x i).1 - nucleusCell M l hl j s))) := by
    simp only [radialCoreLabels, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi <;> simp [hi]
  change (∑ p ∈ labelPairs (radialCoreLabels O x), _) +
      (∑ i ∈ radialCoreLabels O x, _) +
      (∑ i ∈ radialCoreLabels O x, ∑ k ∈ (radialCoreLabels O x)ᶜ, _) -
      (∑ i ∈ radialCoreLabels O x, ∑ j, ∑ s, _) = _
  rw [h1, h2, h3, h4]

private theorem measurable_pos_at {N : ℕ} (i : Fin N) :
    Measurable fun x : SectorConfig N => (x i).1 :=
  measurable_fst.comp (measurable_pi_apply i)

private theorem measurable_pos_diff {N : ℕ} (i k : Fin N) :
    Measurable fun x : SectorConfig N => (x k).1 - (x i).1 := by
  fun_prop

private theorem measurable_ind_at {N : ℕ} {O : Set Cell} (mO : MeasurableSet O) (i : Fin N) :
    Measurable fun x : SectorConfig N => O.indicator (fun _ => (1 : ℝ)) (x i).1 :=
  (measurable_const.indicator mO).comp (measurable_pos_at i)

private theorem measurable_bcc_pair_sum {N : ℕ} {S : Lattice} {O : Set Cell} (mO : MeasurableSet O)
    {Ge : Cell → ℝ} (mGe : Measurable Ge) (iGe : Integrable Ge μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun q => u q ^ 2))
    {c : SectorConfig N → Fin N → ℝ} (mc : ∀ i, Measurable fun x => c x i) :
    Measurable fun x : SectorConfig N =>
      ∑ p ∈ orderedLabelPairs N,
        O.indicator (fun _ => (1 : ℝ)) (x p.1).1 *
        O.indicator (fun _ => (1 : ℝ)) (x p.2).1 *
        (calPairSmearPotential S Ge u
          ((c x p.1, c x p.2), (x p.2).1 - (x p.1).1) - Ge ((x p.2).1 - (x p.1).1)) := by
  have mSmear2 : Measurable (calPairSmearPotential S Ge u) :=
    measurable_calPairSmearPotential (S := S) iGe hsm
  refine Finset.measurable_sum (orderedLabelPairs N) fun p _ => ?_
  have m1 := (measurable_ind_at mO p.1).mul (measurable_ind_at mO p.2)
  have marg : Measurable fun x : SectorConfig N => ((c x p.1, c x p.2), (x p.2).1 - (x p.1).1) :=
    ((mc p.1).prodMk (mc p.2)).prodMk (measurable_pos_diff p.1 p.2)
  exact m1.mul ((mSmear2.comp marg).sub (mGe.comp (measurable_pos_diff p.1 p.2)))

private theorem measurable_bcc_self_sum {N : ℕ} {S : Lattice} {O : Set Cell} (mO : MeasurableSet O)
    {Ge : Cell → ℝ} (iGe : Integrable Ge μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun q => u q ^ 2))
    {c : SectorConfig N → Fin N → ℝ} (mc : ∀ i, Measurable fun x => c x i) :
    Measurable fun x : SectorConfig N =>
      ∑ i : Fin N, O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        (calSelfPotential S Ge u (c x i) / 2) := by
  have mSelf := measurable_calSelfPotential (S := S) iGe hsm
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_ind_at mO i).mul ((mSelf.comp (mc i)).div_const 2)

private theorem measurable_bcc_ext_sum {N : ℕ} {S : Lattice} {O : Set Cell} (mO : MeasurableSet O)
    {Ge : Cell → ℝ} (mGe : Measurable Ge) (iGe : Integrable Ge μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun q => u q ^ 2))
    {c : SectorConfig N → Fin N → ℝ} (mc : ∀ i, Measurable fun x => c x i) :
    Measurable fun x : SectorConfig N =>
      ∑ i : Fin N, ∑ k : Fin N,
        O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        Oᶜ.indicator (fun _ => (1 : ℝ)) (x k).1 *
        (calSmearPotential S Ge u (c x i, (x k).1 - (x i).1) -
          Ge ((x k).1 - (x i).1)) := by
  have mSmear1 : Measurable (calSmearPotential S Ge u) :=
    measurable_calSmearPotential (S := S) iGe hsm
  refine Finset.measurable_sum Finset.univ fun i _ =>
    Finset.measurable_sum Finset.univ fun k _ => ?_
  have m1 := (measurable_ind_at mO i).mul (measurable_ind_at mO.compl k)
  have marg : Measurable fun x : SectorConfig N => (c x i, (x k).1 - (x i).1) :=
    (mc i).prodMk (measurable_pos_diff i k)
  exact m1.mul ((mSmear1.comp marg).sub (mGe.comp (measurable_pos_diff i k)))

private theorem measurable_bcc_nuc_sum {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {O : Set Cell} (mO : MeasurableSet O)
    {Ge : Cell → ℝ} (mGe : Measurable Ge) (iGe : Integrable Ge μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun q => u q ^ 2))
    {c : SectorConfig (M.q * l ^ 3) → Fin (M.q * l ^ 3) → ℝ}
    (mc : ∀ i, Measurable fun x => c x i) :
    Measurable fun x : SectorConfig (M.q * l ^ 3) =>
      ∑ i : Fin (M.q * l ^ 3), O.indicator (fun _ => (1 : ℝ)) (x i).1 *
        nuclearCalTerm M l hl Ge u (c x i, (x i).1) := by
  let _ := M.fintypeSite
  have mSmear1 : Measurable (calSmearPotential (Λ.supercell l hl) Ge u) :=
    measurable_calSmearPotential (S := Λ.supercell l hl) iGe hsm
  have mNuc : Measurable (nuclearCalTerm M l hl Ge u) := by
    unfold nuclearCalTerm
    refine Finset.measurable_sum Finset.univ fun j _ =>
      Finset.measurable_sum Finset.univ fun s _ => ?_
    have md : Measurable fun q : ℝ × Cell => q.2 - nucleusCell M l hl j s := by fun_prop
    have marg : Measurable fun q : ℝ × Cell => (q.1, q.2 - nucleusCell M l hl j s) :=
      measurable_fst.prodMk md
    exact measurable_const.mul ((mSmear1.comp marg).sub (mGe.comp md))
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_ind_at mO i).mul (mNuc.comp ((mc i).prodMk (measurable_pos_at i)))

private theorem measurable_blobCoulombChange_calProfile {Λ : Lattice} (M : NeutralMotif Λ)
    (l : ℕ) (hl : 1 ≤ l) {O : Set Cell} (mO : MeasurableSet O)
    {Ge : Cell → ℝ} (mGe : Measurable Ge) (iGe : Integrable Ge μcell)
    {u : Phys → ℝ} (hsm : GreenSmear 1 (fun q => u q ^ 2))
    {c : SectorConfig (M.q * l ^ 3) → Fin (M.q * l ^ 3) → ℝ}
    (mc : ∀ i, Measurable fun x => c x i) :
    Measurable fun x : SectorConfig (M.q * l ^ 3) =>
      blobCoulombChange M l hl Ge (radialCoreLabels O x) (fun i => calProfile u (c x i)) x := by
  rw [show (fun x : SectorConfig (M.q * l ^ 3) =>
      blobCoulombChange M l hl Ge (radialCoreLabels O x) (fun i => calProfile u (c x i)) x) = _
    from funext (blobCoulombChange_calProfile_eq M l hl O Ge u c)]
  exact (((measurable_bcc_pair_sum mO mGe iGe hsm mc).add
    (measurable_bcc_self_sum mO iGe hsm mc)).add
    (measurable_bcc_ext_sum mO mGe iGe hsm mc)).sub
    (measurable_bcc_nuc_sum M l hl mO mGe iGe hsm mc)

/-! ### `CalibratedWindow` classical identity, error bound, measurability, and a.e. equivalence -/

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-- On `labelChamber I_set (radialCoreBall ...)`, `w.D.inside x` equals `I_set`. -/
theorem inside_eq_of_labelChamber (I_set : Finset (Fin w.D.N)) (x : SectorConfig w.D.N)
    (hx : x ∈ labelChamber I_set (radialCoreBall w.D.S w.D.z w.D.t)) :
    w.D.inside x = I_set := by
  ext k
  simp only [CountWindow.inside, radialCoreLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hx k

/-- **`CalibratedWindow` classical identity on a crowded placement chart.**
At `x = chamberJoin (placementChart I) (z.val, b)` with `z` inside and `b` outside
the collar ball, subtracting the old inside-involving point energy from
`interactionsRHS` yields `blobCoulombChange` with `w.D.inside x` and `w.trial.profile x`
(under `evenGreen w.D.B.green_eq`) plus `(d.C / l) * (n + 2) / 2`. -/
theorem interactionsRHS_sub_insidePoint_eq
    (I : CrowdedPlacement (M.q * w.D.l ^ 3) 2)
    (z : directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val))
    (hz : z.val ∈ chamberPositions (radialCoreBall w.D.S w.D.z w.D.t))
    (hb : b ∈ chamberPositions (radialCoreBall w.D.S w.D.z w.D.t)ᶜ) :
    let e := placementChart I
    let Ge := evenGreen w.D.B.green_eq
    let x := chamberJoin e (z.val, b)
    let oldInside :=
      (∑ i : Fin (innerCount I.val - 2 + 2), ∑ j ∈ Finset.Iio i,
        Ge ((z.val i).1 - (z.val j).1)) +
      ∑ i : Fin (innerCount I.val - 2 + 2), chamberPotential M w.D.hl Ge b (z.val i).1
    (w.banks e d.hu d.ub).interactionsRHS z b - oldInside =
      blobCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x +
        (d.C / (w.D.l : ℝ)) * ((innerCount I.val - 2 + 2 : ℕ) : ℝ) / 2 := by
  intro e Ge x oldInside
  have hℓ : 0 < w.D.ℓ := (physical_collar_width w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
  let yᵢ : Fin (innerCount I.val - 2 + 2) → Phys := fun i => w.L (z.val i).1
  let aᵢ : Fin (innerCount I.val - 2 + 2) → ℝ := fun i =>
    clippedRadius w.D.z w.D.t W w.D.r (yᵢ i)
  have ha (i : Fin (innerCount I.val - 2 + 2)) : 0 < aᵢ i :=
    (half_pos hℓ).trans_le (z.property.2.1 i)
  have hproj (i : Fin (innerCount I.val - 2 + 2)) : greenProjection w.D.S (yᵢ i) = (z.val i).1 :=
    z.property.1 i
  have hx_inl (i : Fin (innerCount I.val - 2 + 2)) : (x (e (.inl i))).1 = (z.val i).1 := by
    simp only [x, chamberJoin_at, Sum.elim_inl]
  have hprof (i : Fin (innerCount I.val - 2 + 2)) :
      w.trial.profile x (e (.inl i)) = blobProfile d.u (aᵢ i) (yᵢ i) := by
    have hclip : w.clip x (e (.inl i)) = aᵢ i := by
      simp only [CalibratedWindow.clip, hx_inl, aᵢ, yᵢ]
    simp only [CalibratedWindow.trial, hclip, ha i, ↓reduceIte, hx_inl, yᵢ]
  have hch : x ∈ labelChamber I.val (radialCoreBall w.D.S w.D.z w.D.t) := by
    rw [← placementChart_labels I]
    exact (chamberJoin_mem_labelChamber e (radialCoreBall w.D.S w.D.z w.D.t) (z.val, b)).mpr
      ⟨hz, hb⟩
  have hins : w.D.inside x = insideLabels e := by
    rw [w.inside_eq_of_labelChamber I.val x hch, placementChart_labels I]
  have hmain := interactionsRHS_sub_insidePoint_eq_blobCoulombChange
    M w.D.l w.D.hl w.D.B.green_eq e d.hsm aᵢ ha yᵢ z.val b d.C hproj (w.trial.profile x) hprof
  have hcast : ((innerCount I.val - 2 + 2 : ℕ) : ℝ) = ((innerCount I.val - 2 : ℕ) : ℝ) + 2 := by
    push_cast
    ring
  rw [hins, hcast]
  exact hmain

/-- **Gate-support bound on the chart interaction error.** Whenever `w.D.gate x ≠ 0`
and `x` lies in `labelChamber I.val (radialCoreBall ...)`, the bank remainder
`(d.C / l) * (n + 2) / 2` is at most `(max 0 d.C * A) * K^(3/2)`. -/
theorem interactions_error_le
    (I : CrowdedPlacement (M.q * w.D.l ^ 3) 2)
    (x : SectorConfig w.D.N) (hgate : w.D.gate x ≠ 0)
    (hx : x ∈ labelChamber I.val (radialCoreBall w.D.S w.D.z w.D.t)) :
    (d.C / (w.D.l : ℝ)) * ((innerCount I.val - 2 + 2 : ℕ) : ℝ) / 2 ≤
      (max 0 d.C * w.D.A) * w.D.K ^ (3 / 2 : ℝ) := by
  let e := placementChart I
  let k := innerCount I.val - 2 + 2
  let ι : Fin k ↪ Fin w.D.N :=
    ⟨fun i => e (.inl i), fun _ _ heq => Sum.inl.inj (e.injective heq)⟩
  have hinside (i : Fin k) : (x (ι i)).1 ∈ radialCoreBall w.D.S w.D.z w.D.t := by
    have hmem : ι i ∈ insideLabels e := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [placementChart_labels I] at hmem
    exact (hx (ι i)).mpr hmem
  have hcap : (k : ℝ) < 2 * (w.D.A * w.D.K) := (w.lists x hgate ι hinside).1
  have hl1 : (1 : ℝ) ≤ (w.D.l : ℝ) := by exact_mod_cast w.D.hl
  have hl0 : (0 : ℝ) < (w.D.l : ℝ) := by linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hC0 : 0 ≤ max 0 d.C := le_max_left 0 d.C
  have hCl : d.C / (w.D.l : ℝ) ≤ max 0 d.C :=
    (div_le_div_of_nonneg_right (le_max_right 0 d.C) hl0.le).trans (div_le_self hC0 hl1)
  have hK1 : 1 ≤ w.D.K := by linarith [w.D.hK]
  have hK32 : w.D.K ≤ w.D.K ^ (3 / 2 : ℝ) := by
    calc w.D.K = w.D.K ^ (1 : ℝ) := (Real.rpow_one w.D.K).symm
      _ ≤ w.D.K ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
  have hstep1 : (d.C / (w.D.l : ℝ)) * (k : ℝ) / 2 ≤ max 0 d.C * (k : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_right hCl hk0
    linarith
  have hstep2 : max 0 d.C * (k : ℝ) / 2 ≤ (max 0 d.C * w.D.A) * w.D.K := by
    have := mul_le_mul_of_nonneg_left hcap.le hC0
    linarith
  have hCA0 : 0 ≤ max 0 d.C * w.D.A := mul_nonneg hC0 w.D.hA.le
  exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hK32 hCA0)

/-- **Borel measurability of `blobCoulombChange` with `evenGreen`** on a
`CalibratedWindow`, suitable for `CalibratedWindow.placement_lintegral`. -/
theorem measurable_blobCoulombChange_even :
    Measurable fun x : SectorConfig w.D.N =>
      blobCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
        (w.D.inside x) (w.trial.profile x) x := by
  have hprof : (fun x : SectorConfig w.D.N =>
      blobCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
        (w.D.inside x) (w.trial.profile x) x) =
      fun x => blobCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
        (radialCoreLabels (radialCoreBall w.D.S w.D.z w.D.t) x)
        (fun i => calProfile d.u (w.clip x i)) x := by
    funext x
    rw [show w.trial.profile x = fun i => calProfile d.u (w.clip x i) from funext (w.profile_eq x)]
    rfl
  rw [hprof]
  exact measurable_blobCoulombChange_calProfile M w.D.l w.D.hl
    (measurableSet_radialCoreBall w.D.S w.D.z w.D.t)
    (evenGreen_measurable w.D.B.green_eq)
    (w.D.B.green_eq.1.congr (evenGreen_ae w.D.B.green_eq).symm)
    d.hsm
    (fun i => (continuous_clippedRadius w.D.z w.D.t W w.D.r).measurable.comp
      (w.mL.comp (measurable_pos_at i)))

/-- **Almost-everywhere agreement of the `evenGreen` `blobCoulombChange` with
`w.D.B.green` and `w.trial.coulomb`** under both `fermionConfigMeasure w.D.S w.D.N`
and `w.D.ν`. -/
theorem blobCoulombChange_even_ae_eq :
    let Ge := evenGreen w.D.B.green_eq
    ((fun x => blobCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x)
      =ᵐ[fermionConfigMeasure w.D.S w.D.N]
      fun x => blobCoulombChange M w.D.l w.D.hl w.D.B.green (w.D.inside x) (w.trial.profile x) x) ∧
    ((fun x => (w.D.gate x) ^ 2 *
        blobCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x)
      =ᵐ[fermionConfigMeasure w.D.S w.D.N] w.trial.coulomb) ∧
    ((fun x => (w.D.gate x) ^ 2 *
        blobCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x)
      =ᵐ[w.D.ν] w.trial.coulomb) := by
  intro Ge
  have hae := blobCoulombChange_congr_ae M w.D.l w.D.hl (evenGreen_ae w.D.B.green_eq)
    w.D.inside w.trial.profile
  have hmul : (fun x => (w.D.gate x) ^ 2 *
      blobCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x)
      =ᵐ[fermionConfigMeasure w.D.S w.D.N] w.trial.coulomb :=
    hae.mono fun x hx => congrArg ((w.D.gate x) ^ 2 * ·) hx
  have hν : (fun x => (w.D.gate x) ^ 2 *
      blobCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x)
      =ᵐ[w.D.ν] w.trial.coulomb :=
    w.D.B.configurationLaw_ac.ae_le hmul
  exact ⟨hae, hmul, hν⟩

end CalibratedWindow
end ThermalCrystals.PhysicalBoundary
