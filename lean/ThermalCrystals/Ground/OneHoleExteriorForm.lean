import ThermalCrystals.Ground.OneHoleFormTrace
import ThermalCrystals.Ground.SpectatorFormDensityHardy

/-! # Stability and graph-norm bounds for the one-hole exterior form -/

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private GroundCell.green_short_split nuclearShort_form_real taggedCoulomb_congr_ae
  taggedCoulomb_split_short from ThermalCrystals.Ground.SpectatorFormDensityHardy
open private coulomb_abs_le_of_bounded from ThermalCrystals.SharedCountCoulombFormBound

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

private theorem taggedCoulomb_ge_short_attraction (E : GroundCell M l hl) (z : Cell)
    (η : NeutralSmear) (K : Cell → ℝ) (m κ : ℝ) (hK : ∀ θ, |K θ - m| ≤ κ)
    (hSplit : E.cell.green =ᵐ[μcell]
      fun θ => K θ + positiveShort (Λ.supercell l hl) η θ - m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      -D - (∑ k : Fin (spectators M l), shortNuclearPotential M hl
            (positiveShort (Λ.supercell l hl) η) (q k).1) ≤
        taggedCoulomb M l hl E.cell.green z q := by
  classical
  let w := positiveShort (Λ.supercell l hl) η
  let H : Cell → ℝ := (fun θ => K θ - m) + w
  have hSplit' : E.cell.green =ᵐ[μcell] H :=
    hSplit.mono fun θ hθ => by simp only [hθ, H, Pi.add_apply, w]; ring
  have hw (θ : Cell) : 0 ≤ w θ := le_max_right _ _
  have hNuc (θ : Cell) : 0 ≤ shortNuclearPotential M hl w θ := by
    let _ := M.fintypeSite
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (M.charge_pos a).le (hw _)
  obtain ⟨C, hC, hBound⟩ := coulomb_abs_le_of_bounded M l hl (fun θ => K θ - m) κ hK
  let offset := shortNuclearPotential M hl H z - shortNuclearPotential M hl E.cell.green z
  refine ⟨C + shortNuclearPotential M hl w z + |offset|,
    add_nonneg (add_nonneg hC (hNuc z)) (abs_nonneg _), ?_⟩
  filter_upwards [taggedCoulomb_congr_ae M l hl hSplit' z] with q hq
  rw [hq, show taggedCoulomb M l hl H z q =
    coulomb M l hl (fun θ => K θ - m) (tagJoin (particles_succ M hl) ((z, 0), q)) +
      taggedCoulomb M l hl w z q from coulomb_add M l hl _ _ _,
    taggedCoulomb_split_short M l hl w]
  have hLow := (abs_le.mp (hBound (tagJoin (particles_succ M hl) ((z, 0), q)))).1
  have hTagRepulsion : 0 ≤ ∑ k : Fin (spectators M l), w ((q k).1 - z) :=
    Finset.sum_nonneg fun k _ => hw _
  have hPairRepulsion : 0 ≤ ∑ k : Fin (spectators M l), ∑ j ∈ Finset.Iio k,
      w ((q k).1 - (q j).1) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => hw _
  change _ ≤ _ + offset
  linarith only [hLow, hTagRepulsion, hPairRepulsion, neg_abs_le offset]

private theorem fixed_oneHole_sector_potential_bounds (E : GroundCell M l hl) (z : Cell) :
    let S := Λ.supercell l hl
    let n := spectators M l
    ∃ a b D : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ D ∧
      ∀ u : SpaceSpinL2 S n, sectorMemH1 S u →
        let J := ∫ q, taggedCoulomb M l hl E.cell.green z q * ‖u q‖ ^ 2
          ∂fermionConfigMeasure S n
        J ≤ a * (sectorKin S u u).re + b * ‖u‖ ^ 2 ∧
        -(1/2 : ℝ) * (sectorKin S u u).re - D * ‖u‖ ^ 2 ≤ J := by
  intro S n
  obtain ⟨η, _, K, m, κ, hη, -, hK, hs⟩ := GroundCell.green_short_split E
  obtain ⟨C, hC, hLower⟩ := taggedCoulomb_ge_short_attraction E z η K m κ hK hs
  obtain ⟨bN, hbN, hNuc⟩ := nuclearShort_form_real M hl n η hη
  obtain ⟨a, b, ha, hb, hUpper⟩ := E.taggedCoulomb_form_bound z
  refine ⟨a, b, C + bN, ha, hb, add_nonneg hC hbN, fun u hu => ?_⟩
  let μ := fermionConfigMeasure S n
  let V (q : SectorConfig n) := taggedCoulomb M l hl E.cell.green z q
  let W (q : SectorConfig n) := ∑ i : Fin n,
    shortNuclearPotential M hl (positiveShort S η) (q i).1
  have hMass : Integrable (fun q => ‖u q‖ ^ 2) μ := L2_integrable_norm_sq u
  have hV : Integrable (fun q => V q * ‖u q‖ ^ 2) μ :=
    E.integrable_taggedCoulomb_of_memH1 z hu
  obtain ⟨hi, hUp⟩ := hUpper u hu
  obtain ⟨hiN, hUpN⟩ := hNuc u hu
  constructor
  · exact (integral_mono hV hi (fun q => mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))).trans hUp
  · let A (q : SectorConfig n) := C * ‖u q‖ ^ 2
    let N (q : SectorConfig n) := W q * ‖u q‖ ^ 2
    have hA : Integrable A μ := hMass.const_mul C
    have hN : Integrable N μ := hiN
    have hLow : (∫ q, -(A q + N q) ∂μ) ≤ ∫ q, V q * ‖u q‖ ^ 2 ∂μ :=
      integral_mono_ae ((hA.add hN).neg) hV (hLower.mono fun q hq => by
        calc
          -(A q + N q) = (-C - W q) * ‖u q‖ ^ 2 := by dsimp only [A, N]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hq (sq_nonneg _))
    have hMassEq : (∫ q, A q ∂μ) = C * ‖u‖ ^ 2 := by
      dsimp only [A]
      rw [integral_const_mul, L2_integral_norm_sq]
    rw [integral_neg, integral_add hA hN, hMassEq] at hLow
    change (∫ q, N q ∂μ) ≤ _ at hUpN
    change _ ≤ ∫ q, V q * ‖u q‖ ^ 2 ∂μ
    linarith only [hUpN, hLow]

/-- The one-hole energy has fixed-cell upper and half-kinetic lower form bounds. -/
theorem GroundCell.oneHole_fixed_form_bounds (E : GroundCell M l hl) (z : Cell) :
    let S := Λ.supercell l hl
    let n := spectators M l
    ∃ a b D : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ D ∧
      ∀ v : ColumnSpace S n, SpectatorFormDomain E z v →
        (1/2 : ℝ) * columnKinForm v - D * ‖v‖ ^ 2 ≤ Transport.holeForm E z v ∧
        Transport.holeForm E z v ≤ (1 + a) * columnKinForm v + b * ‖v‖ ^ 2 := by
  intro S n
  obtain ⟨a, b, D, ha, hb, hD, hSector⟩ := fixed_oneHole_sector_potential_bounds E z
  let T := Transport.nuclearPotential M l hl E.cell.green z - E.groundEnergy
  refine ⟨a, b + |T|, D + |T|, ha, add_nonneg hb (abs_nonneg _), add_nonneg hD (abs_nonneg _),
    fun v hv => ?_⟩
  have hsK : HasSum (fun k : ℕ => ∑ σ : Fin 2,
      (sectorKin S (columnSlice v k σ) (columnSlice v k σ)).re) (columnKinForm v) :=
    hv.kin_summable.hasSum
  have hsV := E.hasSum_columnCoulombForm hv.coulomb_integrable
  have hsM := hasSum_norm_sq_columnSlice v
  have hUpper : E.columnCoulombForm z v ≤ a * columnKinForm v + b * ‖v‖ ^ 2 := by
    refine hasSum_le (fun k => ?_) hsV ((hsK.mul_left a).add (hsM.mul_left b))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => (hSector _ (hv.memH1 k σ)).1
  have hLower : -(1/2 : ℝ) * columnKinForm v - D * ‖v‖ ^ 2 ≤ E.columnCoulombForm z v := by
    refine hasSum_le (fun k => ?_) ((hsK.mul_left (-(1/2 : ℝ))).sub (hsM.mul_left D)) hsV
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun σ _ => (hSector _ (hv.memH1 k σ)).2
  have hEq : Transport.holeForm E z v = columnKinForm v + E.columnCoulombForm z v + T * ‖v‖ ^ 2 := by
    rw [Transport.holeForm_eq_spectatorForm_add E z v hv]
    unfold GroundCell.spectatorForm T
    ring
  have hT := mul_le_mul_of_nonneg_right (neg_abs_le T) (sq_nonneg ‖v‖)
  have hT' := mul_le_mul_of_nonneg_right (le_abs_self T) (sq_nonneg ‖v‖)
  rw [hEq]
  exact ⟨by nlinarith only [hLower, hT], by nlinarith only [hUpper, hT']⟩

private theorem oneHoleFormDomain_hasHole {l : ℕ} (hl : 1 ≤ l) {n : ℕ}
    (c : Phys) {δ : ℝ} (hδ : 0 < δ) {v : ColumnSpace (Λ.supercell l hl) n}
    (hv : OneHoleFormDomain (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) v) :
    Transport.HasHole (Λ.supercell l hl) c (oneHolePhysRadius Λ δ) v := by
  let S := Λ.supercell l hl
  have hsub := radialCoreBall_subset_oneHoleBall hl (c := c) (mul_oneHolePhysRadius_lt_two_mul Λ hδ)
  filter_upwards [hv.exterior] with p hp hne
  have hsupp : p ∈ oneHoleSupport (Transport.cellPoint S c) (δ / (l : ℝ)) n :=
    not_not.mp (fun hnot => hne (hp hnot))
  have hout (i : Fin n) : (p.2.2 i).1 ∉ radialCoreBall S c (oneHolePhysRadius Λ δ) := by
    intro hi
    have hlt := mem_ball.mp (hsub hi)
    rw [dist_comm] at hlt
    exact (not_lt_of_ge (hsupp i)) hlt
  classical
  unfold taggedCount regionTagCount
  have hcard :
      (Finset.univ.filter fun i : Fin n => (p.2.2 i).1 ∈ radialCoreBall S c
        (oneHolePhysRadius Λ δ)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i _ => hout i
  rw [hcard]
  simp

/-- The uniform physical lower bound dominates the mass on the reduced exterior domain
after the addition of one unit to the shift. -/
theorem oneHole_shift_dominates_mass (M : NeutralMotif Λ) (c : Phys) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s₀ : ℝ) (L₀ : ℕ), 0 ≤ s₀ ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (shift : ℝ), s₀ ≤ shift →
        ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
          OneHoleFormDomain (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) v →
          ‖v‖ ^ 2 ≤ Transport.holeForm E (Transport.cellPoint (Λ.supercell l hl) c) v + shift * ‖v‖ ^ 2 := by
  obtain ⟨C, L₀, hLower⟩ := Transport.oneHoleLowerAt_physical M c
    (oneHolePhysRadius Λ δ) (oneHolePhysRadius_pos Λ hδ)
  refine ⟨max C 0 + 1, L₀, by positivity, ?_⟩
  intro l hl hLarge E shift hShift v hv
  let z := Transport.cellPoint (Λ.supercell l hl) c
  have hForm : SpectatorFormDomain E z v := hv.toSpectatorFormDomain E z z _
  have h := hLower l hl hLarge E v hForm (oneHoleFormDomain_hasHole hl c hδ hv)
  have hBig : C + 1 ≤ shift := (add_le_add (le_max_left C 0) (le_refl (1 : ℝ))).trans hShift
  have hMul := mul_le_mul_of_nonneg_right hBig (sq_nonneg ‖v‖)
  linarith only [h, hMul]

private theorem oneHoleExteriorGraph_norm_sq {S : Lattice} {n : ℕ} {z : Cell} {width : ℝ}
    (w : oneHoleExteriorGraph S n z width) :
    ‖w‖ ^ 2 = ‖oneHoleExteriorEmbed S n z width w‖ ^ 2 +
      2 * columnKinForm (oneHoleExteriorEmbed S n z width w) := by
  have hKin := (oneHoleExteriorGraph_kinetic w).tsum_eq
  change ‖w.val‖ ^ 2 = ‖w.val none‖ ^ 2 + 2 * columnKinForm (w.val none)
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_prod_type, columnKinForm, hKin]
  ring

/-- The norm of the mass-dominating shifted form is equivalent to the complete exterior
graph norm in each fixed supercell. -/
theorem GroundCell.oneHole_exterior_graph_bounds (E : GroundCell M l hl) (z : Cell) (width shift : ℝ)
    (hShift : 0 ≤ shift)
    (hMass : ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      OneHoleFormDomain z width v → ‖v‖ ^ 2 ≤ Transport.holeForm E z v + shift * ‖v‖ ^ 2) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let I := oneHoleExteriorEmbed S n z width
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ w : oneHoleExteriorGraph S n z width,
        let q := Transport.holeForm E z (I w) + shift * ‖I w‖ ^ 2
        ‖w‖ ^ 2 ≤ A * q ∧ q ≤ B * ‖w‖ ^ 2 := by
  intro S n I
  obtain ⟨a, b, D, ha, hb, hD, hForm⟩ := E.oneHole_fixed_form_bounds z
  refine ⟨5 + 4 * D, 1 + a + b + shift, by positivity, by positivity, fun w => ?_⟩
  let v := I w
  let q := Transport.holeForm E z v + shift * ‖v‖ ^ 2
  have hv : OneHoleFormDomain z width v := oneHoleExteriorEmbed_domain w
  obtain ⟨hLow, hUp⟩ := hForm v (hv.toSpectatorFormDomain E z z width)
  have hk : 0 ≤ columnKinForm v := hv.kin_summable.hasSum.nonneg fun k =>
    Finset.sum_nonneg fun σ _ => (sectorKin_self_nonneg S _ (hv.memH1 k σ)).2
  have he : ‖w‖ ^ 2 = ‖v‖ ^ 2 + 2 * columnKinForm v := oneHoleExteriorGraph_norm_sq w
  have hm : ‖v‖ ^ 2 ≤ q := hMass v hv
  have hM := mul_le_mul_of_nonneg_left hm hD
  have hShiftM : 0 ≤ shift * ‖v‖ ^ 2 := mul_nonneg hShift (sq_nonneg _)
  change ‖w‖ ^ 2 ≤ (5 + 4 * D) * q ∧ q ≤ (1 + a + b + shift) * ‖w‖ ^ 2
  dsimp only [q] at hm hM ⊢
  constructor
  · nlinarith only [he, hLow, hm, hM, hShiftM]
  · have hVw : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith only [he, hk]
    have hKw : columnKinForm v ≤ ‖w‖ ^ 2 := by linarith only [he, hk, sq_nonneg ‖v‖]
    calc
      _ ≤ (1 + a) * columnKinForm v + (b + shift) * ‖v‖ ^ 2 := by linarith only [hUp]
      _ ≤ (1 + a) * ‖w‖ ^ 2 + (b + shift) * ‖w‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hKw (by positivity))
          (mul_le_mul_of_nonneg_left hVw (add_nonneg hb hShift))
      _ = _ := by ring

private theorem oneHoleKineticPair_conj {S : Lattice} {n : ℕ} (u v : ColumnSpace S n) :
    conj (oneHoleKineticPair u v) = oneHoleKineticPair v u := by
  simp only [oneHoleKineticPair, RCLike.conj_tsum, map_sum, sectorKin_conj]

private theorem oneHoleKineticPair_add_right {S : Lattice} {n : ℕ} {z : Cell} {width : ℝ}
    {u v w : ColumnSpace S n} (hu : OneHoleFormDomain z width u)
    (hv : OneHoleFormDomain z width v) (hw : OneHoleFormDomain z width w) :
    oneHoleKineticPair u (v + w) = oneHoleKineticPair u v + oneHoleKineticPair u w := by
  simp only [oneHoleKineticPair, oneHoleSlice_add,
    fun k σ => sectorKin_add_right S _ _ _ (hu.memH1 k σ) (hv.memH1 k σ) (hw.memH1 k σ),
    Finset.sum_add_distrib]
  exact (oneHoleKineticPair_summable hu hv).tsum_add (oneHoleKineticPair_summable hu hw)

private theorem oneHoleKineticPair_smul_right {S : Lattice} {n : ℕ}
    (a : ℂ) (u v : ColumnSpace S n) :
    oneHoleKineticPair u (a • v) = a * oneHoleKineticPair u v := by
  simp only [oneHoleKineticPair, oneHoleSlice_smul, sectorKin_smul_right, ← Finset.mul_sum,
    tsum_mul_left]

private theorem integrable_oneHole_potential_pair {S : Lattice} {n : ℕ}
    (V : ColumnIndex n → ℝ) (hV : Measurable V) (u v : ColumnSpace S n)
    (hu : Integrable (fun p => V p * ‖u p‖ ^ 2) (columnMeasure S n))
    (hv : Integrable (fun p => V p * ‖v p‖ ^ 2) (columnMeasure S n)) :
    Integrable (fun p => (V p : ℂ) * (conj (u p) * v p)) (columnMeasure S n) := by
  apply (hu.abs.add hv.abs).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable u).star.mul (Lp.aestronglyMeasurable v)))
  filter_upwards with p
  change ‖(V p : ℂ) * (conj (u p) * v p)‖ ≤ |V p * ‖u p‖ ^ 2| + |V p * ‖v p‖ ^ 2|
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sq]
  nlinarith only [mul_nonneg (abs_nonneg (V p)) (sq_nonneg (‖u p‖ - ‖v p‖)),
    mul_nonneg (abs_nonneg (V p)) (sq_nonneg ‖u p‖),
    mul_nonneg (abs_nonneg (V p)) (sq_nonneg ‖v p‖)]

/-- A fixed-cell shift that dominates column mass realizes the actual exterior form as a Hilbert
space. Its evaluation has the full exterior form domain as range. -/
theorem GroundCell.exists_oneHoleShiftedExteriorForm (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (z : Cell) (width shift : ℝ)
    (hShift : 0 ≤ shift)
    (hMass : ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      OneHoleFormDomain z width v → ‖v‖ ^ 2 ≤ Transport.holeForm E z v + shift * ‖v‖ ^ 2) :
    Nonempty (E.OneHoleShiftedExteriorForm g z width shift) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let I := oneHoleExteriorEmbed S n z width
  let T := shift + oneHoleNuclearPart M l hl g z 0
  let Z := twoHoleSiteCharge M l hl z
  let V (p : ColumnIndex n) := E.oneHoleRegularPotential g z Z 0 p.2.2
  let P := E.oneHoleShiftedFormPair g z T 0
  have hP (u v : ColumnSpace S n) :
      P u v = oneHoleKineticPair u v +
        (∫ p, (V p : ℂ) * (conj (u p) * v p) ∂columnMeasure S n) + T * inner ℂ u v := rfl
  have hV : Measurable V := by
    have hG := measurable_of_continuousOn_compl_singleton 0 g.continuous
    have hConfig : Measurable (fun p : ColumnIndex n =>
        tagJoin (particles_succ M hl) ((z + greenProjection S 0, 0), p.2.2)) :=
      (tagJoin (particles_succ M hl)).measurable.comp
        (measurable_const.prodMk (measurable_snd.comp measurable_snd))
    exact (((coulomb_measurable_of M l hl hG).comp hConfig).add_const _).sub_const _
  have hDiag (v : ColumnSpace S n) (hv : OneHoleFormDomain z width v) :
      (P v v).re = Transport.holeForm E z v + shift * ‖v‖ ^ 2 := by
    dsimp only [P]
    rw [E.re_oneHoleShiftedFormPair g z width T 0 hv,
      E.oneHoleRegularForm_zero_eq_holeForm g z width hv]
    dsimp only [T]
    ring
  have hSymm (u v : ColumnSpace S n) : conj (P v u) = P u v := by
    simp only [hP, map_add, oneHoleKineticPair_conj, map_mul, Complex.conj_ofReal,
      inner_conj_symm, ← integral_conj]
    congr 2
    apply integral_congr_ae
    filter_upwards with p
    simp only [Complex.conj_conj]
    ring
  have hAdd (u v w : ColumnSpace S n) (hu : OneHoleFormDomain z width u)
      (hv : OneHoleFormDomain z width v) (hw : OneHoleFormDomain z width w) :
      P u (v + w) = P u v + P u w := by
    have he : (fun p => (V p : ℂ) * (conj (u p) * (v + w) p)) =ᵐ[columnMeasure S n]
        fun p => (V p : ℂ) * (conj (u p) * v p) + (V p : ℂ) * (conj (u p) * w p) := by
      filter_upwards [Lp.coeFn_add v w] with p hp
      rw [hp, Pi.add_apply]
      ring
    have hInt (x : ColumnSpace S n) (hx : OneHoleFormDomain z width x) :
        Integrable (fun p => V p * ‖x p‖ ^ 2) (columnMeasure S n) :=
      E.integrable_oneHoleRegularPotential g z width Z 0 hx
    rw [hP, hP, hP, oneHoleKineticPair_add_right hu hv hw, integral_congr_ae he,
      integral_add (integrable_oneHole_potential_pair V hV u v (hInt u hu) (hInt v hv))
        (integrable_oneHole_potential_pair V hV u w (hInt u hu) (hInt w hw)), inner_add_right]
    ring
  have hSmul (u v : ColumnSpace S n) (a : ℂ) : P u (a • v) = a * P u v := by
    have he : (fun p => (V p : ℂ) * (conj (u p) * (a • v) p)) =ᵐ[columnMeasure S n]
        fun p => a * ((V p : ℂ) * (conj (u p) * v p)) := by
      filter_upwards [Lp.coeFn_smul a v] with p hp
      rw [hp, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [hP, oneHoleKineticPair_smul_right, integral_congr_ae he, integral_const_mul,
      inner_smul_right]
    ring
  obtain ⟨A, B, hA, hB, hBounds⟩ := E.oneHole_exterior_graph_bounds z width shift hShift hMass
  have hGraphDomain (v : oneHoleExteriorGraph S n z width) : OneHoleFormDomain z width (I v) :=
    oneHoleExteriorEmbed_domain v
  have hAddLeft (u v w : oneHoleExteriorGraph S n z width) :
      P (I (u + v)) (I w) = P (I u) (I w) + P (I v) (I w) := by
    rw [map_add, ← hSymm (I u + I v) (I w),
      hAdd (I w) (I u) (I v) (hGraphDomain w) (hGraphDomain u) (hGraphDomain v), map_add,
      hSymm, hSymm]
  have hSmulLeft (u v : oneHoleExteriorGraph S n z width) (a : ℂ) :
      P (I (a • u)) (I v) = conj a * P (I u) (I v) := by
    rw [map_smul, ← hSymm (a • I u) (I v), hSmul, map_mul, hSymm]
  have hMassDiag (v : oneHoleExteriorGraph S n z width) : ‖I v‖ ^ 2 ≤ (P (I v) (I v)).re := by
    rw [hDiag _ (hGraphDomain v)]
    exact hMass _ (hGraphDomain v)
  have hA' (v : oneHoleExteriorGraph S n z width) : ‖v‖ ^ 2 ≤ A * (P (I v) (I v)).re := by
    rw [hDiag _ (hGraphDomain v)]
    exact (hBounds v).1
  have hB' (v : oneHoleExteriorGraph S n z width) : (P (I v) (I v)).re ≤ B * ‖v‖ ^ 2 := by
    rw [hDiag _ (hGraphDomain v)]
    exact (hBounds v).2
  exact exists_normingFormRealization I (range_oneHoleExteriorEmbed S n z width) P
    (fun u v => hSymm (I u) (I v)) hAddLeft hSmulLeft hMassDiag hA hB hA' hB'

/-- The frozen one-hole exterior form realization, with the uniform physical mass shift. -/
theorem oneHole_shifted_form_realization_holds : oneHole_shifted_form_realization_statement := by
  intro Λ M c δ hδ
  obtain ⟨s₀, L₀, hs₀, hMass⟩ := oneHole_shift_dominates_mass M c δ hδ
  exact ⟨s₀, L₀, hs₀, fun l hl hL E g shift hShift =>
    E.exists_oneHoleShiftedExteriorForm g _ _ shift (hs₀.trans hShift)
      (hMass l hl hL E shift hShift)⟩


/-- The harmonic trace asymptotics statement with the physical exterior form realization discharged. -/
theorem oneHole_harmonic_trace_asymptotics_of_trace_jet_and_lift
    (hLift : oneHole_ambient_jet_lift_statement) (hJet : oneHole_trace_jet_statement) :
    oneHole_harmonic_trace_asymptotics_statement :=
  oneHole_harmonic_trace_asymptotics_of_trace_jet oneHole_shifted_form_realization_holds hLift hJet

end ThermalCrystals.Ground
