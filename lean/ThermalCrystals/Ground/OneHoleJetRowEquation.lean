import ThermalCrystals.Ground.SlotPairingBound
import ThermalCrystals.Ground.TheoremJTestedEqPlateau
import ThermalCrystals.Ground.OneHoleFrozenForm
import ThermalCrystals.Ground.GenericConormalCoulombTransport
import ThermalCrystals.PhysicalSpectatorHighTransferTail
import ThermalCrystals.SharedCountCalibratedPoleCore

/-! # The one-hole tested equation of the masked tagged chart column

The tagged chart column `F(x) = E.chartColumn c x` solves the weak tag equation
`ΔF = 2 (K_spec + V - E₀) F` (`chart_weak_equation`). Testing it against a spectator vector
`w = gate·gate·f`, with the gate inside the plateau of the smooth one-hole mask `b`, and
rewriting the spectator pairing as the regular one-hole form at displacement `x` gives
`oneHole_tested_equation`: the own-site pole `Z/|x|` moves from the form to the test.

* `oneColumn_regularForm_graph_action`: for almost every tag position, the regular one-hole
  form of an `H¹` test against the column is the pairing with the stress column plus the
  removed pole.
* `oneHoleRegularFormPair_smoothMask_of_fixed`, `inner_oneHoleSmoothMask_of_fixed`: a
  mask-fixed test does not see the mask on the other side.
* `ae_oneHoleSmoothMask_chartColumn_formDomain`: the masked chart column lies in the
  one-hole form domain for almost every displacement.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Laplacian

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private slotPairing_hardy_integrableOn from ThermalCrystals.Ground.SlotPairingBound

/-- The smooth one-hole gate is bounded by `1`. -/
theorem oneHoleSmoothRep_le_one (c_cell : Cell) (δ_red : ℝ) (m : ℕ) (q : SectorConfig m) :
    oneHoleSmoothRep c_cell δ_red m q ≤ 1 :=
  oneHoleSmoothSymbol_le_one c_cell δ_red m (0, 0, q)

/-- The slices of the smooth one-hole mask are the slices multiplied by its gate. -/
theorem oneHoleSmoothMask_slice {S' : Lattice} {m : ℕ} (c_cell : Cell) (δ_red : ℝ)
    (v : ColumnSpace S' m) (k : ℕ) (σ : Fin 2) :
    columnSlice (oneHoleSmoothMask S' m c_cell δ_red v) k σ =
      mult S' (oneHoleSmoothRep c_cell δ_red m) (columnSlice v k σ) := by
  rw [oneHoleSmoothMask_eq_columnMult, columnSlice_columnMult_eq]

/-- The spectator kinetic pairing of a mask-fixed `H¹` column does not see the smooth
one-hole mask on the other side. -/
theorem oneHoleKineticPair_smoothMask_of_fixed {S' : Lattice} {m : ℕ} {c_cell : Cell}
    {δ_red : ℝ} {w v : ColumnSpace S' m}
    (hw : ∀ k σ, sectorMemH1 S' (columnSlice w k σ))
    (hfix : oneHoleSmoothMask S' m c_cell δ_red w = w)
    (hv : ∀ k σ, sectorMemH1 S' (columnSlice v k σ)) :
    oneHoleKineticPair w (oneHoleSmoothMask S' m c_cell δ_red v) = oneHoleKineticPair w v := by
  let G := oneHoleSmoothFirstDerivatives S' m c_cell δ_red
  unfold oneHoleKineticPair
  refine tsum_congr fun k => Finset.sum_congr rfl fun σ _ => ?_
  have hsw : mult S' (oneHoleSmoothRep c_cell δ_red m) (columnSlice w k σ) = columnSlice w k σ := by
    rw [← oneHoleSmoothMask_slice, hfix]
  rw [oneHoleSmoothMask_slice]
  exact G.sectorKin_mult_of_fixed (oneHoleSmoothRep_le_one c_cell δ_red m) (hw k σ) hsw (hv k σ)

/-- The Hilbert pairing with a mask-fixed vector does not see the mask on the other side. -/
theorem inner_oneHoleSmoothMask_of_fixed {S' : Lattice} {m : ℕ} {c_cell : Cell} {δ_red : ℝ}
    {w : ColumnSpace S' m} (hfix : oneHoleSmoothMask S' m c_cell δ_red w = w)
    (v : ColumnSpace S' m) :
    inner ℂ w (oneHoleSmoothMask S' m c_cell δ_red v) = inner ℂ w v := by
  have h := (isSelfAdjoint_oneHoleSmoothMask S' m c_cell δ_red).isSymmetric w v
  change inner ℂ (oneHoleSmoothMask S' m c_cell δ_red w) v =
    inner ℂ w (oneHoleSmoothMask S' m c_cell δ_red v) at h
  rw [← h, hfix]

/-- A full-measure set of tag cells pulls back to a full-measure set of chart displacements. -/
theorem ae_chart_of_ae_cellMeasure {S' : Lattice} {P : Cell → Prop}
    (h : ∀ᵐ y ∂cellMeasure S', P y) (c : Phys) :
    ∀ᵐ x : Phys, P (greenProjection S' (c + x)) := by
  have h1 : ∀ᵐ y : Phys, P (greenProjection S' y) := ae_greenProjection_of_ae_cellMeasure S' h
  exact (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
    (p := fun y => P (greenProjection S' y)) h1

/-- The smooth one-hole mask of a vector of the hole-free form domain lies in the form
domain of its own width. -/
theorem OneHoleFormDomain.smoothMask_of_zero {S' : Lattice} {m : ℕ} {c_cell : Cell}
    {δ_red : ℝ} (hδ : 0 < δ_red) {v : ColumnSpace S' m} (hv : OneHoleFormDomain c_cell 0 v) :
    OneHoleFormDomain c_cell δ_red (oneHoleSmoothMask S' m c_cell δ_red v) := by
  have h := hv.mult (oneHoleSmoothFirstDerivatives S' m c_cell δ_red)
    (oneHoleSmoothRep_perm c_cell δ_red m)
  rw [← oneHoleSmoothMask_eq_columnMult] at h
  exact
    { fermion := h.fermion
      memH1 := h.memH1
      kin_summable := h.kin_summable
      exterior := by
        filter_upwards [oneHoleSmoothMask_coe S' m c_cell δ_red v] with p hp hnot
        rw [hp, oneHoleSmoothSymbol_eq_zero hδ hnot, Complex.ofReal_zero, zero_mul] }

/-- A gate inside the plateau of the smooth one-hole mask produces mask-fixed vectors. -/
theorem oneHoleSmoothMask_columnMult_of_plateau {S' : Lattice} {m : ℕ} {c_cell : Cell}
    {δ_red : ℝ} {gate : Rep m} (h : ∀ q, oneHoleSmoothRep c_cell δ_red m q * gate q = gate q)
    (u : ColumnSpace S' m) :
    oneHoleSmoothMask S' m c_cell δ_red (columnMult S' gate u) = columnMult S' gate u := by
  rw [oneHoleSmoothMask_eq_columnMult]
  apply Lp.ext
  filter_upwards [columnMult_ae (oneHoleSmoothRep c_cell δ_red m) (columnMult S' gate u),
    columnMult_ae gate u] with p h1 h2
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, h]

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The spectator kinetic pairing of an `H¹` test with the ground column is the Hilbert
pairing with the rest kinetic column, for almost every tag position. -/
theorem oneColumn_spectator_kinetic_action :
    ∀ᵐ y ∂cellMeasure S, ∀ w : ColumnSpace S n, (∀ k σ, sectorMemH1 S (columnSlice w k σ)) →
      oneHoleKineticPair w (E.column y) = inner ℂ w (E.restKinColumn y) := by
  filter_upwards [E.ae_columnSlice_column] with y hy w hw
  refine ((hasSum_inner_columnSlice w (E.restKinColumn y)).congr_fun fun k => ?_).tsum_eq
  refine Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨h, eqn⟩ := (hy k σ).2
  rw [sectorKin_eq_inner_kinOp S _ _ (hw k σ) h, eqn]

/-- The regular one-hole multiplier acting on the actual column entries. -/
theorem ae_oneHoleRegularPotential_column (g : GreenLocalRepresentative S E.cell.green) :
    ∀ᵐ y ∂cellMeasure S, ∀ᵐ p ∂columnMeasure S n, ∀ (c_cell : Cell) (Z : ℝ) (x : Phys),
      y = c_cell + greenProjection S x → x ∈ ball 0 (greenInjectivityRadius S) → x ≠ 0 →
      (E.oneHoleRegularPotential g c_cell Z x p.2.2 : ℂ) * E.columnFun y p =
        E.potentialColumnFun y p + ((Z / ‖x‖ - E.groundEnergy : ℝ) : ℂ) * E.columnFun y p := by
  have h := ae_tagSlice S (particles_succ M hl) (coulomb_congr_ae M l hl g.ae_eq)
  filter_upwards [h] with y hy
  apply ae_columnMeasure
  intro k
  filter_upwards [hy] with z hz
  intro c_cell Z x hyx hx hx0
  subst hyx
  unfold oneHoleRegularPotential potentialColumnFun columnFun
  dsimp only
  rw [twoHolePoleCorrection_offSite g hx hx0,
    ← coulomb_tagJoin_spin M l hl g.value _ z.1 z.2, hz]
  push_cast
  ring

/-- For almost every tag position the potential column is represented by its entries. -/
theorem ae_potentialColumn_coe :
    ∀ᵐ y ∂cellMeasure S, ⇑(E.potentialColumn y) =ᵐ[columnMeasure S n] E.potentialColumnFun y := by
  filter_upwards [E.ae_potentialColumnFun_memLp] with y hy
  exact coeFn_curryL2 hy

/-- For almost every tag position the column is represented by its entries. -/
theorem ae_column_coe :
    ∀ᵐ y ∂cellMeasure S, ⇑(E.column y) =ᵐ[columnMeasure S n] E.columnFun y := by
  filter_upwards [ae_memLp_slice E.columnFun_stronglyMeasurable
    (by rw [E.lintegral_columnFun_total]; exact ENNReal.natCast_lt_top _)] with y hy
  exact coeFn_curryL2 hy

/-- For almost every tag position the regular one-hole form of an `H¹` test against the
ground column is the Hilbert pairing with the stress column plus the removed own pole.
The exceptional set does not depend on the chart origin, the charge or the test. -/
theorem oneColumn_regularForm_graph_action (g : GreenLocalRepresentative S E.cell.green) :
    ∀ᵐ y ∂cellMeasure S, ∀ (c_cell : Cell) (Z : ℝ) (x : Phys),
      y = c_cell + greenProjection S x → x ∈ ball 0 (greenInjectivityRadius S) → x ≠ 0 →
      ∀ w : ColumnSpace S n, (∀ k σ, sectorMemH1 S (columnSlice w k σ)) →
      E.oneHoleRegularFormPair g c_cell Z x w (E.column y) =
        inner ℂ w (E.stressColumn y) + ((Z / ‖x‖ : ℝ) : ℂ) * inner ℂ w (E.column y) := by
  filter_upwards [E.oneColumn_spectator_kinetic_action, E.ae_potentialColumn_coe,
    E.ae_oneHoleRegularPotential_column g, E.ae_column_coe]
    with y kinetic potcol physical raw c_cell Z x eq hx nx w hw
  let f := E.column y
  let V (p : ColumnIndex n) : ℝ := E.oneHoleRegularPotential g c_cell Z x p.2.2
  let d : ℂ := ((Z / ‖x‖ - E.groundEnergy : ℝ) : ℂ)
  let v := E.potentialColumn y + d • f
  have mult : ⇑v =ᵐ[columnMeasure S n] fun p => (V p : ℂ) * f p := by
    filter_upwards [Lp.coeFn_add (E.potentialColumn y) (d • f), Lp.coeFn_smul d f, potcol, raw,
      physical] with p a b c₁ e h
    change (E.potentialColumn y + d • f) p = _
    rw [a, Pi.add_apply, b, Pi.smul_apply, smul_eq_mul, c₁]
    change _ = (V p : ℂ) * E.column y p
    rw [e]
    exact (h c_cell Z x eq hx nx).symm
  have integralEq : (∫ p, (V p : ℂ) * (conj (w p) * f p) ∂columnMeasure S n) = inner ℂ w v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mult] with p hp
    rw [hp, RCLike.inner_apply]
    ring
  change oneHoleKineticPair w (E.column y) +
    (∫ p, (V p : ℂ) * (conj (w p) * f p) ∂columnMeasure S n) = _
  rw [kinetic w hw, integralEq, ← inner_add_right, ← inner_smul_right, ← inner_add_right]
  apply congrArg (inner ℂ w)
  change E.restKinColumn y + (E.potentialColumn y + d • E.column y) =
    E.restKinColumn y + E.potentialColumn y - (E.groundEnergy : ℂ) • E.column y +
      ((Z / ‖x‖ : ℝ) : ℂ) • E.column y
  simp only [d, Complex.ofReal_sub, sub_smul]
  abel

/-- The regular one-hole form of a mask-fixed `H¹` test does not see the smooth mask on
the other side. -/
theorem oneHoleRegularFormPair_smoothMask_of_fixed (g : GreenLocalRepresentative S E.cell.green)
    (c_cell : Cell) (Z : ℝ) (x : Phys) {c' : Cell} {δ_red : ℝ} {w v : ColumnSpace S n}
    (hw : ∀ k σ, sectorMemH1 S (columnSlice w k σ))
    (hfix : oneHoleSmoothMask S n c' δ_red w = w)
    (hv : ∀ k σ, sectorMemH1 S (columnSlice v k σ)) :
    E.oneHoleRegularFormPair g c_cell Z x w (oneHoleSmoothMask S n c' δ_red v) =
      E.oneHoleRegularFormPair g c_cell Z x w v := by
  unfold oneHoleRegularFormPair
  rw [oneHoleKineticPair_smoothMask_of_fixed hw hfix hv]
  congr 1
  apply integral_congr_ae
  have hwae := oneHoleSmoothMask_coe S n c' δ_red w
  rw [hfix] at hwae
  filter_upwards [oneHoleSmoothMask_coe S n c' δ_red v, hwae] with p hp hq
  rw [hp]
  by_cases h0 : w p = 0
  · simp [h0]
  · have hm : (oneHoleSmoothSymbol c' δ_red n p : ℂ) = 1 := by
      have : ((oneHoleSmoothSymbol c' δ_red n p : ℂ) - 1) * w p = 0 := by
        rw [sub_mul, ← hq]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
    rw [hm, one_mul]

/-- For almost every tag position the ground column lies in the hole-free one-hole form
domain, for every centre. -/
theorem ae_column_oneHoleFormDomain_zero :
    ∀ᵐ y ∂cellMeasure S, ∀ c_cell : Cell, OneHoleFormDomain c_cell 0 (E.column y) := by
  filter_upwards [E.column_mem_operatorDomain] with y hy c_cell
  exact
    { fermion := hy.fermion
      memH1 := hy.memH1
      kin_summable := hy.kin_summable
      exterior := ae_of_all _ fun p hp =>
        (hp fun i => by rw [mul_zero]; exact dist_nonneg).elim }

/-- **The masked chart column is in the one-hole form domain** for almost every chart
displacement. -/
theorem ae_oneHoleSmoothMask_chartColumn_formDomain (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(volume : Measure Phys), OneHoleFormDomain (Transport.cellPoint S c) (δ / (l : ℝ))
      (oneHoleSmoothMask S n (Transport.cellPoint S c) (δ / (l : ℝ)) (E.chartColumn c x)) := by
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  filter_upwards [ae_chart_of_ae_cellMeasure E.ae_column_oneHoleFormDomain_zero c] with x hx
  exact (hx _).smoothMask_of_zero (div_pos hδ hl')

/-- The removed own pole against a smooth test is integrable on a chart ball, by Hardy's
inequality for the chart column. -/
theorem integrable_pole_chartColumn (c : Phys) {ρ : ℝ} (hρ : 0 < ρ) (b : Fin 3 → ℝ)
    (hball : ball c (4 * ρ) ⊆ hardyChartRegion S b) (Z : ℝ) {φ : Phys → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ ball 0 ρ)
    (w : ColumnSpace S n) :
    Integrable (fun x => ((Z / ‖x‖ * φ x : ℝ) : ℂ) * inner ℂ w (E.chartColumn c x)) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hH := slotPairing_hardy_integrableOn E c hρ b hball
  let K := |Z| * C * ‖w‖
  have hK : 0 ≤ K := by positivity
  have hF : AEStronglyMeasurable (E.chartColumn c) volume :=
    (E.column_stronglyMeasurable.comp_measurable
      ((PhysicalSpectator.measurable_greenProjection _).comp
        (measurable_const_add c))).aestronglyMeasurable
  have hbound : Integrable ((ball (0 : Phys) ρ).indicator
      fun x => K * (1 + ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2)) :=
    IntegrableOn.integrable_indicator
      (((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).add hH).const_mul K)
      measurableSet_ball
  refine hbound.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (Complex.measurable_ofReal.comp ((measurable_const.div measurable_norm).mul
      hφ.measurable)).aestronglyMeasurable.mul
      ((innerSL ℂ w).continuous.comp_aestronglyMeasurable hF)
  by_cases hx : x ∈ ball (0 : Phys) ρ
  · rw [indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div,
      abs_norm]
    have h1 : ‖inner ℂ w (E.chartColumn c x)‖ ≤ ‖w‖ * ‖E.chartColumn c x‖ := norm_inner_le_norm _ _
    have h2 : |φ x| ≤ C := (Real.norm_eq_abs _).symm.trans_le (hC x)
    have ht : ‖E.chartColumn c x‖ / ‖x‖ ≤ 1 + ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2 := by
      rw [← div_pow]
      nlinarith [sq_nonneg (‖E.chartColumn c x‖ / ‖x‖ - 1)]
    calc |Z| / ‖x‖ * |φ x| * ‖inner ℂ w (E.chartColumn c x)‖
        ≤ |Z| / ‖x‖ * C * (‖w‖ * ‖E.chartColumn c x‖) := by gcongr
      _ = K * (‖E.chartColumn c x‖ / ‖x‖) := by ring
      _ ≤ K * (1 + ‖E.chartColumn c x‖ ^ 2 / ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left ht hK
  · have hx' : x ∉ tsupport φ := fun h' => hx (hsupp h')
    rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx']
    simp

end GroundCell

/-- **The one-hole tested equation.** On a uniform chart ball and for large supercells,
the smooth-masked tagged chart column, tested against a spectator vector `w = gate·gate·f`
with the gate inside the plateau of the mask, solves the tag equation with the own-site pole
moved from the regular frozen form to the test side:
`∫ (-½Δφ - (Z/|x|)φ) ⟪w, b F(x)⟫ + ∫ φ 𝔞_x(w, b F(x)) = 0`. -/
theorem oneHole_tested_equation {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} :
    ∃ ρ > (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
    ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (gate : GateKinetic.Rep (spectators M l))
      (d : GateKinetic.FirstDerivatives (Λ.supercell l hl) gate),
      (∀ (π : Equiv.Perm (Fin (spectators M l))) q, gate (q ∘ π) = gate q) →
      (∀ q, oneHoleSmoothRep (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
        (spectators M l) q * gate q = gate q) →
      ∀ (f : ColumnSpace (Λ.supercell l hl) (spectators M l)),
      OneHoleFormDomain (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) f →
      ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 ρ →
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := Transport.cellPoint S c
      let Z := twoHoleSiteCharge M l hl z
      let w := columnMult S gate (columnMult S gate f)
      let b := oneHoleSmoothMask S n z (δ / (l : ℝ))
      Integrable (fun x : Phys =>
        ColumnEngine.tagCoulombTest Z φ x • inner ℂ w (b (E.chartColumn c x))) ∧
      Integrable (fun x : Phys =>
        (φ x : ℂ) * E.oneHoleRegularFormPair g z Z x w (b (E.chartColumn c x))) ∧
      (∫ x, ColumnEngine.tagCoulombTest Z φ x • inner ℂ w (b (E.chartColumn c x))) +
        (∫ x, (φ x : ℂ) * E.oneHoleRegularFormPair g z Z x w (b (E.chartColumn c x))) = 0 := by
  obtain ⟨ρ₀, hρ₀, hchart⟩ := supercell_chart_radius Λ
  have hρ : 0 < ρ₀ / 4 := by positivity
  obtain ⟨L₀, hL₀⟩ := exists_supercell_injectivity_gt Λ (ρ₀ / 4)
  refine ⟨ρ₀ / 4, hρ, L₀, fun l hl hL E g gate d hsym hplat f hf φ hφs hφc hφsupp => ?_⟩
  intro S n z Z w b
  obtain ⟨bc, hbc⟩ := hchart l hl c
  have hball4 : ball c (4 * (ρ₀ / 4)) ⊆ hardyChartRegion S bc := by
    rw [show 4 * (ρ₀ / 4) = ρ₀ by ring]
    exact hbc
  have hballρ : ball c (ρ₀ / 4) ⊆ hardyChartRegion S bc :=
    (ball_subset_ball (by linarith)).trans hbc
  have hinj : ρ₀ / 4 < greenInjectivityRadius S := hL₀ l hl hL
  -- the weak chart equation with the complexified test
  let φc : Phys → ℂ := fun x => (φ x : ℂ)
  have hφt : SlotHarmonic.IsTest φc :=
    ⟨Complex.ofRealCLM.contDiff.comp hφs, hφc.comp_left Complex.ofReal_zero⟩
  have hφcsupp : tsupport φc ⊆ ball 0 (ρ₀ / 4) :=
    (tsupport_comp_subset Complex.ofReal_zero φ).trans hφsupp
  obtain ⟨iS, hweak⟩ := chart_weak_equation E c (ρ₀ / 4) bc hballρ φc hφt hφcsupp
  have hlap : ∀ x, Δ φc x = ((Δ φ x : ℝ) : ℂ) := fun x =>
    (hφs.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  obtain ⟨hΔcont, hΔc, -⟩ := laplacian_complex_test hφt.1 hφt.2
  have iΔ : Integrable (fun x => Δ φc x • E.chartColumn c x) :=
    slotPairing_integrable_test_smul E c hΔcont hΔc
  -- pairing with the spectator test
  let P : Phys → ℂ := fun x => inner ℂ w (E.chartColumn c x)
  let Q : Phys → ℂ := fun x => inner ℂ w (S.lift E.stressColumn (c + x))
  let R : Phys → ℂ := fun x => ((Z / ‖x‖ * φ x : ℝ) : ℂ) * P x
  have eΔ : ∀ x, inner ℂ w (Δ φc x • E.chartColumn c x) = ((Δ φ x : ℝ) : ℂ) * P x := fun x => by
    rw [inner_smul_right, hlap]
  have eφ : ∀ x, inner ℂ w (φc x • S.lift E.stressColumn (c + x)) = (φ x : ℂ) * Q x :=
    fun x => inner_smul_right _ _ _
  have iΔP : Integrable (fun x => ((Δ φ x : ℝ) : ℂ) * P x) :=
    (iΔ.const_inner w).congr (ae_of_all _ eΔ)
  have iφQ : Integrable (fun x => (φ x : ℂ) * Q x) :=
    (iS.const_inner w).congr (ae_of_all _ eφ)
  have eInt : (∫ x, ((Δ φ x : ℝ) : ℂ) * P x) = 2 * ∫ x, (φ x : ℂ) * Q x := by
    have e1 : (∫ x, ((Δ φ x : ℝ) : ℂ) * P x) =
        inner ℂ w (∫ x, Δ φc x • E.chartColumn c x) := by
      rw [← integral_inner iΔ w]
      exact integral_congr_ae (ae_of_all _ fun x => (eΔ x).symm)
    have e2 : (∫ x, (φ x : ℂ) * Q x) =
        inner ℂ w (∫ x, φc x • S.lift E.stressColumn (c + x)) := by
      rw [← integral_inner iS w]
      exact integral_congr_ae (ae_of_all _ fun x => (eφ x).symm)
    rw [e1, e2, hweak, inner_smul_right]
  have iR : Integrable R :=
    E.integrable_pole_chartColumn c hρ bc hball4 Z hφs.continuous hφc hφsupp w
  -- the test vector is in the form domain and fixed by the mask
  have hwD : OneHoleFormDomain z (δ / (l : ℝ)) w := (hf.mult d hsym).mult d hsym
  have hwfix : b w = w := oneHoleSmoothMask_columnMult_of_plateau hplat _
  -- pointwise identities
  have hT1 : ∀ x, ColumnEngine.tagCoulombTest Z φ x • inner ℂ w (b (E.chartColumn c x)) =
      -(1 / 2 : ℂ) * (((Δ φ x : ℝ) : ℂ) * P x) - R x := by
    intro x
    rw [inner_oneHoleSmoothMask_of_fixed hwfix]
    simp only [ColumnEngine.tagCoulombTest, Complex.real_smul, R, P]
    push_cast
    ring
  have hnz : ∀ᵐ x : Phys, x ≠ 0 :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Phys))).mono fun x hx => hx
  have hT2 : ∀ᵐ x : Phys,
      (φ x : ℂ) * E.oneHoleRegularFormPair g z Z x w (b (E.chartColumn c x)) =
        (φ x : ℂ) * Q x + R x := by
    filter_upwards [ae_chart_of_ae_cellMeasure (E.oneColumn_regularForm_graph_action g) c,
      ae_chart_of_ae_cellMeasure E.ae_columnSlice_column c, hnz] with x hgraph hsl hx0
    by_cases hφx : φ x = 0
    · simp [hφx, R]
    have hxball : x ∈ ball (0 : Phys) (ρ₀ / 4) := hφsupp (subset_tsupport φ hφx)
    have hxinj : x ∈ ball (0 : Phys) (greenInjectivityRadius S) :=
      ball_subset_ball hinj.le hxball
    have hy : greenProjection S (c + x) = z + greenProjection S x :=
      oneHole_greenProjection_add S c x
    have hvH1 : ∀ k σ, sectorMemH1 S (columnSlice (E.chartColumn c x) k σ) :=
      fun k σ => (hsl k σ).2.fst.memH1
    rw [E.oneHoleRegularFormPair_smoothMask_of_fixed g z Z x hwD.memH1 hwfix hvH1]
    rw [show E.chartColumn c x = E.column (greenProjection S (c + x)) from rfl,
      hgraph z Z x hy hxinj hx0 w hwD.memH1]
    simp only [R, P, Q]
    change _ = (φ x : ℂ) * inner ℂ w (E.stressColumn (greenProjection S (c + x))) +
      ((Z / ‖x‖ * φ x : ℝ) : ℂ) * inner ℂ w (E.column (greenProjection S (c + x)))
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact ((iΔP.const_mul (-(1 / 2 : ℂ))).sub iR).congr (ae_of_all _ fun x => (hT1 x).symm)
  · exact (iφQ.add iR).congr (hT2.mono fun x hx => hx.symm)
  · rw [integral_congr_ae (ae_of_all _ hT1), integral_congr_ae hT2,
      integral_sub (iΔP.const_mul _) iR, integral_add iφQ iR, integral_const_mul, eInt]
    ring

end ThermalCrystals.Ground
