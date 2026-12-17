import ThermalCrystals.Ground.OneHoleJetLiftForm
import ThermalCrystals.Ground.OneHoleJetLiftTensor

/-! # The physical row for the one-hole gauged lift

Use the chart column at quarter width and test on the target exterior.
This keeps the shift of the actual exterior realization and uses clearance
only for the test. No fixed-cell multiplier bound enters a uniform estimate.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity PhysicalBoundary GateKinetic Transport
attribute [local instance] InnerProductSpace.complexToReal
local notation "μ" => (volume : Measure Phys)

/-- A continuous family of spectator multipliers on a fixed cell has an L²
action on a chart column locally. Only membership is used here. -/
private theorem local_lift_multiplier {S : Lattice} {n : ℕ} (R : ℝ)
    {G : Phys → Rep n} (hG : Continuous G) (P : Column 3 (ColumnSpace S n)) :
    ∃ B : Column 3 (ColumnSpace S n), ∀ᵐ x ∂μ, x ∈ ball 0 R →
      B x = columnMult S (G x) (P x) := by
  let L : Rep n →L[ℝ] ColumnSpace S n →L[ℝ] ColumnSpace S n :=
    LinearMap.mkContinuous₂
      { toFun := fun g =>
          ((gateCLM S n g).restrictScalars ℝ : ColumnSpace S n →L[ℝ] ColumnSpace S n)
        map_add' := fun g h => by
          ext v : 1
          show gateCLM S n (g + h) v = gateCLM S n g v + gateCLM S n h v
          rw [gateCLM_apply, gateCLM_apply, gateCLM_apply]
          exact columnMult_add_rep g h v
        map_smul' := fun a g => by
          ext v : 1
          show gateCLM S n (a • g) v = a • gateCLM S n g v
          rw [gateCLM_apply, gateCLM_apply]
          exact columnMult_smul_rep a g v }
      1 fun g v => by
        show ‖gateCLM S n g v‖ ≤ 1 * ‖g‖ * ‖v‖
        rw [gateCLM_apply, one_mul]
        exact norm_columnMult_le_rep g v
  have hL : ∀ g v, L g v = columnMult S g v := fun g v => by simp [L, gateCLM_apply]
  let gate := (ball (0 : Phys) R).indicator G
  obtain ⟨C, bound⟩ := (isCompact_closedBall (0 : Phys) R).exists_bound_of_continuousOn
    hG.continuousOn
  have m : MemLp gate ∞ μ := by
    refine memLp_top_of_bound (hG.stronglyMeasurable.indicator measurableSet_ball).aestronglyMeasurable
      (max C 0) (ae_of_all _ fun x => ?_)
    change ‖gate x‖ ≤ max C 0
    by_cases hx : x ∈ ball (0 : Phys) R
    · rw [show gate x = G x from indicator_of_mem hx G]
      exact (bound x (ball_subset_closedBall hx)).trans (le_max_left _ _)
    · rw [show gate x = 0 from indicator_of_notMem hx G, norm_zero]
      exact le_max_right _ _
  have mm : MemLp (fun x => L (gate x) (P x)) 2 μ := L.memLp_of_bilin 2 m (Lp.memLp P)
  refine ⟨mm.toLp _, ?_⟩
  filter_upwards [mm.coeFn_toLp] with x hx h
  exact hx.trans (by rw [show gate x = G x from indicator_of_mem h G, hL])

/-- The precise image of a squared gate used to test the physical row. -/
def OneHoleLiftTest {S : Lattice} {n : ℕ} (z : Cell) (w raw : ℝ)
    (v : ColumnSpace S n) : Prop :=
  OneHoleFormDomain z w v ∧ ∃ f : ColumnSpace S n, OneHoleFormDomain z raw f ∧
    v = oneHoleSmoothMask S n z w (oneHoleSmoothMask S n z w f)

private theorem half_mask_test {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∃ L : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let Z := twoHoleSiteCharge M l hl z
        ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
        ∀ a : ColumnSpace S n, OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ)) a →
          (∫ x, ColumnEngine.tagCoulombTest Z φ x • inner ℂ a (b (E.chartColumn c x))) +
            (∫ x, (φ x : ℂ) * E.oneHoleRegularFormPair g z Z x a (b (E.chartColumn c x))) = 0 := by
  obtain ⟨s,hs,L,test⟩ := oneHole_tested_equation M c (δ := δ / 4)
  refine ⟨s,hs,L,?_⟩
  intro l hl hL E g S n z b Z φ sm cp inside a ha
  obtain ⟨f,hf,he⟩ := ha.2
  let r := δ / 4 / (l : ℝ)
  let t := δ / 2 / (l : ℝ)
  have hr : 0 < r := div_pos (by positivity) (Nat.cast_pos.mpr (show 0 < l from hl))
  have ht : t = 2 * r := by dsimp [r,t]; ring
  have plat (q : SectorConfig n) :
      oneHoleSmoothRep z r n q * oneHoleSmoothRep z t n q = oneHoleSmoothRep z t n q := by
    rw [ht,mul_comm]
    exact oneHoleSmoothSymbol_padded_mul z hr n (0,0,q)
  have law := test l hl hL E g (oneHoleSmoothRep z t n)
    (oneHoleSmoothFirstDerivatives S n z t) (oneHoleSmoothRep_perm z t n) plat f hf φ sm cp inside
  have val : a = columnMult S (oneHoleSmoothRep z t n)
      (columnMult S (oneHoleSmoothRep z t n) f) := by
    simpa only [oneHoleSmoothMask_eq_columnMult] using he
  rw [val]
  exact law.2.2

private theorem local_lift_source {S : Lattice} {n : ℕ} (R κ : ℝ)
    {G : Phys → Rep n} (hG : Continuous G) (P : Column 3 (ColumnSpace S n)) :
    ∃ A : Column 3 (ColumnSpace S n), ∀ᵐ x ∂μ, x ∈ ball 0 R →
      A x = (κ : ℂ) • P x - columnMult S (G x) (P x) := by
  obtain ⟨B,hB⟩ := local_lift_multiplier R hG P
  refine ⟨(κ : ℂ) • P - B,?_⟩
  filter_upwards [Lp.coeFn_sub ((κ : ℂ) • P) B,Lp.coeFn_smul (κ : ℂ) P,hB] with x e s t hx
  simp only [e,Pi.sub_apply,s,Pi.smul_apply,t hx]

private theorem lift_column_gradient {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : F →L[ℂ] H) (u : Column 3 F) (du : Fin 3 → Column 3 H) (P : Column 3 H)
    (ev : ⇑P =ᵐ[μ] fun x => L (u x))
    (grad : ∀ s : ℂ, HasHilbertWeakGradient ((s • L).compLp u) (fun j => s • du j)) :
    HasHilbertWeakGradientN P (fun i => du i) := by
  have hw := grad (1 : ℂ)
  simp only [one_smul] at hw
  have same : ⇑(L.compLp u) =ᵐ[μ] ⇑P := (L.coeFn_compLp' u).trans ev.symm
  exact hasHilbertWeakGradientN_three_iff.mpr
    (ColumnChart.congr_ae hw same (fun _ => .rfl))

open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode

section TestedForm
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S₀" => Λ.supercell l hl
local notation "n₀" => spectators M l

private theorem lift_form_on_support (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S₀ E.cell.green) (c : Phys) (width shift target : ℝ)
    (Q : E.OneHoleShiftedExteriorForm g (cellPoint S₀ c) width shift)
    (a : Q.Carrier) (ha : OneHoleFormDomain (cellPoint S₀ c) target (Q.evaluation a))
    (u : Column 3 Q.Carrier) (P A : Column 3 (ColumnSpace S₀ n₀))
    (y : Phys → ColumnSpace S₀ n₀) (G : Phys → Rep n₀) {R : ℝ}
    (ev : ⇑P =ᵐ[μ] fun x => Q.evaluation (u x))
    (val : ∀ᵐ x ∂μ, x ∈ ball 0 R → P x = y x)
    (act : ∀ᵐ x ∂μ, x ∈ ball 0 R → A x =
      ((shift + oneHoleNuclearPart M l hl g (cellPoint S₀ c) 0 : ℝ) : ℂ) • P x -
        columnMult S₀ (G x) (P x))
    (clear : ∀ x ∈ ball (0 : Phys) R, ∀ p : ColumnIndex n₀,
      p ∈ oneHoleSupport (cellPoint S₀ c) target n₀ →
      oneHoleResidualIncrement E g c x p.2.2 = G x p.2.2) :
    ∀ᵐ x ∂μ, x ∈ ball 0 R →
      E.oneHoleRegularFormPair g (cellPoint S₀ c) (twoHoleSiteCharge M l hl (cellPoint S₀ c))
        x (Q.evaluation a) (y x) = inner ℂ a (u x) - inner ℂ (Q.evaluation a) (A x) := by
  filter_upwards [ev, val, act] with x e v t hx
  have localval : Q.evaluation (u x) = y x := e.symm.trans (v hx)
  rw [← localval, t hx, e]
  exact oneHole_lift_form_pair E g c x width shift Q a (u x) (G x) target ha (clear x hx)

/- Keep the conversion to the physical tensor law separate from the
choice of the common radius and cell threshold. Only the values on the
test support enter this conversion. -/
private theorem half_supported_tensor (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S₀ E.cell.green) (c : Phys) (width shift target : ℝ)
    (Q : E.OneHoleShiftedExteriorForm g (cellPoint S₀ c) width shift)
    {ρ_c Z R : ℝ} (hc : OneHoleCentre M c ρ_c Z)
    (u : Column 3 Q.Carrier) (P A : Column 3 (ColumnSpace S₀ n₀))
    (du : Fin 3 → Column 3 (ColumnSpace S₀ n₀))
    (y : Phys → ColumnSpace S₀ n₀) (G : Phys → Rep n₀)
    (weak : HasHilbertWeakGradientN P (fun i => du i))
    (ev : ⇑P =ᵐ[μ] fun x => Q.evaluation (u x))
    (val : ∀ᵐ x ∂μ, x ∈ ball 0 R → P x = y x)
    (act : ∀ᵐ x ∂μ, x ∈ ball 0 R → A x =
      ((shift + oneHoleNuclearPart M l hl g (cellPoint S₀ c) 0 : ℝ) : ℂ) • P x -
        columnMult S₀ (G x) (P x))
    (clear : ∀ x ∈ ball (0 : Phys) R, ∀ p : ColumnIndex n₀,
      p ∈ oneHoleSupport (cellPoint S₀ c) target n₀ →
      oneHoleResidualIncrement E g c x p.2.2 = G x p.2.2)
    (φ : Phys → ℝ) (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ)
    (sub : tsupport φ ⊆ ball 0 R) (a : Q.Carrier)
    (ha : OneHoleFormDomain (cellPoint S₀ c) target (Q.evaluation a))
    (test :
      let z := cellPoint S₀ c
      let Z₀ := twoHoleSiteCharge M l hl z
      (∫ x, ColumnEngine.tagCoulombTest Z₀ φ x • inner ℂ (Q.evaluation a) (y x)) +
        (∫ x, (φ x : ℂ) * E.oneHoleRegularFormPair g z Z₀ x (Q.evaluation a) (y x)) = 0) :
    inner ℝ (∫ x, φ x • u x) a +
      (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (Q.evaluation a) =
      inner ℝ (∫ x, φ x • (parentPrimaryPole Z P + A) x) (Q.evaluation a) := by
  let z := cellPoint S₀ c
  let V := E.oneHoleRegularFormPair g z (twoHoleSiteCharge M l hl z)
  have hZ : Z = twoHoleSiteCharge M l hl z := by
    rw [hc.charge_eq, centreCharge_eq_siteCharge M l hl c]
    rfl
  have split := lift_form_on_support E g c width shift target Q a ha u P A y G
    (R := R) ev val act clear
  let native : InnerProductSpace ℝ (ColumnSpace S₀ n₀) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (ColumnSpace S₀ n₀) := InnerProductSpace.complexToReal
  rw [same_real_inner native restricted (modeKinetic φ (fun i => du i)) (Q.evaluation a),
    same_real_inner native restricted (∫ x, φ x • (parentPrimaryPole Z P + A) x) (Q.evaluation a)]
  refine oneHole_tensor_of_tested (F := Q.Carrier) (H := ColumnSpace S₀ n₀)
    Z u P A du weak a (Q.evaluation a) y (fun x => V x (Q.evaluation a) (y x)) sm cp
    (val.mono fun _ h hx => h (sub hx)) (split.mono fun _ h hx => h (sub hx)) ?_
  rw [hZ]
  exact test

end TestedForm

/-- Assemble one cell once the column, the support equality and the
half-mask test use the same radius. -/
private theorem half_row_on_cell {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c : Phys) {ρ_c Z : ℝ} (hc : OneHoleCentre M c ρ_c Z) (δ R shift : ℝ)
    (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c) (δ / 4 / (l : ℝ)) shift)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (χ : ℝ → ℝ) (plateau : ∀ t, t ≤ R → χ t = 1)
    (u : Column 3 Q.Carrier) (du : Fin 3 → Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)))
    (hu : ∀ᵐ x ∂μ, Q.evaluation (u x) = (χ ‖x‖ : ℂ) •
      oneHoleSmoothMask (Λ.supercell l hl) (spectators M l) (cellPoint (Λ.supercell l hl) c)
        (δ / 4 / (l : ℝ)) (E.chartColumn c x))
    (grad : ∀ s : ℂ, HasHilbertWeakGradient ((s • Q.evaluation).compLp u) (fun j => s • du j))
    (clear : ∀ x ∈ ball (0 : Phys) R, ∀ p : ColumnIndex (spectators M l),
      p ∈ oneHoleSupport (cellPoint (Λ.supercell l hl) c) (δ / 2 / (l : ℝ)) (spectators M l) →
      oneHoleResidualIncrement E g c x p.2.2 = E.oneHoleIncrementRep η hη c x p.2.2)
    (test :
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      let Z₀ := twoHoleSiteCharge M l hl z
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ a : ColumnSpace S n, OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ)) a →
        (∫ x, ColumnEngine.tagCoulombTest Z₀ φ x • inner ℂ a (b (E.chartColumn c x))) +
          (∫ x, (φ x : ℂ) * E.oneHoleRegularFormPair g z Z₀ x a (b (E.chartColumn c x))) = 0) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let z := cellPoint S c
    let b := oneHoleSmoothMask S n z ((δ / 4) / (l : ℝ))
    let κ := shift + oneHoleNuclearPart M l hl g z 0
    let I := Q.evaluation.restrictScalars ℝ
    ∃ (u : Column 3 Q.Carrier) (du : Fin 3 → Column 3 (ColumnSpace S n))
      (A : Column 3 (ColumnSpace S n)),
      let P := I.compLpL 2 μ u
      HasHilbertWeakGradientN P (fun i => du i) ∧
      (∀ᵐ x ∂μ, x ∈ ball 0 R → P x = b (E.chartColumn c x)) ∧
      (∀ᵐ x ∂μ, x ∈ ball 0 R → A x =
        (κ : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x)) ∧
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ a : Q.Carrier, OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ))
        (Q.evaluation a) →
        inner ℝ (∫ x, φ x • u x) a +
          (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I a) =
          inner ℝ (∫ x, φ x • (parentPrimaryPole Z P + A) x) (I a) := by
  intro S n z b κ I
  let P := I.compLpL 2 μ u
  have ev : ⇑P =ᵐ[μ] fun x => Q.evaluation (u x) := I.coeFn_compLpL u
  have weak := lift_column_gradient Q.evaluation u du P ev grad
  have val : ∀ᵐ x ∂μ, x ∈ ball 0 R → P x = b (E.chartColumn c x) := by
    filter_upwards [ev, hu] with x e hx hxR
    rw [e, hx, plateau _ (mem_ball_zero_iff.mp hxR).le, Complex.ofReal_one, one_smul]
  obtain ⟨A,act⟩ := local_lift_source R κ (E.continuous_oneHoleIncrementRep η hη c) P
  refine ⟨u, du, A, weak, val, act, ?_⟩
  intro φ sm cp sub a ha
  exact half_supported_tensor E g c (δ / 4 / (l : ℝ)) shift (δ / 2 / (l : ℝ)) Q
    (R := R) hc u P A du (fun x => b (E.chartColumn c x)) (E.oneHoleIncrementRep η hη c)
    weak ev val act clear
    φ sm cp sub a ha.1
    (test φ sm cp sub (Q.evaluation a) ha)

/-- The quarter-width row admits double half-mask tests. These include both
the target exterior and the weighted auxiliary tests for the first gradient. -/
theorem oneHole_lift_physical_row_half {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (R : ℝ) (L₀ : ℕ), 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs + ρ ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (shift : ℝ)
        (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          ((δ / 4) / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let b := oneHoleSmoothMask S n z ((δ / 4) / (l : ℝ))
        let κ := shift + oneHoleNuclearPart M l hl g z 0
        let I := Q.evaluation.restrictScalars ℝ
        ∃ (u : Column 3 Q.Carrier) (du : Fin 3 → Column 3 (ColumnSpace S n))
          (A : Column 3 (ColumnSpace S n)),
          let P := I.compLpL 2 μ u
          HasHilbertWeakGradientN P (fun i => du i) ∧
          (∀ᵐ x ∂μ, x ∈ ball 0 R → P x = b (E.chartColumn c x)) ∧
          (∀ᵐ x ∂μ, x ∈ ball 0 R → A x =
            (κ : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x)) ∧
          ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
          ∀ a : Q.Carrier, OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ))
            (Q.evaluation a) →
            inner ℝ (∫ x, φ x • u x) a +
              (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I a) =
              inner ℝ (∫ x, φ x • (parentPrimaryPole Z P + A) x) (I a) := by
  -- Eliminate into the fixed conclusion without dependent matches on the row.
  refine Exists.elim (half_mask_test M c hδ) (fun r₁ tested => ?_)
  refine Exists.elim tested.2 (fun L₁ test => ?_)
  refine Exists.elim (exists_oneHole_cut_column M c (δ := δ / 4) (by positivity))
    (fun r₂ cut => ?_)
  refine Exists.elim (oneHole_lift_clear_increment_of_fit M c hc (δ := δ/2) η hη hr
    (by linarith only [hfit]) hclear) (fun L₂ clear => ?_)
  let R := min (min ρ_c (r_obs + ρ)) (min r₁ r₂)
  have hR : 0 < R := lt_min (lt_min hc.radius_pos (add_pos hr hη.radius_pos))
    (lt_min tested.1 cut.1)
  have hRc : R ≤ ρ_c := (min_le_left _ _).trans (min_le_left _ _)
  have hRo : R ≤ r_obs + ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hRt : R ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hRu : R ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine Exists.elim (cut.2 R hR hRu) (fun χ mask => ?_)
  have plateau : ∀ t, t ≤ R → χ t = 1 := mask.2.2.2.1
  refine Exists.elim mask.2.2.2.2.2 (fun L₃ col => ?_)
  refine ⟨R, max L₁ (max L₂ L₃), hR, hRc, hRo, ?_⟩
  intro l hl hL E g shift Q
  have hL₁ : L₁ ≤ l := (le_max_left _ _).trans hL
  have hL₂ : L₂ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL₃ : L₃ ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  as_aux_lemma =>
    refine Exists.elim (col l hl hL₃ E g shift Q) (fun u column => ?_)
    refine Exists.elim column (fun du data => ?_)
    exact half_row_on_cell E g c hc δ R shift Q η hη χ plateau u du data.1 data.2
      (fun x hx => clear l hl hL₂ E g x ((mem_ball_zero_iff.mp hx).trans_le hRo))
      (fun φ sm cp sub => test l hl hL₁ E g φ sm cp (sub.trans (ball_subset_ball hRt)))

end ThermalCrystals.Ground
