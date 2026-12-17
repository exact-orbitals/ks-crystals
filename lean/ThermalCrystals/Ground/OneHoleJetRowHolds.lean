import ThermalCrystals.Ground.OneHoleJetRowChart
import ThermalCrystals.Ground.OneHoleJetRowEquation
import ThermalCrystals.Ground.OneHoleJetRowColumn
import ThermalCrystals.CutoffCalculus

/-! # The one-hole physical row (row step R6)

The tested row of the one-tag chart is twice the tested equation of the smooth-masked
tagged chart column (`oneHole_tested_equation`). On the support of the test, the radial
cutoff of the cut column (`exists_oneHole_cut_column`) equals one. The scalar `κ` of the
transverse form removes the realization shift from the chart form
(`GroundCell.exists_oneHole_chart_form`), which leaves twice the regular pair.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open ColumnEngine GateKinetic PhysicalBoundary Transport

local notation "μ" => (volume : Measure Phys)

section OneTagRow

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The one-tag row from a tested equation.** Let the chart form of a one-tag chart with
embedding `√2 ev` be twice a pairing `R` plus `κ` times the ambient inner product, on an
open set containing the support of a test `φ`. Let `ev ∘ u` agree with an ambient column `y`
on that support. Then the tested row with transverse shift `κ` is twice the tested
equation of `y` against `ev a`. -/
theorem oneTag_row_of_tested (ev : V →L[ℂ] H) (inj : Function.Injective ((Real.sqrt 2 : ℂ) • ev))
    {U : Set Phys} (hU : IsOpen U) (F₀ : ConormalChartForm V U)
    (R : Phys → H → H → ℂ) (κ : ℝ)
    (hval : ∀ x ∈ U, ∀ p q, F₀.val x p q = 2 * (R x (ev p) (ev q) + (κ:ℂ) * ⟪ev p, ev q⟫_ℂ))
    (dr : V →L[ℂ] H) (Z Z' : ℝ) (hZ : Z = Z') (u : Phys → V) {φ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ U) (a : V) (w : H) (hw : ev a = w)
    (y : Phys → H) (hu : ∀ᵐ x ∂μ, x ∈ tsupport φ → ev (u x) = y x)
    (htest : (∫ x, tagCoulombTest Z' φ x • ⟪w, y x⟫_ℂ) + (∫ x, (φ x : ℂ) * R x w (y x)) = 0) :
    tagFormRow (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic Z
      (F₀.addConstant hU (angularTransverseForm
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).dy dr 0 κ)).val u φ a = 0 := by
  subst hZ hw
  have hk : (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic =
      (Real.sqrt 2 : ℂ) • ev := AngularChartDomain.oneTag_kinetic _ _
  have s2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have kin (p q : V) : ⟪((Real.sqrt 2 : ℂ) • ev) p, ((Real.sqrt 2 : ℂ) • ev) q⟫_ℂ =
      2 * ⟪ev p, ev q⟫_ℂ := by
    rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, s2]
  have off (x : Phys) (hx : x ∉ tsupport φ) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have e1 : (fun x => tagCoulombTest Z φ x •
      ⟪(AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic a,
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic (u x)⟫_ℂ) =ᵐ[μ]
      fun x => (2:ℂ) * (tagCoulombTest Z φ x • ⟪ev a, y x⟫_ℂ) := by
    filter_upwards [hu] with x hx
    rw [hk, kin]
    by_cases hs : x ∈ tsupport φ
    · rw [hx hs]
      rw [Complex.real_smul, Complex.real_smul]
      ring
    · have h0 : tagCoulombTest Z φ x = 0 := by
        simp [tagCoulombTest, AdjointCoulomb.laplacian_eq_zero_off_support hφ hs, off x hs]
      rw [h0, zero_smul, zero_smul, mul_zero]
  have e2 : (fun x => φ x • (F₀.addConstant hU (angularTransverseForm
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).dy dr 0 κ)).val x a (u x)) =ᵐ[μ]
      fun x => (2:ℂ) * ((φ x : ℂ) * R x (ev a) (y x)) := by
    filter_upwards [hu] with x hx
    by_cases hs : x ∈ tsupport φ
    · change φ x • (F₀.val x + angularTransverseForm
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic
        (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).dy dr 0 κ) a (u x) = _
      rw [add_apply, add_apply, hval x (hsupp hs), hx hs]
      simp only [angularTransverseForm, sub_apply, add_apply, smul_apply, Finset.univ_eq_empty,
        Finset.sum_empty, zero_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
        hk, Complex.ofReal_zero, smul_eq_mul, Complex.real_smul]
      rw [← hx hs]
      have k2 : ⟪(Real.sqrt 2 : ℂ) • ev a, (Real.sqrt 2 : ℂ) • ev (u x)⟫_ℂ = 2 * ⟪ev a, ev (u x)⟫_ℂ := by
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, s2]
      rw [k2]
      ring
    · rw [off x hs, zero_smul, Complex.ofReal_zero, zero_mul, mul_zero]
  unfold tagFormRow
  rw [integral_congr_ae e1, integral_congr_ae e2, integral_const_mul, integral_const_mul, ← mul_add,
    htest, mul_zero]

end OneTagRow

/-- **The one-hole physical row, with its chart form.** Each row records its mask, `gateMask`,
and the values of its chart form on the chart ball: twice the regular pair plus `κ` times the
column inner product. Nested interior steps need these values. -/
def oneHole_physical_row_strong_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (r_row shift₁ κ₀ C₁ : ℝ) (L₀ : ℕ) (χ : ℝ → ℝ),
        0 < r_row ∧ r_row ≤ ρ_c ∧ 0 ≤ shift₁ ∧ 0 ≤ κ₀ ∧ 0 ≤ C₁ ∧
        ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) ∧ HasCompactSupport (fun x : Phys => χ ‖x‖) ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r, r ≤ r_row → χ r = 1) ∧ (∀ r, 2 * r_row ≤ r → χ r = 0) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
          (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (shift : ℝ),
          shift₁ ≤ shift →
          ∀ (Q : E.OneHoleShiftedExteriorForm g (Transport.cellPoint (Λ.supercell l hl) c)
              (δ / (l : ℝ)) shift)
            (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let receiver := Transport.cellPoint S c
            let G := AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj
            ∃ (κ : ℝ) (u : Lp Q.Carrier 2 μ) (du : Fin 3 → Lp (ColumnSpace S n) 2 μ),
              0 ≤ κ ∧ κ ≤ shift + κ₀ ∧
              (∀ᵐ x ∂μ, Q.evaluation (u x) =
                (χ ‖x‖ : ℂ) • oneHoleSmoothMask S n receiver (δ / (l : ℝ)) (E.chartColumn c x)) ∧
              HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j) ∧
              ∀ (gate : Rep n) (d : FirstDerivatives S gate),
                (sym : ∀ (π : Equiv.Perm (Fin n)) q, gate (q ∘ π) = gate q) →
                (∀ q, oneHoleSmoothRep receiver (δ / (l : ℝ)) n q * gate q = gate q) →
                ∃ R : OneTagPhysicalRow G k (isOpen_ball (x := (0 : Phys)) (ε := r_row))
                    Z κ 0 C₁ 0 u,
                  (∀ v, R.J.value v = columnMult S gate v) ∧
                  (∀ f, ∑ i, ‖R.A.derivative i f‖ ^ 2 =
                    2 * ∑ i, ∑ j, ‖columnMult S (d.d i j) (Q.evaluation f)‖ ^ 2) ∧
                  R.J = gateMask Q inj d sym ∧
                  ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, R.F₀.val x p q =
                    2 * (E.oneHoleRegularFormPair g receiver (twoHoleSiteCharge M l hl receiver) x
                        (Q.evaluation p) (Q.evaluation q) +
                      (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)

set_option maxHeartbeats 400000 in
/-- **The one-hole physical row holds, with its chart form.** -/
theorem oneHole_physical_row_strong_holds : oneHole_physical_row_strong_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨a, ha, C, hC, B, hB, L₁, D⟩ := GroundCell.exists_oneHole_form_pair_derivatives M c hδ
  choose K hK DK using D
  obtain ⟨ρ, hρ, L₂, TE⟩ := oneHole_tested_equation M c (δ := δ)
  obtain ⟨R₀, hR₀, CC⟩ := exists_oneHole_cut_column M c hδ
  have hK1 : 0 < 2 * K 1 + 1 := by have := hK 1; linarith
  set r := min (min a ρ_c) (min ρ (min R₀ (1 / (2 * K 1 + 1)))) with hr_def
  have hr : 0 < r := lt_min (lt_min ha hc.radius_pos) (lt_min hρ (lt_min hR₀ (by positivity)))
  have hra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hrc : r ≤ ρ_c := (min_le_left _ _).trans (min_le_right _ _)
  have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hrR : r ≤ R₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : K 1 * r ≤ 1/2 := by
    have h1 : r ≤ 1 / (2 * K 1 + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : K 1 * r ≤ K 1 * (1 / (2 * K 1 + 1)) := mul_le_mul_of_nonneg_left h1 (hK 1)
    have h3 : K 1 * (1 / (2 * K 1 + 1)) ≤ 1/2 := by
      rw [mul_one_div, div_le_iff₀ hK1]
      linarith
    linarith
  obtain ⟨χ, hχs, hχc, hχb, hχ1, hχ0, L₃, CL⟩ := CC r hr hrR
  refine ⟨r, C + B, B, 2*(∑ j ∈ Finset.range (k+1), K j) + 2*K 0, max L₁ (max L₂ L₃), χ, hr, hrc,
    by positivity, hB, add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hK j))
      (mul_nonneg (by norm_num) (hK 0)), hχs, hχc, hχb, hχ1, hχ0, ?_⟩
  intro l hl hL E g shift hshift Q inj S n receiver G
  have hL1 : L₁ ≤ l := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL3 : L₃ ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have h0 : ‖(0 : Phys)‖ ≤ a := by simpa using ha.le
  obtain ⟨hN, hcoer⟩ := (DK 0 l hl hL1 E g).1 0 h0
  set N₀ := oneHoleNuclearPart M l hl g receiver 0 with hN₀
  have hNle := abs_le.mp hN
  obtain ⟨u, du, hu, hgrad⟩ := CL l hl hL3 E g shift Q
  refine ⟨shift + N₀, u, fun j => (Real.sqrt 2 : ℂ) • du j, by linarith, by linarith, hu, ?_, ?_⟩
  · rw [show G.kinetic = (Real.sqrt 2 : ℂ) • Q.evaluation from AngularChartDomain.oneTag_kinetic _ _]
    exact ColumnChart.congr_ae (hgrad (Real.sqrt 2 : ℂ))
      (Filter.EventuallyEq.refl _ _) (fun j => (Lp.coeFn_smul _ _).symm)
  intro gate d sym plat
  have jet : ∀ u v, OneHoleFormDomain receiver (δ / (l:ℝ)) u →
      OneHoleFormDomain receiver (δ / (l:ℝ)) v → ∀ x : Phys, ‖x‖ ≤ a →
      ContDiffAt ℝ ∞ (fun y => E.oneHoleShiftedFormPair g receiver C y u v) x ∧ ∀ j,
      ‖iteratedFDeriv ℝ j (fun y => E.oneHoleShiftedFormPair g receiver C y u v) x‖ ≤
        K j * (Real.sqrt (E.oneHoleRegularForm g receiver (twoHoleSiteCharge M l hl receiver) 0 u +
            C*‖u‖^2) *
          Real.sqrt (E.oneHoleRegularForm g receiver (twoHoleSiteCharge M l hl receiver) 0 v +
            C*‖v‖^2)) :=
    fun u v hu hv x hx => ⟨((DK 0 l hl hL1 E g).2 u v hu hv x hx).1,
      fun j => ((DK j l hl hL1 E g).2 u v hu hv x hx).2⟩
  have hCκ : C ≤ shift + N₀ := by linarith
  obtain ⟨A, F₀, same, cost, dersum, val⟩ := E.exists_oneHole_chart_form g Q inj d sym K hK hr hra
    hrK hCκ hcoer jet k
  let J := gateMask Q inj d sym
  refine ⟨{ J := J
            vel := J.oneTagVelocity
            m := spectators M l * 3
            A := A
            F₀ := F₀
            same := same
            cost := cost
            row := ?_ }, gateMask_value Q inj d sym, dersum, rfl, val⟩
  intro φ hφ hφc hsupp f
  have hdom : OneHoleFormDomain receiver (δ / (l:ℝ)) (Q.evaluation f) :=
    GroundCell.OneHoleShiftedExteriorForm.evaluation_mem Q f
  have hsuppρ : tsupport φ ⊆ ball 0 ρ := hsupp.trans (ball_subset_ball hrρ)
  obtain ⟨-, -, eq⟩ := TE l hl hL2 E g gate d sym plat (Q.evaluation f) hdom φ hφ hφc hsuppρ
  have hw : Q.evaluation (J.full (J.full f)) =
      columnMult S gate (columnMult S gate (Q.evaluation f)) := by
    change Q.evaluation (J.form (J.form f)) = _
    rw [gateMask_form, gateMask_form]
  have hZ : Z = twoHoleSiteCharge M l hl receiver := by
    rw [hc.charge_eq, centreCharge_eq_siteCharge M l hl c]
    rfl
  have hcol : ∀ᵐ x ∂μ, x ∈ tsupport φ → Q.evaluation (u x) =
      oneHoleSmoothMask S n receiver (δ / (l:ℝ)) (E.chartColumn c x) := by
    filter_upwards [hu] with x hx hs
    have hxr : ‖x‖ ≤ r := (mem_ball_zero_iff.mp (hsupp hs)).le
    rw [hx, hχ1 _ hxr, Complex.ofReal_one, one_smul]
  exact oneTag_row_of_tested Q.evaluation inj isOpen_ball F₀
    (fun x v w => E.oneHoleRegularFormPair g receiver (twoHoleSiteCharge M l hl receiver) x v w)
    (shift + N₀) val _ Z _ hZ u hφ hsupp _ _ hw _ hcol eq

end ThermalCrystals.Ground
