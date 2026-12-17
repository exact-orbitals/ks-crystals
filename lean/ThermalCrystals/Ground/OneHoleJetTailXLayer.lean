import ThermalCrystals.Ground.OneHoleJetTailWeightedTower
import ThermalCrystals.Ground.OneHoleJetTailColumns
import ThermalCrystals.Ground.OneHoleTailRadialPads
import ThermalCrystals.Ground.TwoHoleTailAssemblyXLayerOrders

/-! # The one-hole x-layer pad bounds (J3)

`oneHole_xword_pad_bounds_of_data` instantiates the x-layer assembly `xword_pad_assembly_orders`
at `n = 0` on the weighted one-tag tower of `oneHole_weighted_tower_of_data`. The data are:
* columns: the tower's conormal graph family (`ConormalGraphFamily.toColumns`);
* pad `j`: the mask and chart form of the tower's physical row `R j`, the row's chart form
  restricted to the energy ball `ball 0 ρE` and the radial pad cutoff `γ j` of
  `exists_oneHoleTail_radial_pads` at the uniform energy radius;
* dominations: the tower's value and IMS dominations, with constant `max Kd 1` for the
  tower's IMS constant `Kd`;
* cap: the tower's root payment.

For every word length `j₀`, stage bound `m₀` and pad parameter `N`, the result bounds the
section energy of every x-index `(w, st)` with `w.length ≤ j₀`, `st.slot ≤ m₀ + 2` at every
pad `j` with `j + 2·rank ≤ 2(N + 1)` by `padBound K Cm rank`. The constants, the radii and the
pad cutoffs are fixed before the cell size and the ground mixture.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

local notation "μ" => (volume : Measure Phys)

open ColumnEngine GateKinetic SpectatorSymbol

/-- If a nested family of cutoffs with values in `[0, 1]` has its first member equal to one
at `r`, every member is one at `r`. -/
theorem oneHoleJet_nested_cutoffs_eq_one {γ : ℕ → ℝ → ℝ} (hb : ∀ j r, 0 ≤ γ j r ∧ γ j r ≤ 1)
    (hn : ∀ j r, |γ j r| ≤ γ (j+1) r) {r : ℝ} (h0 : γ 0 r = 1) : ∀ j, γ j r = 1 := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have h := hn j r
    rw [ih, abs_one] at h
    exact le_antisymm (hb (j+1) r).2 h

/-- **The pad cutoffs of the one-hole x-layer.** For a row radius `r_row`, a word length `j₀`
and a pad parameter `N`, the radial pads of `exists_oneHoleTail_radial_pads` at the energy
radius `ρE₀ = r_row / (j₀ + 2)` (capped at one): the cutoffs are one near the origin, vanish
beyond their radii, and the radii of the first `2N + 6` pads are below `ρE₀` and one. -/
theorem oneHole_xlayer_radial_pads {r_row : ℝ} (hr : 0 < r_row) (j₀ N : ℕ) :
    ∃ (r₀ c₀ : ℝ) (γ : ℕ → ℝ → ℝ) (rad : ℕ → ℝ),
      0 < r₀ ∧ 0 ≤ c₀ ∧ 0 < r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) ∧
      r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) ≤ r_row ∧
      (∀ j, 0 ≤ rad j) ∧ (∀ j ≤ 2 * N + 5, rad j < r_row / (((j₀ + 1 : ℕ) : ℝ) + 1)) ∧
      (∀ j ≤ 2 * N + 5, rad j ≤ 1) ∧
      (∀ j, ContDiff ℝ ∞ (fun x : Phys => γ j ‖x‖)) ∧
      (∀ j, HasCompactSupport (fun x : Phys => γ j ‖x‖)) ∧
      (∀ j, ∀ r > rad j, γ j r = 0) ∧ (∀ j, ∀ r > 0, DifferentiableAt ℝ (γ j) r) ∧
      (∀ j, Measurable (γ j)) ∧ (∀ j r, 0 ≤ γ j r ∧ γ j r ≤ 1) ∧
      (∀ j r, |γ j r| ≤ γ (j+1) r) ∧
      (∀ j ≤ 2 * N + 4, ∀ x i, |fderiv ℝ (fun y : Phys => γ j ‖y‖) x
        (EuclideanSpace.single i 1)| ≤ c₀ * γ (j+1) ‖x‖) ∧
      (∀ j r, r ≤ r₀ → γ j r = 1) ∧
      (∀ j ≤ 2 * N + 5, ∀ r, r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) ≤ r → γ j r = 0) := by
  have hden : (0 : ℝ) < ((j₀ + 1 : ℕ) : ℝ) + 1 := by positivity
  have hρ : 0 < r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) := div_pos hr hden
  have hρr : r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) ≤ r_row := div_le_self hr.le (by
    have : (0 : ℝ) ≤ ((j₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith)
  obtain ⟨r₀, χ', γ, rad, c₀, hr₀, -, hc₀, -, -, -, hχ'1, -, hγ0, hrad0, hradt, γs, γc, γv, γd,
    γm, γb, γn, γcut⟩ := exists_oneHoleTail_radial_pads (t := min (r_row / (((j₀ + 1 : ℕ) : ℝ) + 1)) 1)
      (lt_min hρ one_pos) (2 * N + 4)
  have radlt : ∀ j ≤ 2 * N + 5, rad j < r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) := fun j hj =>
    (hradt j (by omega)).trans_le (min_le_left _ _)
  refine ⟨r₀, c₀, γ, rad, hr₀, hc₀, hρ, hρr, hrad0, radlt,
    fun j hj => ((hradt j (by omega)).trans_le (min_le_right _ _)).le, γs, γc, γv, γd, γm, γb, γn,
    γcut, fun j r hr' => oneHoleJet_nested_cutoffs_eq_one γb γn (by rw [hγ0]; simp [hχ'1 r hr']) j,
    fun j hj r hr' => γv j r ((radlt j hj).trans_le hr')⟩

open PhysicalBoundary Transport in
/-- The x-word pad bounds for given observation data with weighted chart moments through
`A`. -/
theorem oneHole_xword_pad_bounds_of_data
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ) (hc : OneHoleCentre M c ρ_c Z)
    (hδ : 0 < δ) (A : ℕ) {r_obs ρ : ℝ} {η : NeutralSmear} (hη : GreenSmear ρ η.profile)
    (mom : oneHoleChartMoments M c δ r_obs η A) :
      ∀ (a b : ℕ), a ≤ A → ∀ (j₀ m₀ N : ℕ) {ε : ℝ}, 0 < ε → ε < 1/4 →
      ∃ (r_row shift κ₀ C₁ K Cm r₀ : ℝ) (L₀ : ℕ) (χ : ℝ → ℝ) (γ : ℕ → ℝ → ℝ),
        0 < r_row ∧ r_row ≤ ρ_c ∧ 0 ≤ shift ∧ 0 ≤ κ₀ ∧ 0 ≤ C₁ ∧ 0 ≤ K ∧ 0 ≤ Cm ∧
        ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) ∧ HasCompactSupport (fun x : Phys => χ ‖x‖) ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r, r ≤ r_row → χ r = 1) ∧ (∀ r, 2 * r_row ≤ r → χ r = 0) ∧
        0 < r₀ ∧ (∀ j r, 0 ≤ γ j r ∧ γ j r ≤ 1) ∧ (∀ j r, r ≤ r₀ → γ j r = 1) ∧
        (∀ j ≤ 2 * N + 5, ∀ r, r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) ≤ r → γ j r = 0) ∧
        (∀ j, ContDiff ℝ ∞ (fun x : Phys => γ j ‖x‖)) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
          ∃ (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
            (Q : E.OneHoleShiftedExteriorForm g (Transport.cellPoint (Λ.supercell l hl) c)
              (δ / (l : ℝ)) shift)
            (inj : Function.Injective ((Real.sqrt 2 : ℂ) • Q.evaluation)),
          ∃ (κ : ℝ) (u : Lp Q.Carrier 2 μ)
            (du : Fin 3 → Lp (ColumnSpace (Λ.supercell l hl) (spectators M l)) 2 μ),
            0 ≤ κ ∧ κ ≤ shift + κ₀ ∧
            (∀ᵐ x ∂μ, Q.evaluation (u x) = (χ ‖x‖ : ℂ) • oneHoleSmoothMask (Λ.supercell l hl)
              (spectators M l) (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ))
              (E.chartColumn c x)) ∧
            HasHilbertWeakGradient
              ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp u)
              (fun j => du j) ∧
            ∃ (C : ConormalGraphFamily
                (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic (j₀ + 1))
              (R : ℕ → OneTagPhysicalRow
                (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
                (m₀ + 2 + j₀) (isOpen_ball (x := (0 : Phys)) (ε := r_row)) Z κ 0 C₁ 0 u),
              (∀ W : Rep (spectators M l), ∀ᵐ x ∂μ,
                ‖columnMult (Λ.supercell l hl) W (Q.evaluation ((C.level []).val.fst x))‖ ≤
                  ‖columnMult (Λ.supercell l hl) W (Q.evaluation (u x))‖) ∧
              (∀ j, ∀ᵐ x ∂μ, ‖x‖ < r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) →
                (R j).J.value (Q.evaluation ((C.level []).val.fst x)) =
                  (R j).J.value (Q.evaluation (u x))) ∧
              (∀ j, (R j).J = gateMask Q inj
                ((oneHoleSmoothFirstDerivatives (Λ.supercell l hl) (spectators M l)
                  (Transport.cellPoint (Λ.supercell l hl) c)
                  (2 ^ (j₀ + 1 + 2 + (2 * N + 5 - j)) * (δ / (l : ℝ)))).mul
                  (first (E.oneHoleWeightFn_smooth η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2))))
                (rep_mul_perm (oneHoleSmoothRep_perm (Transport.cellPoint (Λ.supercell l hl) c)
                  (2 ^ (j₀ + 1 + 2 + (2 * N + 5 - j)) * (δ / (l : ℝ))) _)
                  (E.oneHoleWeightRep_perm η hη c r_obs a ((b : ℝ) + (j : ℝ) / 2)))) ∧
              (∀ j, ∀ x ∈ ball (0 : Phys) r_row, ∀ p q, (R j).F₀.val x p q =
                  2 * (E.oneHoleRegularFormPair g (Transport.cellPoint (Λ.supercell l hl) c)
                      (twoHoleSiteCharge M l hl (Transport.cellPoint (Λ.supercell l hl) c)) x
                      (Q.evaluation p) (Q.evaluation q) +
                    (κ : ℂ) * ⟪Q.evaluation p, Q.evaluation q⟫_ℂ)) ∧
              ∀ {δa : ℝ}, 0 < δa → δa ≤ 1 →
              ∀ (w : List ConormalGenerator) (st : ConormalStage) (j : ℕ), w.length ≤ j₀ →
                st.slot ≤ m₀ + 2 → j + 2 * (ConormalIndex.mk w [] st).rank m₀ ≤ 2 * (N + 1) →
                (secEnergySet (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).fibre
                  st.lemK (st.lemA ε) δa
                  ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp
                    (C.level w).val.fst) (R j).J.value (γ j)
                  (ConormalChartColumns.slotForm (R j).J st.lemK (st.lemA ε) δa (γ j)
                    (C.level w).val.fst)).Nonempty ∧
                secEnergy (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).fibre
                  st.lemK (st.lemA ε) δa
                  ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp
                    (C.level w).val.fst) (R j).J.value (γ j)
                  (ConormalChartColumns.slotForm (R j).J st.lemK (st.lemA ε) δa (γ j)
                    (C.level w).val.fst) ≤ padBound K Cm ((ConormalIndex.mk w [] st).rank m₀) := by
  intro a b ha j₀ m₀ N ε hε he
  have TW := oneHole_weighted_tower_of_data M c ρ_c Z δ hc hδ A hη mom
  have T := TW a b ha (m₀ + 2 + j₀) (j₀ + 1) (2 * N + 5)
  obtain ⟨r_row, shift, κ₀, C₁, Kd, Cm, L₀, χ, hr_row, hrρ, hshift, hκ₀, hC₁, hKd, hCm,
    χs, χc, χb, χ1, χ0, tower⟩ := T
  have PD := oneHole_xlayer_radial_pads hr_row j₀ N
  obtain ⟨r₀, c₀, γ, rad, hr₀, hc₀, hρE₀, hρE₀r, hrad0, radlt, radle1, γs, γc, γv, γd, γm, γb, γn,
    γcut, γone, γzero⟩ := PD
  have hB1 : 1 ≤ max Kd 1 := le_max_right _ _
  have hBK : Kd ≤ max Kd 1 := le_max_left _ _
  have hB : 0 ≤ max Kd 1 := zero_le_one.trans hB1
  have AS := xword_pad_assembly_orders 0 j₀ m₀ N (m₀ + 2 + j₀) (ε := ε) (Zmax := Z) (ζmax := 0)
    (κmax := shift + κ₀) (σmax := 0) (C₁' := C₁) (C₂' := 0) (Rb := r_row) (B := max Kd 1) (c := c₀)
    hε he hc.charge_nonneg le_rfl (by positivity) le_rfl hC₁ le_rfl le_rfl hB hc₀ hr_row.le
  obtain ⟨K, hK, asm⟩ := AS
  refine ⟨r_row, shift, κ₀, C₁, K, Cm, r₀, L₀, χ, γ, hr_row, hrρ, hshift, hκ₀, hC₁, hK, hCm,
    χs, χc, χb, χ1, χ0, hr₀, γb, γone, γzero, γs, ?_⟩
  intro l hl hL E
  have TE := tower l hl hL E
  obtain ⟨g, Q, inj, κ, u, du, hκ, hκb, hEval, weak, ρE, C, R, hρE, hρEr, hρEN, colDom, rootEq, hJ,
    hF, hrow, hdom, hpay⟩ := TE
  have hρEeq : ρE = r_row / (((j₀ + 1 : ℕ) : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast hρEN
  have radρ : ∀ j ≤ 2 * N + 5, rad j < ρE := fun j hj => hρEeq ▸ radlt j hj
  refine ⟨g, Q, inj, κ, u, du, hκ, hκb, hEval, weak, C, R, colDom,
    fun j => (rootEq j).mono fun x hx hlt => hx (by rw [hρEeq]; exact hlt), hJ, hF, ?_⟩
  intro δa hδa hδa1
  have hsub : ball (0 : Phys) ρE ⊆ ball (0 : Phys) r_row := ball_subset_ball hρEr
  let P : XPadDataOrders (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj)
      C.toColumns (m₀ + 2 + j₀) (2 * N + 4) Z 0 (shift + κ₀) 0 C₁ 0 r_row (max Kd 1) c₀ :=
    { Z := Z
      ζ := 0
      κ := κ
      hZ := ⟨hc.charge_nonneg, le_rfl⟩
      hζ := ⟨le_rfl, le_rfl⟩
      hκ := ⟨hκ, hκb⟩
      norming := fun f => by simp [AngularChartDomain.oneTag]
      J := fun j => (R j).J
      vel := fun j => (R j).vel
      U := fun _ => ball (0 : Phys) ρE
      O := fun _ => ball (0 : Phys) ρE
      V := fun _ => ball (0 : Phys) r_row
      radius := rad
      χ := γ
      m₂ := fun j => (R j).m
      σ₂ := fun _ => 0
      A₂ := fun j => (R j).A
      F₀ := fun j => (R j).F₀.restrict hsub
      openU := fun _ => isOpen_ball
      geom := fun j hj => ⟨isOpen_ball, convex_ball _ _, subset_rfl, hsub,
        fun x hx => ((mem_ball_zero_iff.mp hx).le).trans hρEr, hrad0 j,
        ((radρ j (by omega)).le).trans hρEr, closedBall_subset_ball (radρ j (by omega))⟩
      σ_le := fun _ _ => ⟨le_rfl, le_rfl⟩
      same := fun j _ x hx => (R j).same x (hsub hx)
      smooth := fun j _ => γs j
      compact := fun j _ => γc j
      vanish := fun j _ => γv j
      diff := fun j _ => γd j
      meas := fun j _ => γm j
      nonneg := fun j _ r => (γb j r).1
      supp := fun j hj r hr' => by
        by_contra hgt
        exact hr' (γv j r ((radle1 j (by omega)).trans_lt (lt_of_not_ge hgt)))
      nest := fun j _ => γn j
      cut_der := fun j hj => γcut j hj
      dom_form := fun j hj f => ((hdom j (by omega)).2 f).trans
        (mul_le_mul_of_nonneg_right hBK (sq_nonneg _))
      dom_der := fun j _ i => i.elim0
      dom_val := fun j hj h => ((hdom j (by omega)).1 h).trans
        (le_mul_of_one_le_left (sq_nonneg _) hB1)
      row := fun j _ => hrow j }
  have cap : ∀ j ≤ 2 * N + 3, Pays (fun r => P.χ (j+1) r * angularWeight 0 δa r) (P.J (j+1)).value
      (angularTail 0 ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj).kinetic.compLp
        (C.toColumns.column []))) Cm := by
    intro j hj
    have hw : ∀ r, |P.χ (j+1) r * angularWeight 0 δa r| ≤ 1 := fun r => by
      rw [angularWeight_zero, mul_one, abs_of_nonneg (γb (j+1) r).1]
      exact (γb (j+1) r).2
    exact hpay (j+1) (by omega) _ hw
  exact fun w st j hw hst hj =>
    asm (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • Q.evaluation) inj) C.toColumns
      (by omega) P hδa hδa1 Cm hCm cap w st j hw hst hj

end ThermalCrystals.Ground
