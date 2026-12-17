import ThermalCrystals.Ground.G1RungTwoWindowEnvelopeStatements

/-! # Dominate each continuous window by two mesh neighbours -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

private theorem g1_countable_cost_envelope {A : ℝ} (hA : 0 ≤ A)
    (cost : ℕ → Phys → ℝ≥0∞) (hm : ∀ n, Measurable (cost n))
    (hcost : (∑' n, ∫⁻ y, cost n y) ≤ ENNReal.ofReal A) :
    ∃ B : Phys → ℝ, Measurable B ∧ (∀ y, 0 ≤ B y) ∧ Integrable (fun y => B y ^ 2) ∧
      (∫ y, B y ^ 2) ≤ A ∧ (∀ᵐ y : Phys, ∀ n, cost n y ≤ ENNReal.ofReal (B y ^ 2)) := by
  let S (y : Phys) := ∑' n, cost n y
  let B (y : Phys) := Real.sqrt (S y).toReal
  have hS : Measurable S := Measurable.tsum hm
  have hBs : Measurable B := Real.continuous_sqrt.measurable.comp hS.ennreal_toReal
  have hi : (∫⁻ y, S y) ≤ ENNReal.ofReal A := by
    unfold S
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    exact hcost
  have hfin : (∫⁻ y, S y) ≠ ⊤ := (hi.trans_lt ENNReal.ofReal_lt_top).ne
  have he : (fun y => ENNReal.ofReal (B y ^ 2)) =ᵐ[volume] S := by
    filter_upwards [ae_lt_top' hS.aemeasurable hfin] with y hy
    exact (congrArg ENNReal.ofReal (Real.sq_sqrt (x := (S y).toReal) ENNReal.toReal_nonneg)).trans
      (ENNReal.ofReal_toReal hy.ne)
  have hni : 0 ≤ᵐ[volume] (fun y => B y ^ 2) := .of_forall fun _ => sq_nonneg _
  have hmi : AEStronglyMeasurable (fun y : Phys => B y ^ 2) volume :=
    (hBs.pow_const 2).aestronglyMeasurable
  have hB : Integrable (fun y => B y ^ 2) := (lintegral_ofReal_ne_top_iff_integrable hmi hni).mp
    ((lintegral_congr_ae he).trans_ne hfin)
  refine ⟨B,hBs,fun _ => Real.sqrt_nonneg _,hB,?_,?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hni hmi, lintegral_congr_ae he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq (ENNReal.toReal_ofReal hA)
  · exact he.mono fun y hy n => (ENNReal.le_tsum (f := fun k => cost k y) n).trans_eq hy.symm

private theorem g1_halfWindow_mesh (L s : ℝ) (hs : s ≤ L) :
    ∃ n : ℕ, s ≤ g1HalfWindowTop L n ∧ g1HalfWindowTop L (n+1) ≤ s ∧
      Icc (s - Real.log 2) s ⊆ g1HalfWindow L n ∪ g1HalfWindow L (n+1) := by
  let logTwo := Real.log 2
  have hlogTwo : 0 < logTwo := Real.log_pos (by norm_num)
  let n := ⌊(L-s)/logTwo⌋₊
  have h₁ : (n : ℝ) * logTwo ≤ L-s :=
    (le_div_iff₀ hlogTwo).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hs) hlogTwo.le))
  have h₂ : L-s < ((n : ℝ) + 1) * logTwo :=
    (div_lt_iff₀ hlogTwo).mp (Nat.lt_floor_add_one ((L-s)/logTwo))
  have hu : s ≤ g1HalfWindowTop L n := by
    change s ≤ L - n*logTwo
    linarith
  have hl : g1HalfWindowTop L (n+1) ≤ s := by
    change L - ((n+1 : ℕ) : ℝ)*logTwo ≤ s
    push_cast
    linarith
  have htail : g1HalfWindowTop L (n+1+1) ≤ s - logTwo := by
    change L - ((n+1+1 : ℕ) : ℝ)*logTwo ≤ s-logTwo
    push_cast
    linarith
  refine ⟨n, hu, hl, fun x hx => ?_⟩
  by_cases h : g1HalfWindowTop L (n+1) ≤ x
  · exact Or.inl ⟨h, hx.2.trans hu⟩
  · exact Or.inr ⟨htail.trans hx.1, le_of_not_ge h⟩

theorem g1_rungTwo_window_envelope_holds : g1_rungTwo_window_envelope_statement := by
  intro I L ε A hε hA f cost hm hcost hwindow
  obtain ⟨B,hBm,hB₀,hBi,hBn,hb⟩ := g1_countable_cost_envelope hA cost hm hcost
  let D := 2 * Real.exp (2*ε*Real.log 2)
  let G (y : Phys) := Real.sqrt D * B y
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG (y : Phys) : G y ^ 2 = D * B y ^ 2 := by
    change (Real.sqrt D * B y) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt hD]
  have hGi : Integrable (fun y => G y ^ 2) := by
    simpa only [hG] using hBi.const_mul D
  refine ⟨G,measurable_const.mul hBm,fun y => mul_nonneg (Real.sqrt_nonneg _) (hB₀ y),hGi,?_,?_⟩
  · simp only [hG, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hBn hD
  · filter_upwards [hb,hwindow] with y hy hywin
    intro i s hs
    obtain ⟨n,hn,_hn',hc⟩ := g1_halfWindow_mesh L s hs
    let Q := Real.exp (-2*ε*(s-Real.log 2))
    have hQ : 0 ≤ Q := Real.exp_nonneg _
    have hlow : s - Real.log 2 ≤ g1HalfWindowTop L (n+1) := by
      change s - Real.log 2 ≤ L - ((n+1 : ℕ) : ℝ) * Real.log 2
      push_cast
      change s ≤ L - n * Real.log 2 at hn
      linarith
    have e (m : ℕ) (hm' : s - Real.log 2 ≤ g1HalfWindowTop L m) :
        (∫⁻ x in g1HalfWindow L m, f i x y) ≤ ENNReal.ofReal (Q * B y ^ 2) := by
      refine (hywin m i).trans ((mul_le_mul_right (hy m) _).trans ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm' (by linarith))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ ∫⁻ x in g1HalfWindow L n ∪ g1HalfWindow L (n+1), f i x y := lintegral_mono_set hc
      _ ≤ (∫⁻ x in g1HalfWindow L n, f i x y) + (∫⁻ x in g1HalfWindow L (n+1), f i x y) :=
        lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (Q * B y ^ 2) + ENNReal.ofReal (Q * B y ^ 2) :=
        add_le_add (e n (by linarith)) (e (n+1) hlow)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_pow, hG]
        congr 1
        have hQeq : Q = Real.exp (2 * ε * Real.log 2) * (Real.exp (-ε*s))^2 := by
          dsimp [Q]
          rw [pow_two, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [hQeq]
        dsimp [D]
        ring

end ThermalCrystals.Ground
