import ThermalCrystals.Ground.GenericMultiplierPhysicalBudget

/-! # Field moments across systems with different configuration spaces -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
open private measurable_factorBudget from ThermalCrystals.Ground.GenericMultiplierPhysicalBudget

/-- The common law of the field and count reduces the field bootstrap for changing
particle numbers to the same two real observables. The resulting constants are
uniform over the original family, including its different configuration spaces. -/
theorem multiplierMoments_of_physical_steps {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, ℕ → Measure (Ω i)) (F S : ∀ i, Ω i → ℝ)
    (hF : ∀ i, Measurable (F i)) (hS : ∀ i, Measurable (S i)) (hs : ∀ i w, 1 ≤ S i w)
    (depth : ℕ) (count : ∀ b j, j ≤ depth → ∃ C : ℝ≥0, ∀ i,
      (∫⁻ w, ENNReal.ofReal (S i w)^b ∂μ i j) ≤ C)
    (pair : ∃ C : ℝ≥0, ∀ i j, j < depth → ∀ t : FieldTest,
      t.pair (F i) (S i) (μ i j) ≤ C*t.budget (F i) (S i) (μ i (j+1))) :
    ∀ n b j, j+n ≤ depth → ∃ C : ℝ≥0, ∀ i,
      (∫⁻ w, multiplierDensity (F i) (S i) n b w ∂μ i j) ≤ C := by
  let p i (w : Ω i) := (F i w,S i w)
  let ν i j := (μ i j).map (p i)
  let f (_ : ι) (z : ℝ × ℝ) := z.1
  let s (_ : ι) (z : ℝ × ℝ) := max 1 z.2
  have pr i : Measurable (p i) := (hF i).prodMk (hS i)
  have mf i : Measurable (f i) := measurable_fst
  have ms i : Measurable (s i) := measurable_const.max measurable_snd
  have val i w : s i (p i w) = S i w := max_eq_right (hs i w)
  have transport i j (h : ℝ × ℝ → ℝ≥0∞) (mh : Measurable h) :
      ∫⁻ z, h z ∂ν i j = ∫⁻ w, h (p i w) ∂μ i j := lintegral_map mh (pr i)
  have c₀ b j (hj : j ≤ depth) : ∃ C : ℝ≥0, ∀ i, (∫⁻ z, ENNReal.ofReal (s i z)^b ∂ν i j) ≤ C := by
    obtain ⟨C,cap⟩ := count b j hj
    refine ⟨C,fun i => ?_⟩
    rw [transport i j _ ((ms i).ennreal_ofReal.pow_const b)]
    simpa only [val] using cap i
  obtain ⟨D,step⟩ := pair
  have bounded : BoundedFieldPairing ν f s depth := by
    refine ⟨D,?_⟩
    intro i j hj a b ha ca hb cb
    let t : FieldTest := ⟨a,b,ha,ca,hb,cb⟩
    change t.pair (f i) (s i) (ν i j) ≤ D*t.budget (f i) (s i) (ν i (j+1))
    let p₀ (z : ℝ × ℝ) := ENNReal.ofReal (((f i z)^2)/fieldBracket (f i z))*
      ENNReal.ofReal ((t.p (Real.log (fieldBracket (f i z))))^2)*ENNReal.ofReal ((t.q (Real.log (s i z)))^2)
    let b₀ (z : ℝ × ℝ) := ENNReal.ofReal (s i z)*factorBudget t.p (Real.log (fieldBracket (f i z)))*
      factorBudget t.q (Real.log (s i z))
    have smoothP := t.p_smooth.continuous.measurable
    have smoothQ := t.q_smooth.continuous.measurable
    have m₁ : Measurable p₀ := by unfold p₀ fieldBracket f s; fun_prop
    have m₂ : Measurable b₀ := by
      have fp := measurable_factorBudget t.p_smooth
      have fq := measurable_factorBudget t.q_smooth
      unfold b₀ fieldBracket f s
      fun_prop
    change (∫⁻ z, p₀ z ∂ν i j) ≤ D*∫⁻ z, b₀ z ∂ν i (j+1)
    rw [transport _ _ _ m₁, transport _ _ _ m₂]
    simp only [p₀,b₀,val]
    exact step i j hj t
  intro n b j hj
  obtain ⟨C,cap⟩ := multiplierMoments_of_boundedFieldPairing ν f s mf ms (fun _ _ => le_max_left ..)
    depth c₀ bounded n b j hj
  refine ⟨C,fun i => ?_⟩
  have h := cap i
  have md : Measurable (multiplierDensity (f i) (s i) n b) := by unfold multiplierDensity fieldBracket f s; fun_prop
  rw [transport i j _ md] at h
  simpa only [multiplierDensity,val] using h

end ThermalCrystals.Ground.ColumnEngine
