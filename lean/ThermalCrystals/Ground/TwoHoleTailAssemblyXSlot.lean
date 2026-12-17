import ThermalCrystals.Ground.TwoHoleTailAssemblyXStep
import ThermalCrystals.Ground.TwoHoleTailAssemblyXPays
import ThermalCrystals.Ground.TwoHoleTailAssemblyMaxPad

/-!
# One slot in max form (2B.T, item 8)

`slot_step` is the per-index step of the layer engine at one pad: if the lower slots of the
target and the slot and lower slots of the source columns have nonempty per-pad section sets with
energies at most `Y`, the payments of the target and of the sources are at most `cX Y` and the
mass `Yx` of the extra row source is at most `cE Y`, then the target's per-pad section set is nonempty and its
energy is at most `K (1 + Y)`, with `K` depending only on the word, the slot and the constants.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

set_option maxHeartbeats 1600000 in
/-- **One slot in max form.** The constant depends on the jet constant `C₀` of the form and on the
constants `Mx`, `cE` of the extra source, all fixed in advance. -/
theorem slot_step (n : ℕ) (word : List ConormalGenerator) (k : ℕ)
    {a ε Zmax ζmax κmax σmax C₁ C₂ Rb : ℝ}
    (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (hε : 0 ≤ ε) (he : ε<1/4) (stage : k=0 ∨ a=angularExponent k ε)
    (hZmax : 0≤Zmax) (hζmax : 0≤ζmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    {B c C₀ Mx : ℝ} (hB : 0≤B) (hRb : 0≤Rb) (hC₀ : 0 ≤ C₀) (hMx : 0 ≤ Mx) {cX cE : ℝ} (hcX : 0 ≤ cX) (hcE : 0 ≤ cE) :
    ∃ K : ℝ, 0≤K ∧
    ∀ {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {m N : ℕ} {Z ζ κ σ : ℝ}, 0≤Z → Z≤Zmax → 0≤ζ → ζ≤ζmax → 0≤κ → κ≤κmax → 0≤σ → σ≤σmax →
      ∀ (G : AngularChartDomain F Q H n) (J : G.Mask) (vel : J.Velocity),
      (∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2) →
      ∀ {U O : Set Phys} (openU : IsOpen U), IsOpen O → Convex ℝ O → O ⊆ U → (∀ x∈U, ‖x‖≤Rb) →
      ∀ {radius : ℝ}, 0≤radius → radius≤Rb → closedBall (0:Phys) radius ⊆ O →
      ∀ (A : J.ChartForm O k m σ C₁ C₂) (F₀ : ConormalChartForm F U), (∀ x∈O, F₀.val x=A.full x) →
      (∀ j, 1≤j → j≤(max k 1+word.length) → ∀ x∈O, ∀ f h,
        ‖iteratedFDeriv ℝ j (fun y => F₀.val y f h) x‖≤C₀*‖f‖*‖h‖) →
      (∀ f h, ∃ c : ℂ, ∀ x∈O, F₀.val x (J.full (J.full f)) h=F₀.val x (J.full f) (J.full h)+c) →
      ∀ (χ : ℝ → ℝ),
      ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) → HasCompactSupport (fun x : Phys => χ ‖x‖) →
      (∀ r>radius, χ r=0) → (∀ r>0, DifferentiableAt ℝ χ r) → Measurable χ →
      ∀ (C : ConormalChartColumns G.kinetic N), word.length<N →
      ∀ (Lx : ProductChartGraph 3 F H →L⋆[ℂ] ℂ),
      (∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ f,
        tagFormRow G.kinetic Z (F₀.addConstant openU
          (angularTransverseForm G.kinetic G.dy vel.derivative ζ κ)).val (C.column word) φ (J.full (J.full f)) =
          ((conormalWordSources word).map (fun s => C.term F₀ Z s φ (J.full (J.full f)))).sum +
            Lx (realChartTensor G.kinetic hs hc (J.full (J.full f)))) →
      ∀ {δ : ℝ}, 0<δ → δ≤1 →
      ∀ {Yx : ℝ}, 0≤Yx →
      (∀ t : ProductChartGraph 3 F H, t∈productChartCore G.kinetic O (fun f => f∈Set.range (J.full.comp J.full)) →
        (⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • J.full (J.full (angularTail k (C.column word) x))) →
        ‖Lx t‖ ≤ Mx*Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) •
          J.full (angularTail k (C.column word) x)‖^2)*Real.sqrt Yx) →
      ∀ (T : H →L[ℂ] H) (ψ : ℝ → ℝ),
      (∀ r, |χ r|≤ψ r) → (∀ r, χ r≠0 → r≤1) →
      (∀ f, (∑ i, ‖A.derivative i f‖^2)≤B*‖T (G.embed f)‖^2) →
      (∀ j h, ‖J.derivative j h‖^2≤B*‖T h‖^2) → (∀ h, ‖J.value h‖^2≤B*‖T h‖^2) →
      (∀ x j, |fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)|≤c*ψ ‖x‖) →
      ∀ (Y : ℝ), 0 ≤ Y →
      -- the extra source's mass
      Yx ≤ cE * Y →
      -- the target's payment
      (∃ X, 0 ≤ X ∧ X ≤ cX * Y ∧
        Pays (fun r => ψ r*angularWeight a δ r) T (angularTail k (G.kinetic.compLp (C.column word))) X) →
      -- lower slots of the target
      (∀ d : Fin k, (secEnergySet G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column word)) J.value χ
        (slotForm J d (angularExponent d ε) δ χ (C.column word))).Nonempty ∧
        secEnergy G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column word)) J.value χ
          (slotForm J d (angularExponent d ε) δ χ (C.column word)) ≤ Y) →
      -- slot and lower slots of the sources, and their payments
      (∀ s ∈ conormalWordSources word,
        ((secEnergySet G.fibre k a δ (G.kinetic.compLp (C.column s.column)) J.value χ
          (slotForm J k a δ χ (C.column s.column))).Nonempty ∧
        secEnergy G.fibre k a δ (G.kinetic.compLp (C.column s.column)) J.value χ
          (slotForm J k a δ χ (C.column s.column)) ≤ Y ∧
        ∃ X, X ≤ cX * Y ∧
          Pays (fun r => ψ r*angularWeight a δ r) T (angularTail k (G.kinetic.compLp (C.column s.column))) X) ∧
        ∀ d : Fin k,
          (secEnergySet G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column s.column)) J.value χ
            (slotForm J d (angularExponent d ε) δ χ (C.column s.column))).Nonempty ∧
          secEnergy G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column s.column)) J.value χ
            (slotForm J d (angularExponent d ε) δ χ (C.column s.column)) ≤ Y ∧
          ∃ X, X ≤ cX * Y ∧ Pays (fun r => ψ r*angularWeight (angularExponent d ε) δ r) T
            (angularTail d (G.kinetic.compLp (C.column s.column))) X) →
      (secEnergySet G.fibre k a δ (G.kinetic.compLp (C.column word)) J.value χ
        (slotForm J k a δ χ (C.column word))).Nonempty ∧
      secEnergy G.fibre k a δ (G.kinetic.compLp (C.column word)) J.value χ (slotForm J k a δ χ (C.column word)) ≤
        K * (1 + Y) := by
  obtain ⟨Kw0, hKw0, ws⟩ := inf_word_step_extra word k ha hab he stage hZmax hζmax hκmax hσmax hc₁ hc₂
    (c := c) hB hRb
  set Kw := Kw0*(1+C₀+Mx)^2
  have hKw : 0 ≤ Kw := mul_nonneg hKw0 (sq_nonneg _)
  set ns := (conormalWordSources word).length
  set Kp : ℝ := (2:ℝ)^((k:ℝ)+1) * B + 3 * (c^2 * B)
  -- the coefficient of `Y`
  set L : ℝ := ((n:ℝ)+1)*cX + cE + k + ns * ((1 + Kp*cX) + k * (1 + Kp*cX))
  have hKp : 0 ≤ Kp := by positivity
  have hL : 0 ≤ L := by positivity
  refine ⟨Kw * L, mul_nonneg hKw hL, ?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ m N Z ζ κ σ hZ zmax hζ vmax hκ kmax hσ smax G J vel norming U O
    openU openO convO OU ballU radius hr hrRb ballO A F₀ same jets comm χ smooth compact vanish diff hχm C legal
    Lx row δ hδ hδ1 Yx hYx hLx T ψ cut supp der pad hval hder Y hY hYxY payT low srcs
  obtain ⟨X, hX0, hXY, pay⟩ := payT
  have hcY : 0 ≤ cX * Y := mul_nonneg hcX hY
  have hψ : ∀ r, 0 ≤ ψ r := fun r => (abs_nonneg _).trans (cut r)
  -- budgets of a source column at a slot with exponent `b ≤ k`
  have budget : ∀ (d : ℕ) (b : ℝ), 0 ≤ b → b ≤ (k:ℝ)+1 → ∀ (u : Lp H 2 μ) (form : Phys → Q),
      (secEnergySet G.fibre d b δ u J.value χ form).Nonempty →
      (∃ X, X ≤ cX * Y ∧ Pays (fun r => ψ r*angularWeight b δ r) T (angularTail d u) X) →
      budgetExtra d b δ u J.value χ ≤ Kp * (cX * Y) := by
    intro d b hb hbk u form ne ⟨Xs, hXs, ps⟩
    obtain ⟨_, D, hu, hJ, hχ, -, -⟩ := ne
    have h2 : (2:ℝ)^b ≤ (2:ℝ)^((k:ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hbk
    have bnd := budgetExtra_le_of_pays D hu hJ hχ T (K := (2:ℝ)^b) (c := c) (by positivity) hB hδ smooth hval
      (fun r hr => cut_sq_le_weighted cut supp hb hδ hδ1 r hr)
      (fun x j => by
        rw [abs_mul, abs_of_pos (angularWeight_pos b hδ _), abs_mul, abs_of_pos (angularWeight_pos b hδ _),
          abs_of_nonneg (hψ _)]
        have := hder x j
        nlinarith [angularWeight_pos b hδ ‖x‖, abs_nonneg (fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1))])
      ps
    have hKs : (2:ℝ)^b * B + 3 * (c^2 * B) ≤ Kp := by
      have := mul_le_mul_of_nonneg_right h2 hB; simp only [Kp]; linarith
    have hKs0 : 0 ≤ (2:ℝ)^b * B + 3 * (c^2 * B) := by positivity
    calc budgetExtra d b δ u J.value χ ≤ ((2:ℝ)^b * B + 3 * (c^2 * B)) * Xs := bnd
      _ ≤ ((2:ℝ)^b * B + 3 * (c^2 * B)) * (cX * Y) := mul_le_mul_of_nonneg_left hXs hKs0
      _ ≤ Kp * (cX * Y) := mul_le_mul_of_nonneg_right hKs hcY
  have hak : a ≤ (k:ℝ)+1 := by linarith
  have hd : ∀ d : Fin k, 0 ≤ angularExponent d ε ∧ angularExponent d ε ≤ (k:ℝ)+1 := fun d => by
    have h1 : (d:ℝ) + 1 ≤ k := by exact_mod_cast d.isLt
    have h0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
    unfold angularExponent
    constructor <;> linarith
  obtain ⟨ne, bound⟩ := ws hZ zmax hζ vmax hκ kmax hσ smax G J vel norming openU openO convO OU ballU hr hrRb
    ballO A F₀ same hC₀ jets comm χ smooth compact vanish diff hχm C legal Lx row hδ hδ1 hMx hYx hLx T ψ hX0 pay
    cut supp der pad
    hval hder (fun d => (low d).1) (fun s hs => ⟨(srcs s hs).1.1, fun d => ((srcs s hs).2 d).1⟩)
    (Kp := Kp) (fun _ => cX * Y) (fun _ _ => cX * Y)
    (fun s hs => ⟨budget k a ha hak _ _ (srcs s hs).1.1 (srcs s hs).1.2.2,
      fun d => budget d _ (hd d).1 (hd d).2 _ _ ((srcs s hs).2 d).1 ((srcs s hs).2 d).2.2⟩)
  refine ⟨ne, bound.trans ?_⟩
  -- collect the coefficients of `Y`
  set e1 := Y + Kp * (cX * Y) + k * (Y + Kp * (cX * Y))
  have hlow : ∑ d : Fin k, secEnergy G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column word))
      J.value χ (slotForm J d (angularExponent d ε) δ χ (C.column word)) ≤ k * Y := by
    calc _ ≤ ∑ _d : Fin k, Y := Finset.sum_le_sum fun d _ => (low d).2
      _ = k * Y := by simp
  have hsrc : (((conormalWordSources word).map (fun s : ConormalWordSource => s.column)).map
      fun (c' : List ConormalGenerator) =>
        (secEnergy G.fibre k a δ (G.kinetic.compLp (C.column c')) J.value χ (slotForm J k a δ χ (C.column c'))+
          Kp * (cX * Y))+
        ∑ d : Fin k, (secEnergy G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column c')) J.value χ
          (slotForm J d (angularExponent d ε) δ χ (C.column c'))+Kp * (cX * Y))).sum ≤ ns * e1 := by
    have each : ∀ x ∈ (((conormalWordSources word).map (fun s : ConormalWordSource => s.column)).map
        fun (c' : List ConormalGenerator) =>
          (secEnergy G.fibre k a δ (G.kinetic.compLp (C.column c')) J.value χ (slotForm J k a δ χ (C.column c'))+
            Kp * (cX * Y))+
          ∑ d : Fin k, (secEnergy G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column c')) J.value χ
            (slotForm J d (angularExponent d ε) δ χ (C.column c'))+Kp * (cX * Y))), x ≤ e1 := by
      intro x hx
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      have h1 := (srcs s hs).1.2.1
      have h2 : ∑ d : Fin k, (secEnergy G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column s.column))
          J.value χ (slotForm J d (angularExponent d ε) δ χ (C.column s.column))+Kp * (cX * Y)) ≤
          k * (Y + Kp * (cX * Y)) := by
        calc _ ≤ ∑ _d : Fin k, (Y + Kp * (cX * Y)) :=
              Finset.sum_le_sum fun d _ => add_le_add ((srcs s hs).2 d).2.1 le_rfl
          _ = _ := by simp; ring
      simp only [e1]; linarith
    have := List.sum_le_length_nsmul _ e1 each
    simpa [ns, nsmul_eq_mul] using this
  have hXY' : ((n:ℝ)+1) * X ≤ ((n:ℝ)+1) * (cX * Y) := mul_le_mul_of_nonneg_left hXY (by positivity)
  have key : (((n:ℝ)+1)*(cX*Y) + cE*Y) + k*Y + ns*e1 = L * Y := by simp only [L, e1]; ring
  calc Kw * ((((n:ℝ)+1)*X + Yx) + _ + _) ≤ Kw * (L * Y) := by
        apply mul_le_mul_of_nonneg_left _ hKw; rw [← key]; linarith
    _ ≤ Kw * L * (1 + Y) := by nlinarith [mul_nonneg hKw hL]

end ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns
