import ThermalCrystals.Ground.TwoHoleTailWordInputs
import ThermalCrystals.Ground.TwoHoleTailAssemblyPadPays

/-!
# The word step on per-pad infima (2B.T, item 8)

`angular_energy_word_step` bounds the section energy of a word column at one pad for every choice
of lower-slot sections of the column and of slot and lower-slot sections of the source columns.
`inf_word_step` turns this into a bound on the per-pad infimum `secEnergy`, and
`inf_bound_of_budgets` replaces the column-only budget terms of the sources by their payments.
`inf_word_step_extra` also returns a section of the target, so the per-pad section set is nonempty
whenever the lower and source section sets are (qualitative existence).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace


namespace ThermalCrystals.Ground.ColumnEngine

/-- The trivial section: cutoff zero, all derivatives zero. It shows that section types are
inhabited. -/
def trivialSection {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ} (A : AngularEnergyFibre H Q ny) (k : ℕ) (a δ : ℝ)
    (u : Lp H 2 (volume : Measure Phys)) (J : H →L[ℂ] H) : AngularEnergySection A k a δ where
  u := u
  J := J
  χ := fun _ => 0
  dx := fun _ _ => 0
  dy := fun _ _ => 0
  formRep := fun _ => 0
  bare_mem := by
    have : localizedTail k u J (fun _ => 0) = fun _ => 0 := by funext x; simp [localizedTail]
    rw [this]; exact MemLp.zero
  weighted_mem := by
    have : localizedTail k u J (fun r => angularWeight a δ r * 0) = fun _ => 0 := by
      funext x; simp [localizedTail]
    rw [this]; exact MemLp.zero
  dx_mem := fun _ => MemLp.zero
  dy_mem := fun _ => MemLp.zero
  form_mem := MemLp.zero
  dx_weak := by
    intro φ _ _ v
    simp [localizedTail]
  dy_weak := fun i => Filter.Eventually.of_forall fun x => by
    simp only [localizedTail, mul_zero, Complex.ofReal_zero, zero_smul]
    exact (A.derivativeGraph i).zero_mem
  form_coe := Filter.Eventually.of_forall fun x => by
    simp [localizedTail]

instance {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny : ℕ} (A : AngularEnergyFibre H Q ny) (k : ℕ) (a δ : ℝ) :
    Nonempty (AngularEnergySection A k a δ) := ⟨trivialSection A k a δ 0 0⟩

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

/-- The canonical form representative of the slot-`k` section of a column. -/
def slotForm {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {G : AngularChartDomain F Q H n} (J : G.Mask)
    (k : ℕ) (a δ : ℝ) (χ : ℝ → ℝ) (u : Lp F 2 μ) : Phys → Q :=
  fun x => (angularWeight a δ ‖x‖ * χ ‖x‖) • J.form (G.spectator (angularTail k u x))

/-- **The word step on per-pad infima.** `angular_energy_word_step` for every choice of lower-slot
sections of the target and of slot and lower-slot sections of the source columns, passed to the
per-pad infima `secEnergy`; the column-only budget terms of the sources are replaced by their
payments. The target's per-pad section set is nonempty whenever the lower and source sets are. -/
theorem inf_word_step_extra (word : List ConormalGenerator) (k : ℕ)
    {a ε Zmax ζmax κmax σmax C₁ C₂ Rb : ℝ}
    (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (he : ε<1/4) (stage : k=0 ∨ a=angularExponent k ε)
    (hZmax : 0≤Zmax) (hζmax : 0≤ζmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    {B c : ℝ} (hB : 0≤B) (hRb : 0≤Rb) :
    ∃ K : ℝ, 0≤K ∧
    ∀ {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {n m N : ℕ} {Z ζ κ σ : ℝ}, 0≤Z → Z≤Zmax → 0≤ζ → ζ≤ζmax → 0≤κ → κ≤κmax → 0≤σ → σ≤σmax →
      ∀ (G : AngularChartDomain F Q H n) (J : G.Mask) (vel : J.Velocity),
      (∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2) →
      ∀ {U O : Set Phys} (openU : IsOpen U), IsOpen O → Convex ℝ O → O ⊆ U → (∀ x∈U, ‖x‖≤Rb) →
      ∀ {radius : ℝ}, 0≤radius → radius≤Rb → closedBall (0:Phys) radius ⊆ O →
      ∀ (A : J.ChartForm O k m σ C₁ C₂) (F₀ : ConormalChartForm F U), (∀ x∈O, F₀.val x=A.full x) →
      ∀ {C₀ : ℝ}, 0≤C₀ →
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
      ∀ {Mx Yx : ℝ}, 0≤Mx → 0≤Yx →
      (∀ t : ProductChartGraph 3 F H, t∈productChartCore G.kinetic O (fun f => f∈Set.range (J.full.comp J.full)) →
        (⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • J.full (J.full (angularTail k (C.column word) x))) →
        ‖Lx t‖ ≤ Mx*Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) •
          J.full (angularTail k (C.column word) x)‖^2)*Real.sqrt Yx) →
      ∀ (T : H →L[ℂ] H) (ψ : ℝ → ℝ) {X : ℝ}, 0≤X →
      Pays (fun r => ψ r*angularWeight a δ r) T (angularTail k (G.kinetic.compLp (C.column word))) X →
      (∀ r, |χ r|≤ψ r) → (∀ r, χ r≠0 → r≤1) →
      (∀ f, (∑ i, ‖A.derivative i f‖^2)≤B*‖T (G.embed f)‖^2) →
      (∀ j h, ‖J.derivative j h‖^2≤B*‖T h‖^2) → (∀ h, ‖J.value h‖^2≤B*‖T h‖^2) →
      (∀ x j, |fderiv ℝ (fun z : Phys => χ ‖z‖) x (EuclideanSpace.single j 1)|≤c*ψ ‖x‖) →
      -- lower slots of the target and slot and lower slots of the sources exist at this pad
      (∀ d : Fin k, (secEnergySet G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column word)) J.value χ
        (slotForm J d (angularExponent d ε) δ χ (C.column word))).Nonempty) →
      (∀ s ∈ conormalWordSources word,
        (secEnergySet G.fibre k a δ (G.kinetic.compLp (C.column s.column)) J.value χ
          (slotForm J k a δ χ (C.column s.column))).Nonempty ∧
        ∀ d : Fin k, (secEnergySet G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column s.column)) J.value χ
          (slotForm J d (angularExponent d ε) δ χ (C.column s.column))).Nonempty) →
      -- payments of the sources' budget terms
      ∀ {Kp : ℝ} (Xs : List ConormalGenerator → ℝ) (Xsl : List ConormalGenerator → Fin k → ℝ),
      (∀ s ∈ conormalWordSources word, budgetExtra k a δ (G.kinetic.compLp (C.column s.column)) J.value χ ≤
        Kp * Xs s.column ∧ ∀ d : Fin k,
          budgetExtra d (angularExponent d ε) δ (G.kinetic.compLp (C.column s.column)) J.value χ ≤
            Kp * Xsl s.column d) →
      (secEnergySet G.fibre k a δ (G.kinetic.compLp (C.column word)) J.value χ
        (slotForm J k a δ χ (C.column word))).Nonempty ∧
      secEnergy G.fibre k a δ (G.kinetic.compLp (C.column word)) J.value χ (slotForm J k a δ χ (C.column word)) ≤
        K*(1+C₀+Mx)^2*((((n:ℝ)+1)*X+Yx)+∑ d : Fin k, secEnergy G.fibre d (angularExponent d ε) δ
            (G.kinetic.compLp (C.column word)) J.value χ (slotForm J d (angularExponent d ε) δ χ (C.column word))+
          (((conormalWordSources word).map (fun s : ConormalWordSource => s.column)).map fun (c : List ConormalGenerator) =>
            (secEnergy G.fibre k a δ (G.kinetic.compLp (C.column c)) J.value χ (slotForm J k a δ χ (C.column c))+
              Kp * Xs c)+
            ∑ d : Fin k, (secEnergy G.fibre d (angularExponent d ε) δ (G.kinetic.compLp (C.column c)) J.value χ
              (slotForm J d (angularExponent d ε) δ χ (C.column c))+Kp * Xsl c d)).sum) := by
  obtain ⟨K,hK,ws⟩ := angular_energy_word_step word k ha hab he stage hZmax hζmax hκmax hσmax hc₁ hc₂
    (B:=B) (c:=c) hB hRb
  refine ⟨K,hK,?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ n m N Z ζ κ σ hZ zmax hζ vmax hκ kmax hσ smax G J vel norming U O
    openU openO convO OU ballU radius hr hrRb ballO A F₀ same C₀ hC₀ jets comm χ smooth compact vanish diff hχm C
    legal Lx row δ hδ hδ1 Mx Yx hMx hYx hLx T ψ X hX pay cut supp der pad hval hder neL neS Kp Xs Xsl bud
  set Kx := K*(1+C₀+Mx)^2
  have hKx : 0 ≤ Kx := mul_nonneg hK (sq_nonneg _)
  -- the step for every choice of sections
  have step := fun (Dl : ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ)
      (hDl : ∀ d, (Dl d).formRep =ᵐ[μ] slotForm J d (angularExponent d ε) δ χ (C.column word))
      (P : List ConormalGenerator → AngularEnergySection G.fibre k a δ)
      (Pl : List ConormalGenerator → ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ)
      (hyp : ∀ c ∈ (conormalWordSources word).map (fun s : ConormalWordSource => s.column), (P c).χ = χ ∧
        (P c).J = J.value ∧ (P c).u = G.kinetic.compLp (C.column c) ∧
        (P c).formRep =ᵐ[μ] slotForm J k a δ χ (C.column c) ∧
        ∀ d, (Pl c d).χ = χ ∧ (Pl c d).J = J.value ∧ (Pl c d).u = G.kinetic.compLp (C.column c) ∧
          (Pl c d).formRep =ᵐ[μ] slotForm J d (angularExponent d ε) δ χ (C.column c)) =>
    ws hZ zmax hζ vmax hκ kmax hσ smax G J vel norming openU openO convO OU ballU hr hrRb ballO A F₀ same hC₀
      jets comm χ smooth compact vanish diff hχm C legal Lx row hδ hδ1 hMx hYx hLx T ψ hX pay cut supp der pad
      hval hder Dl hDl P Pl (fun s hs => hyp s.column (List.mem_map_of_mem hs))
  -- choose sections
  have : ∀ d : Fin k, ∃ D : AngularEnergySection G.fibre d (angularExponent d ε) δ,
      D.formRep =ᵐ[μ] slotForm J d (angularExponent d ε) δ χ (C.column word) := fun d => by
    obtain ⟨_, D, -, -, -, hf, -⟩ := neL d; exact ⟨D, hf⟩
  choose Dl0 hDl0 using this
  have srcsec : ∀ c ∈ (conormalWordSources word).map (fun s : ConormalWordSource => s.column),
      ∃ (P : AngularEnergySection G.fibre k a δ)
      (Pl : ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ),
      P.χ = χ ∧ P.J = J.value ∧ P.u = G.kinetic.compLp (C.column c) ∧ P.formRep =ᵐ[μ] slotForm J k a δ χ (C.column c) ∧
      ∀ d, (Pl d).χ = χ ∧ (Pl d).J = J.value ∧ (Pl d).u = G.kinetic.compLp (C.column c) ∧
        (Pl d).formRep =ᵐ[μ] slotForm J d (angularExponent d ε) δ χ (C.column c) := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨_, P, hu, hJ, hχ, hf, -⟩, hl⟩ := neS s hs
    have : ∀ d : Fin k, ∃ D : AngularEnergySection G.fibre d (angularExponent d ε) δ,
        D.χ = χ ∧ D.J = J.value ∧ D.u = G.kinetic.compLp (C.column s.column) ∧
        D.formRep =ᵐ[μ] slotForm J d (angularExponent d ε) δ χ (C.column s.column) := fun d => by
      obtain ⟨_, D, hu, hJ, hχ, hf, -⟩ := hl d; exact ⟨D, hχ, hJ, hu, hf⟩
    choose Pl hPl using this
    exact ⟨P, Pl, hχ, hJ, hu, hf, hPl⟩
  choose! P Pl hP using srcsec
  obtain ⟨D, hDu, hDχ, hDJ, hDf, -⟩ := step Dl0 hDl0 P Pl hP
  refine ⟨⟨_, D, hDu, hDJ, hDχ, hDf, rfl⟩, ?_⟩
  have main := inf_word_step (A := G.fibre) (ε := ε) J.value χ (G.kinetic.compLp (C.column word))
    (fun c => G.kinetic.compLp (C.column c)) (slotForm J k a δ χ (C.column word))
    (fun d => slotForm J d (angularExponent d ε) δ χ (C.column word))
    (fun c => slotForm J k a δ χ (C.column c)) (fun c d => slotForm J d (angularExponent d ε) δ χ (C.column c))
    ((conormalWordSources word).map (fun s : ConormalWordSource => s.column)) (X₀ := ((n:ℝ)+1)*X + Yx) hKx
    ⟨_, D, hDu, hDJ, hDχ, hDf, rfl⟩ neL
    (fun c hc => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc; exact (neS s hs).1)
    (fun c hc => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc; exact (neS s hs).2)
    (fun Dl hDl P' Pl' hyp => by
      obtain ⟨D', h1, h2, h3, h4, h5⟩ := step Dl hDl P' Pl' hyp
      refine ⟨D', h1, h2, h3, h4, h5.trans_eq ?_⟩
      simp only [List.map_map, Function.comp_def]
      ring)
  refine main.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hKx)
  exact inf_bound_of_budgets J.value χ (fun c => G.kinetic.compLp (C.column c))
    (fun c => slotForm J k a δ χ (C.column c)) (fun c d => slotForm J d (angularExponent d ε) δ χ (C.column c))
    _ Xs Xsl
    (fun c hc => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc; exact (bud s hs).1)
    (fun c hc => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc; exact (bud s hs).2)

end ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns
