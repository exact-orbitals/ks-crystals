import ThermalCrystals.Ground.TwoHoleTailWordSource

/-!
# The word step of the 2B induction

Paid Lemma E (`angular_energy_paid_source_centered`) for a word column whose row equals the sum of
the shorter-column sources plus one extra continuous source `Lx` on the energy graph, bounded at the
squared localized test by `Mx` times the target mass times `√Yx`. The word sources are made a
continuous functional by `exists_word_graph_source` and bounded by `word_source_bound`;
the square-root term is absorbed by `word_step_absorb`. The energy of the word column at the pad is
bounded by the pad payment, the lower slots of the same column, the x-source budgets of the shorter
columns and their lower slots at the same pad, and `Yx`.

The x-layer uses `Lx = 0`; the y-layer uses the y-sources of the root family plus the drift
correction.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

/-- The absorption algebra of the word step, in one place. -/
theorem word_step_final {E Cp A0 b Kp X Y c : ℝ} (hE : 0≤E) (hCp : 0≤Cp) (hA0 : 0≤A0) (hb : 0≤b)
    (hKp : 0≤Kp) (hX : 0≤X) (hY : 0≤Y) (hc : 1≤c) (XA : X≤A0)
    (step : E ≤ Cp*A0+b*c*Real.sqrt (2*E+Kp*X)*Real.sqrt Y) :
    E ≤ (2*Cp+2*b^2+b*(Kp+1))*c^2*(A0+Y) := by
  have ab := word_step_absorb hE (mul_nonneg hb (by linarith)) (mul_nonneg hKp hX) hY step
  refine ab.trans ?_
  have c2 : 1≤c^2 := one_le_pow₀ hc
  have q1 : c≤c^2 := by nlinarith
  have e1 : 2*(Cp*A0) ≤ 2*Cp*c^2*A0 := by nlinarith [mul_nonneg hCp hA0]
  have e2 : 2*(b*c)^2*Y = 2*b^2*c^2*Y := by ring
  have e3 : b*c*(Kp*X+Y) ≤ b*(Kp+1)*c^2*(A0+Y) := by
    have h1 : Kp*X+Y ≤ (Kp+1)*(A0+Y) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hb (by linarith : (0:ℝ)≤c))
    have h3 : b*c*((Kp+1)*(A0+Y)) ≤ b*c^2*((Kp+1)*(A0+Y)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q1 hb) (by positivity)
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤2*b^2) (by positivity : (0:ℝ)≤c^2)) hA0,
    mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤2*Cp) (by positivity : (0:ℝ)≤c^2)) hY]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The word step.** The constant `K` does not depend on the extra source, which enters only
through `Mx` and `Yx`. -/
theorem angular_energy_word_step (word : List ConormalGenerator) (k : ℕ)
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
      ∀ (Dl : ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ),
      (∀ d, (Dl d).formRep =ᵐ[μ] fun x => (angularWeight (angularExponent d ε) δ ‖x‖*χ ‖x‖) •
        J.form (G.spectator (angularTail d (C.column word) x))) →
      ∀ (P : List ConormalGenerator → AngularEnergySection G.fibre k a δ)
        (Pl : List ConormalGenerator → ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ),
      (∀ s∈conormalWordSources word, (P s.column).χ=χ ∧ (P s.column).J=J.value ∧
        (P s.column).u=G.kinetic.compLp (C.column s.column) ∧
        ((P s.column).formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖) •
          J.form (G.spectator (angularTail k (C.column s.column) x))) ∧
        ∀ d, (Pl s.column d).χ=χ ∧ (Pl s.column d).J=J.value ∧
          (Pl s.column d).u=G.kinetic.compLp (C.column s.column) ∧
          ((Pl s.column d).formRep =ᵐ[μ] fun x => (angularWeight (angularExponent d ε) δ ‖x‖*χ ‖x‖) •
            J.form (G.spectator (angularTail d (C.column s.column) x)))) →
      ∃ D : AngularEnergySection G.fibre k a δ,
        D.u=G.kinetic.compLp (C.column word) ∧ D.χ=χ ∧ D.J=J.value ∧
        (D.formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖) •
          J.form (G.spectator (angularTail k (C.column word) x))) ∧
        D.energy ≤ K*(1+C₀+Mx)^2*(((n:ℝ)+1)*X+∑ d, (Dl d).formEnergy+
          (((conormalWordSources word).map (fun s => (P s.column).xSourceBudget+
            ∑ d, (Pl s.column d).xSourceBudget)).sum+Yx)) := by
  obtain ⟨Kw,hKw,wsb⟩ := word_source_bound word k ha hab hZmax hRb
  obtain ⟨Cp,hCp,paid⟩ := angular_energy_paid_source_centered.{0,0,0} k ha hab he stage hZmax hζmax hκmax hσmax hc₁ hc₂
    (c:=c) hB
  let Kp := (2:ℝ)^a*B+3*(c^2*B)
  have hKp : 0≤Kp := by positivity
  let b0 := Cp*(Kw+1)
  have hb0 : 0≤b0 := mul_nonneg hCp (by linarith)
  refine ⟨2*Cp+2*b0^2+b0*(Kp+1),by positivity,?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ n m N Z ζ κ σ hZ zmax hζ vmax hκ kmax hσ smax G J vel norming U O openU openO convO OU
    ballU radius hr hrRb ballO A F₀ same C₀ hC₀ Fjet commF χ smooth compact vanish diff hχm C legal Lx wordRow δ hδ hδ1 Mx Yx hMx hYx bx
    T ψ X hX pay cut supp der pad hval hder Dl form P Pl hyp
  obtain ⟨L,hLg,hLt⟩ := C.exists_word_graph_source F₀ Z openU ballU word legal.le
  have law : ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ f,
      tagFormRow G.kinetic Z (F₀.addConstant openU
        (angularTransverseForm G.kinetic G.dy vel.derivative ζ κ)).val (C.column word) φ (J.full (J.full f)) =
        (L+Lx) (realChartTensor G.kinetic hs hc (J.full (J.full f))) :=
    fun φ hs hc hu f => (wordRow φ hs hc hu f).trans (by rw [add_apply, hLt φ hs hc hu _])
  have native : HasHilbertWeakGradient (G.kinetic.compLp (C.column word)) (fun j => C.dx word j) :=
    chartWeakGradient_congr_ae (C.weak word legal) (Filter.EventuallyEq.symm (G.kinetic.coeFn_compLp _))
      (fun _ => .rfl)
  have R := paid hZ zmax hζ vmax hκ kmax hσ smax G J vel openU openO OU hr ballO A F₀ same χ smooth compact
    vanish diff hχm (C.column word) (fun j => C.dx word j) native (L+Lx) law hδ hδ1 T ψ hX pay cut supp der pad hval hder
    Dl form
  dsimp only at R
  obtain ⟨D,t,hDu,hDχ,hDJ,hDform,ttest,tcore,hextra,hE⟩ := R
  refine ⟨D,hDu,hDχ,hDJ,hDform,?_⟩
  have zeroO : (0:Phys)∈O := ballO (mem_closedBall_self hr)
  have ballO' : ∀ x∈O, ‖x‖≤Rb := fun x hx => ballU x (OU hx)
  have off : ∀ᵐ x ∂μ, x∉U → t.1 x=0 := by
    filter_upwards [ttest] with x hx out
    have hrx : radius<‖x‖ := lt_of_not_ge fun h => out (OU (ballO (mem_closedBall_zero_iff.mpr h)))
    rw [hx,vanish _ hrx]
    simp
  have src : L t=((conormalWordSources word).map (fun s => C.graphTerm F₀ Z s t)).sum := hLg t off
  have hyp' : ∀ s∈conormalWordSources word, (P s.column).χ=D.χ ∧ (P s.column).J=J.value ∧
      (P s.column).u=G.kinetic.compLp (C.column s.column) ∧
      ((P s.column).formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖) •
        J.form (G.spectator (angularTail k (C.column s.column) x))) ∧
      ∀ d, (Pl s.column d).χ=D.χ ∧ (Pl s.column d).J=J.value ∧
        (Pl s.column d).u=G.kinetic.compLp (C.column s.column) ∧
        ((Pl s.column d).formRep =ᵐ[μ] fun x => (angularWeight (angularExponent d ε) δ ‖x‖*D.χ ‖x‖) •
          J.form (G.spectator (angularTail d (C.column s.column) x))) := by
    rw [hDχ]; exact hyp
  have bnd := wsb G J C legal.le norming openO convO OU zeroO ballO' hr hrRb ballO F₀ Z
    (by rw [abs_of_nonneg hZ]; exact zmax) hC₀ Fjet commF he hδ stage D hDJ (by rw [hDχ]; exact smooth)
    (by rw [hDχ]; exact compact) (by rw [hDχ]; exact diff) (by rw [hDχ]; exact hχm) (by rw [hDχ]; exact vanish)
    (C.column word) hDu (by rw [hDχ]; exact hDform) P Pl hyp' t tcore (by rw [hDχ]; exact ttest)
  rw [← src] at bnd
  set Y := ((conormalWordSources word).map (fun s => (P s.column).xSourceBudget+
    ∑ d, (Pl s.column d).xSourceBudget)).sum
  have hY : 0≤Y := List.sum_nonneg (by
    simp only [List.mem_map]
    rintro _ ⟨s,_,rfl⟩
    exact add_nonneg (budget_nonneg G (P s.column)).1 (Finset.sum_nonneg fun d _ => (budget_nonneg G (Pl s.column d)).1))
  set A0 := ((n:ℝ)+1)*X+∑ d, (Dl d).formEnergy
  have hA0 : 0≤A0 := add_nonneg (by positivity) (Finset.sum_nonneg fun d _ => integral_nonneg fun _ => sq_nonneg _)
  have hEn : 0≤D.energy := by
    have h1 := (budget_nonneg G D).2
    have hx : 0≤D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp : 0≤D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hy : 0≤D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    change 0≤D.xEnergy+D.invEnergy+D.yEnergy+D.formEnergy
    linarith
  have hBD : D.xSourceBudget ≤ 2*D.energy+Kp*X := by
    change D.energy+D.outerMass 1+radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ ≤ _
    linarith
  have Ht : (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J.full (angularTail k (C.column word) x)‖^2) ≤
      D.xSourceBudget := by
    have e := fullMass_eq G J norming D (C.column word) hDu hDJ (by rw [hDχ]; exact hDform)
    rw [hDχ] at e
    rw [e]; exact form_y_le_budget G D
  have bxt := bx t tcore ttest
  have sB := Real.sqrt_le_sqrt hBD
  have sHt := Real.sqrt_le_sqrt Ht
  have sY : Real.sqrt Y ≤ Real.sqrt (Y+Yx) := Real.sqrt_le_sqrt (by linarith)
  have sYx : Real.sqrt Yx ≤ Real.sqrt (Y+Yx) := Real.sqrt_le_sqrt (by linarith)
  have C1 : 1≤1+C₀+Mx := by linarith
  have step : D.energy ≤ Cp*A0+(Cp*(Kw+1))*(1+C₀+Mx)*Real.sqrt (2*D.energy+Kp*X)*Real.sqrt (Y+Yx) := by
    refine hE.trans (add_le_add le_rfl ?_)
    have r1 : |((L+Lx) t).re| ≤ ‖L t‖+‖Lx t‖ := by
      rw [add_apply]
      exact (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
    set sX := Real.sqrt (2*D.energy+Kp*X)
    set sx := Real.sqrt D.xSourceBudget
    have sx0 : 0 ≤ sx := Real.sqrt_nonneg _
    have sY0 : 0≤Real.sqrt Y := Real.sqrt_nonneg _
    have sYx0 : 0≤Real.sqrt Yx := Real.sqrt_nonneg _
    have b1 : ‖L t‖ ≤ Kw*(1+C₀+Mx)*sX*Real.sqrt (Y+Yx) := by
      refine bnd.trans ?_
      have k1 : Kw*(1+C₀) ≤ Kw*(1+C₀+Mx) := mul_le_mul_of_nonneg_left (by linarith) hKw
      exact mul_le_mul (mul_le_mul k1 sB sx0 (by positivity)) sY sY0 (by positivity)
    have b2 : ‖Lx t‖ ≤ (1+C₀+Mx)*sX*Real.sqrt (Y+Yx) := by
      refine bxt.trans ?_
      have h1 : Mx ≤ 1+C₀+Mx := by linarith
      have h2 : Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J.full (angularTail k (C.column word) x)‖^2) ≤ sX :=
        sHt.trans sB
      gcongr
    calc Cp*|((L+Lx) t).re| ≤ Cp*(Kw*(1+C₀+Mx)*sX*Real.sqrt (Y+Yx)+(1+C₀+Mx)*sX*Real.sqrt (Y+Yx)) :=
          mul_le_mul_of_nonneg_left (r1.trans (add_le_add b1 b2)) hCp
      _ = _ := by ring
  have XA : X ≤ A0 := by
    have h1 : X ≤ ((n:ℝ)+1)*X := le_mul_of_one_le_left hX (by linarith [(n.cast_nonneg : (0:ℝ)≤n)])
    exact le_add_of_le_of_nonneg h1 (Finset.sum_nonneg fun d _ => integral_nonneg fun _ => sq_nonneg _)
  exact word_step_final hEn hCp hA0 hb0 hKp hX (by linarith) C1 XA step

end ThermalCrystals.Ground.ColumnEngine.ConormalChartColumns
