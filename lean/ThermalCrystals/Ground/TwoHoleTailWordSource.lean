import ThermalCrystals.Ground.TwoHoleTailStepCosts
import ThermalCrystals.Ground.GenericConormalGraphSources
import ThermalCrystals.Ground.GenericConormalSourceOrders
import ThermalCrystals.Ground.GenericConormalPhysicalXBudget
import ThermalCrystals.Ground.GenericConormalPhysicalFormSource
import ThermalCrystals.Ground.GenericConormalFormWord
import ThermalCrystals.Ground.TwoHoleTailYQuotientForm

/-!
# Bounds for the x-word sources at the squared localized test (2B.S)

The x-word column satisfies the original row with a continuous source on the product chart
graph, made of strictly shorter columns (`ConormalChartColumns.exists_word_graph_source`).
Its value at a supported test is the finite sum of `graphTerm`s. At the squared localized
test `t` of the paid Lemma E, each term splits into the target energies times the energies
of the same-pad section of the shorter column:

* tag and pole terms through `original_mixed_x_sources`;
* coefficient terms through `graphTerm_coefficient_bound` (`angular_mixed_form_source₂`; the
  x-layer uses the same mask on test and column, the y-layer a shifted mask on the column), with
  the lower Taylor modes of the shorter column paid by its lower slots (`lower_le_formEnergy`).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- Conormal words are local: two functions that agree on an open set have the same words
there. -/
theorem conormalScalarWord_congrOn {O : Set Phys} (hO : IsOpen O) (w : List ConormalGenerator)
    {f g : Phys → ℂ} (h : ∀ x∈O, f x=g x) : ∀ x∈O, conormalScalarWord w f x=conormalScalarWord w g x := by
  induction w with
  | nil => exact h
  | cons V w ih =>
    intro x hx
    simp only [conormalScalarWord]
    rw [Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hO.mem_nhds hx) fun y hy => ih y hy)]

theorem conormalScalarWord_zero_fun (w : List ConormalGenerator) :
    conormalScalarWord w (fun _ => 0)=fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons V w ih =>
    funext x
    simp [conormalScalarWord,ih]

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  {n : ℕ}

namespace ConormalChartColumns

/-- **Tag and pole sources at the squared test.** Against a target section `D` whose squared
localized test `t` lies in the product chart core, a tag or pole source on a shorter column is
bounded by a uniform constant times the square roots of the x-source budgets of `D` and of a
same-pad section `P` of that column (`uniform_mixed_x_sources`). -/
theorem graphTerm_tagPole_budget (k : ℕ) {a Zmax : ℝ} (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (hZmax : 0≤Zmax) :
    ∃ Cu : ℝ, 0≤Cu ∧ ∀ {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {n N : ℕ} (G : AngularChartDomain F Q H n) (C : ConormalChartColumns G.kinetic N)
      {U : Set Phys} (Fm : ConormalChartForm F U) (Z : ℝ), |Z|≤Zmax →
      ∀ (s : ConormalWordSource), s.column.length<N → (s.kind=.tag ∨ s.kind=.pole) →
      ∀ {δ : ℝ}, 0<δ → ∀ (D P : AngularEnergySection G.fibre k a δ), P.χ=D.χ → P.J=D.J →
      ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖) → HasCompactSupport (fun x : Phys => D.χ ‖x‖) →
      (∀ r>0, DifferentiableAt ℝ D.χ r) →
      P.u=G.kinetic.compLp (C.column s.column) →
      ∀ {O : Set Phys} {dom : F → Prop} (t : ProductChartGraph 3 F H), t∈productChartCore G.kinetic O dom →
      (⇑(G.kinetic.compLp t.1) =ᵐ[μ] fun x =>
        (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) →
      ‖C.graphTerm Fm Z s t‖ ≤ |s.factor| * (Cu*Real.sqrt D.xSourceBudget*Real.sqrt P.xSourceBudget) := by
  obtain ⟨Cu,hCu,uni⟩ := AngularEnergySection.uniform_mixed_x_sources k ha hab hZmax
  refine ⟨Cu,hCu,?_⟩
  intro F Q H _ _ _ _ _ _ _ _ n N G C U Fm Z hZ s hs hk δ hδ D P cut gate smooth compact diff hP O dom t ht test
  rcases s with ⟨c,kind,col⟩
  have weak := C.weak col hs
  have native : HasHilbertWeakGradient (G.kinetic.compLp (C.column col)) (fun j => C.dx col j) :=
    chartWeakGradient_congr_ae weak (Filter.EventuallyEq.symm (G.kinetic.coeFn_compLp _)) (fun _ => .rfl)
  have pweak : HasHilbertWeakGradient P.u (fun j => C.dx col j) := by rw [hP]; exact native
  obtain ⟨hL,_,hpole⟩ := uni hδ D P cut gate smooth compact diff G.kinetic t ht (fun j => C.dx col j) pweak test Z hZ
  rw [hP] at hL hpole
  cases kind with
  | tag =>
    change ‖c • ((2:ℂ)⁻¹*(∑ j, inner ℂ (t.2 j) (C.dx col j)) -
      (Z:ℂ)*(∫ x : Phys, ‖x‖⁻¹ • inner ℂ (G.kinetic.compLp t.1 x) (G.kinetic.compLp (C.column col) x)))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    have e : (2:ℂ)⁻¹*(∑ j, inner ℂ (t.2 j) (C.dx col j))=(∑ j, inner ℂ (t.2 j) (C.dx col j))/2 := by ring
    rw [e]
    exact hL
  | pole =>
    change ‖c • ((Z:ℂ)*(∫ x : Phys, ‖x‖⁻¹ •
      inner ℂ (G.kinetic.compLp t.1 x) (G.kinetic.compLp (C.column col) x)))‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    exact hpole
  | coefficient w => simp at hk

/-- A list sum of complex numbers is bounded by the sum of termwise bounds. -/
theorem list_sum_norm_le {ι : Type*} (L : List ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ s∈L, ‖f s‖≤b s) :
    ‖(L.map f).sum‖ ≤ (L.map b).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h x (List.mem_cons_self ..))
      (ih fun s hs => h s (List.mem_cons_of_mem _ hs)))

/-- `Σ c_s √X √Y_s ≤ (Σ c_s) √X √(Σ Y_s)` for nonnegative terms. -/
theorem list_sum_sqrt_le {ι : Type*} (L : List ι) (c Y : ι → ℝ) (X : ℝ) (hc : ∀ s∈L, 0≤c s)
    (hY : ∀ s∈L, 0≤Y s) :
    (L.map (fun s => c s*Real.sqrt X*Real.sqrt (Y s))).sum ≤
      (L.map c).sum*Real.sqrt X*Real.sqrt (L.map Y).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    have hx := hc x (List.mem_cons_self ..)
    have hYx := hY x (List.mem_cons_self ..)
    have tc : ∀ s∈L, 0≤c s := fun s hs => hc s (List.mem_cons_of_mem _ hs)
    have tY : ∀ s∈L, 0≤Y s := fun s hs => hY s (List.mem_cons_of_mem _ hs)
    have i := ih tc tY
    have S0 : 0≤(L.map Y).sum := List.sum_nonneg (by simpa using tY)
    have C0 : 0≤(L.map c).sum := List.sum_nonneg (by simpa using tc)
    have a1 : Real.sqrt (Y x)≤Real.sqrt (Y x+(L.map Y).sum) := Real.sqrt_le_sqrt (by linarith)
    have a2 : Real.sqrt (L.map Y).sum≤Real.sqrt (Y x+(L.map Y).sum) := Real.sqrt_le_sqrt (by linarith)
    have sX := Real.sqrt_nonneg X
    calc c x*Real.sqrt X*Real.sqrt (Y x)+(L.map (fun s => c s*Real.sqrt X*Real.sqrt (Y s))).sum
        ≤ c x*Real.sqrt X*Real.sqrt (Y x+(L.map Y).sum)+(L.map c).sum*Real.sqrt X*Real.sqrt (Y x+(L.map Y).sum) :=
          add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity))
            (i.trans (mul_le_mul_of_nonneg_left a2 (by positivity)))
      _ = _ := by ring

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [TopologicalSpace.SeparableSpace H] in
theorem budget_nonneg {k : ℕ} {a δ : ℝ} (G : AngularChartDomain F Q H n) (D : AngularEnergySection G.fibre k a δ) :
    0≤D.xSourceBudget ∧ 0≤D.formEnergy := by
  have hx : 0≤D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0≤D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : 0≤D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0≤D.formEnergy := integral_nonneg fun _ => sq_nonneg _
  have ho : 0≤D.outerMass 1 := integral_nonneg fun _ => sq_nonneg _
  have ht : 0≤radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine ⟨?_,hq⟩
  change 0≤D.xEnergy+D.invEnergy+D.yEnergy+D.formEnergy+D.outerMass 1+_
  linarith

/-- **Absorbing the word source.** If the target energy `E` is bounded by `a + b·√(2E+P)·√Y`
(the source bound with the target budget at most `E + P` and its form energy at most `E`), then
`E ≤ 2a + 2b²Y + b(P+Y)`. -/
theorem word_step_absorb {E a b P Y : ℝ} (hE : 0≤E) (hb : 0≤b) (hP : 0≤P) (hY : 0≤Y)
    (h : E ≤ a+b*Real.sqrt (2*E+P)*Real.sqrt Y) : E ≤ 2*a+2*b^2*Y+b*(P+Y) := by
  have s1 : Real.sqrt (2*E+P) ≤ Real.sqrt (2*E)+Real.sqrt P := by
    rw [Real.sqrt_le_left (by positivity)]
    · nlinarith [Real.sq_sqrt (show 0≤2*E by positivity),Real.sq_sqrt hP,
        mul_nonneg (Real.sqrt_nonneg (2*E)) (Real.sqrt_nonneg P)]
  have sE := Real.sq_sqrt (show 0≤2*E by positivity)
  have sP := Real.sq_sqrt hP
  have sY := Real.sq_sqrt hY
  have q1 : b*Real.sqrt (2*E)*Real.sqrt Y ≤ E/2+b^2*Y := by
    nlinarith [sq_nonneg (Real.sqrt (2*E)/2-b*Real.sqrt Y)]
  have q2 : b*Real.sqrt P*Real.sqrt Y ≤ b*(P+Y)/2 := by
    have : Real.sqrt P*Real.sqrt Y ≤ (P+Y)/2 := by nlinarith [sq_nonneg (Real.sqrt P-Real.sqrt Y)]
    nlinarith
  have step : b*Real.sqrt (2*E+P)*Real.sqrt Y ≤ b*Real.sqrt (2*E)*Real.sqrt Y+b*Real.sqrt P*Real.sqrt Y := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 hb) (Real.sqrt_nonneg Y)
    nlinarith
  linarith

omit [TopologicalSpace.SeparableSpace F] in
/-- **Lower modes at the energy-domain level.** The lower Taylor modes of a column are paid by
the localized `F`-masses of its lower tails with the same mask and cutoff. -/
theorem lower_le_fullMass (J : F →L[ℂ] F) (p : Lp F 2 μ) (χ : ℝ → ℝ) (hχm : Measurable χ)
    (hχ : MemLp (fun x : Phys => χ ‖x‖) (⊤ : ENNReal) μ) {ε δ : ℝ} (he : ε<1/4) (hδ : 0<δ) (k : ℕ) :
    (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*
      ‖χ ‖x‖ • J (angularProj d.val p x)‖^2) ≤
    ∑ d : Fin k, ∫ x : Phys, ‖(angularWeight (angularExponent d.val ε) δ ‖x‖*χ ‖x‖) •
      J (angularTail d.val p x)‖^2 := by
  apply Finset.sum_le_sum
  intro d _
  have hexp : 0≤angularExponent d.val ε := by unfold angularExponent; have := d.val.cast_nonneg (α:=ℝ); linarith
  let a := fun r => |angularWeight (angularExponent d ε) δ r*χ r|
  have ha : Measurable a := ((weight_continuous _ hδ).measurable.mul hχm).abs
  let P := J.compLp (angularProj d.val p)
  let V := J.compLp (angularTail d.val p)
  have sub := (angularRadialMass_subprojections a ha (fun r => abs_nonneg _) d.val (J.compLp p)).2
  rw [angularProj_compLp,angularTail_compLp] at sub
  have m : MemLp (fun x : Phys => angularWeight (angularExponent d.val ε) δ ‖x‖*χ ‖x‖) (⊤ : ENNReal) μ :=
    (memLp_top_physicalAngularWeight hexp hδ).mul hχ
  have mem : MemLp (fun x : Phys => (angularWeight (angularExponent d.val ε) δ ‖x‖*χ ‖x‖) •
      J (angularTail d.val p x)) 2 μ := m.smul (r:=2) (J.comp_memLp (angularTail d.val p))
  have integ := (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem
  have M0 : 0≤∫ x : Phys, ‖(angularWeight (angularExponent d.val ε) δ ‖x‖*χ ‖x‖) •
      J (angularTail d.val p x)‖^2 := integral_nonneg fun _ => sq_nonneg _
  have fe : angularRadialMass a V = ENNReal.ofReal (∫ x : Phys, ‖(angularWeight (angularExponent d.val ε) δ ‖x‖*χ ‖x‖) •
      J (angularTail d.val p x)‖^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal integ (.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [J.coeFn_compLp (angularTail d.val p)] with x hv
    rw [hv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [fe] at sub
  have r := integral_le_of_radialMass (f := fun x : Phys => (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 *
      ‖χ ‖x‖ • J (angularProj d.val p x)‖^2)
    (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ a P zero_le_one M0 ?_ sub
  · simpa using r
  · exact (((weight_continuous _ hδ).comp continuous_norm).aestronglyMeasurable.pow 2).mul
      (((hχm.comp measurable_norm).aestronglyMeasurable.smul (J.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _))).norm.pow 2)
  · filter_upwards [J.coeFn_compLp (angularProj d.val p)] with x hp
    rw [hp,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,one_mul]
    simp only [a,sq_abs,mul_pow]
    ring_nf
    rfl

omit [TopologicalSpace.SeparableSpace F] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [TopologicalSpace.SeparableSpace H] in
/-- **The localized `F`-mass is the form plus transverse energy.** On a chart whose energy norm
splits as spectator plus transverse derivatives, the `F`-mass of the localized masked tail is the
form energy plus the y-energy of its section. -/
theorem fullMass_eq (G : AngularChartDomain F Q H n) (J : G.Mask)
    (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2)
    {k : ℕ} {a δ : ℝ} (D : AngularEnergySection G.fibre k a δ) (u : Lp F 2 μ)
    (hu : D.u=G.kinetic.compLp u) (hJ : D.J=J.value)
    (hform : D.formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖) • J.form (G.spectator (angularTail k u x))) :
    (∫ x : Phys, ‖(angularWeight a δ ‖x‖*D.χ ‖x‖) • J.full (angularTail k u x)‖^2)=D.formEnergy+D.yEnergy := by
  have dyall : ∀ᵐ x ∂μ, ∀ i, (localizedTail k D.u D.J (fun r => angularWeight a δ r*D.χ r) x, D.dy i x) ∈
      G.fibre.derivativeGraph i := ae_all_iff.mpr D.dy_weak
  have pt : ∀ᵐ x ∂μ, ‖(angularWeight a δ ‖x‖*D.χ ‖x‖) • J.full (angularTail k u x)‖^2=
      ‖D.formRep x‖^2+∑ i, ‖D.dy i x‖^2 := by
    filter_upwards [hform,dyall,kinetic_tail_ae G k u,D.J.coeFn_compLp (angularTail k D.u)] with x hf hdy ht hc
    set r := angularWeight a δ ‖x‖*D.χ ‖x‖
    set f := r • J.full (angularTail k u x)
    rw [norming f]
    have hs : G.spectator f=D.formRep x := by
      rw [hf]
      simp only [f,ContinuousLinearMap.map_smul_of_tower,J.spec]
    have hd (i : Fin n) : G.dy i f=D.dy i x := by
      obtain ⟨f',hf'⟩ := hdy i
      have e1 : G.kinetic f'=localizedTail k D.u D.J (fun r => angularWeight a δ r*D.χ r) x := congrArg Prod.fst hf'
      have e2 : G.dy i f'=D.dy i x := congrArg Prod.snd hf'
      have same : f'=f := by
        apply (G.embed_inj.comp G.spec_inj : Function.Injective G.kinetic)
        change G.kinetic f'=G.kinetic f
        rw [e1]
        simp only [localizedTail]
        rw [hc,hJ,hu]
        rw [ht,← J.kinetic,Complex.coe_smul,← ContinuousLinearMap.map_smul_of_tower]
      rw [← same,e2]
    rw [hs]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hd i]
  rw [integral_congr_ae pt]
  have i1 := (memLp_two_iff_integrable_sq_norm D.form_mem.aestronglyMeasurable).mp D.form_mem
  have i2 : Integrable (fun x => ∑ i, ‖D.dy i x‖^2) μ :=
    integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq_norm (D.dy_mem i).aestronglyMeasurable).mp (D.dy_mem i)
  rw [integral_add i1 i2]
  rfl

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [TopologicalSpace.SeparableSpace H] in
theorem form_y_le_budget {k : ℕ} {a δ : ℝ} (G : AngularChartDomain F Q H n) (D : AngularEnergySection G.fibre k a δ) :
    D.formEnergy+D.yEnergy ≤ D.xSourceBudget := by
  have hx : 0≤D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0≤D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have ho : 0≤D.outerMass 1 := integral_nonneg fun _ => sq_nonneg _
  have ht : 0≤radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  change _ ≤ D.xEnergy+D.invEnergy+D.yEnergy+D.formEnergy+D.outerMass 1+_
  linarith

/-- A chart form centred at the origin: on a convex chart set containing `0` and of radius
`Rb`, the jets of order `1…N` bound the zeroth jet of `Fm − Fm(0)` by the mean value inequality. -/
theorem centred_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {U O : Set Phys}
    (openO : IsOpen O) (convO : Convex ℝ O) (OU : O ⊆ U) (zeroO : (0:Phys)∈O) {Rb : ℝ}
    (ballO : ∀ x∈O, ‖x‖≤Rb) (Fm : ConormalChartForm F U) {C₀ : ℝ} (hC₀ : 0≤C₀) (N : ℕ) (hN : 1≤N)
    (Fjet : ∀ j, 1≤j → j≤N → ∀ x∈O, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Fm.val y f h) x‖≤C₀*‖f‖*‖h‖) :
    (∀ f h, ContDiffOn ℝ N (fun x => (Fm.val x-Fm.val 0) f h) O) ∧
    ∀ j≤N, ∀ x∈O, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => (Fm.val y-Fm.val 0) f h) x‖≤(C₀*(1+|Rb|))*‖f‖*‖h‖ := by
  have e (f h : F) : (fun y => (Fm.val y-Fm.val 0) f h)=fun y => Fm.val y f h+(-(Fm.val 0 f h)) := by
    funext y; simp [sub_eq_add_neg]
  have sm (f h : F) : ContDiffOn ℝ ∞ (fun y => Fm.val y f h) O := (Fm.smooth f h).mono OU
  refine ⟨fun f h => ?_,fun j hj x hx f h => ?_⟩
  · rw [e]; exact ((sm f h).add contDiffOn_const).of_le (by exact_mod_cast le_top)
  · have hR : 0≤Rb := (norm_nonneg _).trans (ballO 0 zeroO)
    have hp : 0 ≤ C₀*‖f‖*‖h‖ := by positivity
    rw [e]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [norm_iteratedFDeriv_zero]
      have diff : ∀ y∈O, DifferentiableAt ℝ (fun y => Fm.val y f h) y := fun y hy =>
        ((sm f h).differentiableOn (by simp)).differentiableAt (openO.mem_nhds hy)
      have bnd : ∀ y∈O, ‖fderiv ℝ (fun y => Fm.val y f h) y‖ ≤ C₀*‖f‖*‖h‖ := fun y hy => by
        rw [← norm_iteratedFDeriv_one]; exact Fjet 1 le_rfl hN y hy f h
      have mv := convO.norm_image_sub_le_of_norm_fderiv_le diff bnd zeroO hx
      rw [sub_zero] at mv
      have hx' : ‖x‖ ≤ Rb := ballO x hx
      rw [abs_of_nonneg hR]
      calc ‖Fm.val x f h+-Fm.val 0 f h‖ = ‖Fm.val x f h-Fm.val 0 f h‖ := by rw [sub_eq_add_neg]
        _ ≤ C₀*‖f‖*‖h‖*‖x‖ := mv
        _ ≤ C₀*‖f‖*‖h‖*(1+Rb) := by gcongr; linarith
        _ = _ := by ring
    · have ca : ContDiffAt ℝ j (fun y => Fm.val y f h) x :=
        ((sm f h).contDiffAt (openO.mem_nhds hx)).of_le (by exact_mod_cast le_top)
      have cb : ContDiffAt ℝ j (fun _ : Phys => -(Fm.val 0 f h)) x := contDiffAt_const
      change ‖iteratedFDeriv ℝ j ((fun y => Fm.val y f h)+(fun _ => -(Fm.val 0 f h))) x‖ ≤ _
      rw [iteratedFDeriv_add_apply ca cb,iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,add_zero]
      calc _ ≤ C₀*‖f‖*‖h‖ := Fjet j hj1 hj x hx f h
        _ ≤ _ := by nlinarith [mul_nonneg hp (abs_nonneg Rb)]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Coefficient sources at the squared test.** A coefficient source differentiates the
chart form `Fm` (on the energy domain `F`) along a nonempty conormal word. If `Fm` moves `J ∘ J`
on the test to `J` on the test and `J₂` on the column up to an `x`-independent constant on `O`,
the source on a shorter column is bounded by the radial gain `R` times the localized masses of the
`J`-masked target and of the `J₂`-masked shorter column, plus the lower Taylor modes of the
shorter column. Only derivatives of order at least one of `Fm` enter (`centred_jets`). The
constant depends only on the word, the stage and the chart radius. The x-layer takes `J₂ := J`. -/
theorem graphTerm_coefficient_bound (w : List ConormalGenerator) (k : ℕ) (Rb : ℝ) :
    ∃ Dw : ℝ, 0≤Dw ∧ ∀ {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {N : ℕ} (E : F →L[ℂ] H) (C : ConormalChartColumns E N)
      {U O : Set Phys}, IsOpen O → Convex ℝ O → O ⊆ U → (0:Phys)∈O → (∀ x∈O, ‖x‖≤Rb) →
      ∀ {R : ℝ}, 0≤R → closedBall (0:Phys) R ⊆ O →
      ∀ (Fm : ConormalChartForm F U) (Z : ℝ) {C₀ : ℝ}, 0≤C₀ →
      (∀ j, 1≤j → j≤(max k 1+w.length) → ∀ x∈O, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Fm.val y f h) x‖≤C₀*‖f‖*‖h‖) →
      ∀ (J J₂ : F →L[ℂ] F), (∀ f h, ∃ c : ℂ, ∀ x∈O, Fm.val x (J (J f)) h=Fm.val x (J f) (J₂ h)+c) →
      ∀ (s : ConormalWordSource), s.kind=.coefficient w → 0<w.length →
      ∀ {a ε δ : ℝ}, 0≤a → ε<1/4 → 0<δ → (k=0 ∨ a=angularExponent k ε) →
      ∀ (χ : ℝ → ℝ), MemLp (fun x : Phys => χ ‖x‖) (⊤ : ENNReal) μ → (∀ r>R, χ r=0) →
      ∀ (u : Lp F 2 μ) (t : ProductChartGraph 3 F H),
      (⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • J (J (angularTail k u x))) →
      let Ht := ∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J (angularTail k u x)‖^2
      let Hs := ∫ x : Phys, ‖(angularWeight a δ ‖x‖*χ ‖x‖) • J₂ (angularTail k (C.column s.column) x)‖^2
      let low := ∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*
        ‖χ ‖x‖ • J₂ (angularProj d.val (C.column s.column) x)‖^2
      ‖C.graphTerm Fm Z s t‖ ≤ |s.factor| * ((Dw*C₀)*R*Real.sqrt Ht*Real.sqrt Hs +
        ((k:ℝ)*(Dw*C₀))*Real.sqrt Ht*Real.sqrt low) := by
  obtain ⟨Dw,hDw,incr⟩ := exists_conormal_word_increment w k Rb
  refine ⟨Dw*(1+|Rb|),mul_nonneg hDw (by positivity),?_⟩
  intro F H _ _ _ _ _ _ _ N E C U O openO convO OU zeroO ballO R hR inside Fm Z C₀ hC₀ Fjet J J₂ comm s hk hw a ε δ ha he
    hδ stage χ hχ outside u t test Ht Hs low
  rcases s with ⟨c,kind,col⟩
  change kind=_ at hk
  subst hk
  have centred := centred_jets openO convO OU zeroO ballO Fm hC₀ (max k 1+w.length)
    ((le_max_right k 1).trans (Nat.le_add_right _ _)) Fjet
  obtain ⟨Bw,row0⟩ := incr openO zeroO ballO (fun x => Fm.val x-Fm.val 0) (mul_nonneg hC₀ (by positivity))
    (fun h => by simp [h] at hw) centred.1 centred.2
  have row : ∀ x∈O, ∀ f h, Bw.val x f h=conormalScalarWord w (fun y => Fm.val y f h) x := by
    intro x hx f h
    rw [row0 x hx]
    obtain ⟨g,v,rfl⟩ : ∃ g v, w=g::v := by
      cases w with
      | nil => simp at hw
      | cons g v => exact ⟨g,v,rfl⟩
    have e : (fun y => (Fm.val y-Fm.val 0) f h)=fun y => Fm.val y f h+(-(Fm.val 0 f h)) := by
      funext y; simp [sub_eq_add_neg]
    rw [e,conormalScalarWord_nonempty_add_const]
  let P0 : AngularChartIncrement F O k 0 :=
    ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => contDiffOn_const,fun j _ x _ f h => by simp⟩
  obtain ⟨g,v,rfl⟩ : ∃ g v, w=g::v := by
    cases w with
    | nil => simp at hw
    | cons g v => exact ⟨g,v,rfl⟩
  have commB : ∀ x∈O, ∀ f h, (Bw.val x+P0.val x) ((J.comp J) f) h=(Bw.val x+P0.val x) (J f) (J₂ h) := by
    intro x hx f h
    obtain ⟨cc,hcc⟩ := comm f h
    change Bw.val x (J (J f)) h+0=Bw.val x (J f) (J₂ h)+0
    rw [row x hx,row x hx,add_zero,add_zero,conormalScalarWord_congrOn openO (g::v) (fun y hy => hcc y hy) x hx,
      conormalScalarWord_nonempty_add_const]
  have bound := angular_mixed_form_source₂ k openO hR inside ha he hδ stage le_rfl
    (mul_nonneg hDw (mul_nonneg hC₀ (by positivity)))
    (le_refl (0:ℝ)) 0 (fun f h => by simp) Bw P0 J J₂ (J.comp J) (fun f h => rfl) commB χ hχ outside t.1 u
    (C.column col) test
  have off : ∀ᵐ x ∂μ, x∉O → t.1 x=0 := by
    filter_upwards [test] with x hx out
    have hr : R<‖x‖ := lt_of_not_ge fun h => out (inside (mem_closedBall_zero_iff.mpr h))
    rw [hx,outside _ hr]
    simp
  have integrand : (fun x => conormalScalarWord (g::v) (fun y => Fm.val y (t.1 x) (C.column col x)) x) =ᵐ[μ]
      fun x => ((0 : F →L⋆[ℂ] F →L[ℂ] ℂ)+(Bw.val x+P0.val x)) (t.1 x) (C.column col x) := by
    filter_upwards [off] with x h3
    have e : ((0 : F →L⋆[ℂ] F →L[ℂ] ℂ)+(Bw.val x+P0.val x))=Bw.val x := by
      ext f h
      simp [P0]
    rw [e]
    by_cases hx : x∈O
    · rw [row x hx]
    · rw [h3 hx]
      simp [conormalScalarWord_zero_fun]
  change ‖c • (∫ x : Phys, conormalScalarWord (g::v) (fun y => Fm.val y (t.1 x) (C.column col x)) x)‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,integral_congr_ae integrand]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  have eD : Dw*(C₀*(1+|Rb|))=Dw*(1+|Rb|)*C₀ := by ring
  refine bound.trans (le_of_eq ?_)
  simp only [zero_add,add_zero]
  rw [eD]

/-- The coefficient-word constant attached to a source (zero for tag and pole sources). -/
def sourceWordConst (k : ℕ) (Rb : ℝ) (s : ConormalWordSource) : ℝ :=
  match s.kind with
  | .coefficient w => (graphTerm_coefficient_bound w k Rb).choose
  | _ => 0

theorem sourceWordConst_nonneg (k : ℕ) (Rb : ℝ) (s : ConormalWordSource) : 0 ≤ sourceWordConst k Rb s := by
  unfold sourceWordConst
  rcases s with ⟨c,kind,col⟩
  cases kind with
  | tag => exact le_rfl
  | pole => exact le_rfl
  | coefficient w => exact (graphTerm_coefficient_bound w k Rb).choose_spec.1

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **The x-word source at the squared test (2B.S).** For an x-word column, the whole source
`Σ graphTerm` at the squared localized test `t` is bounded by a constant depending only on the
word, the stage and the chart radius, times `(1+C₀)`, times the square root of the target's
x-source budget, times the square root of the summed x-source budgets of the same-pad sections
of the shorter columns and of their lower slots. The chart form `Fm` lives on the energy domain;
its jets are bounded by `C₀` on `O`, and it commutes with the mask up to a constant. -/
theorem word_source_bound (word : List ConormalGenerator) (k : ℕ) {a Zmax Rb : ℝ} (ha : 0≤a)
    (hab : a<(k:ℝ)+1/2) (hZmax : 0≤Zmax) (hRb : 0≤Rb) :
    ∃ Kw : ℝ, 0≤Kw ∧ ∀ {F Q H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {n N : ℕ} (G : AngularChartDomain F Q H n) (J : G.Mask) (C : ConormalChartColumns G.kinetic N),
      word.length≤N → (∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2) →
      ∀ {U O : Set Phys}, IsOpen O → Convex ℝ O → O ⊆ U → (0:Phys)∈O → (∀ x∈O, ‖x‖≤Rb) →
      ∀ {R : ℝ}, 0≤R → R≤Rb → closedBall (0:Phys) R ⊆ O →
      ∀ (Fm : ConormalChartForm F U) (Z : ℝ), |Z|≤Zmax → ∀ {C₀ : ℝ}, 0≤C₀ →
      (∀ j, 1≤j → j≤(max k 1+word.length) → ∀ x∈O, ∀ f h,
        ‖iteratedFDeriv ℝ j (fun y => Fm.val y f h) x‖≤C₀*‖f‖*‖h‖) →
      (∀ f h, ∃ c : ℂ, ∀ x∈O, Fm.val x (J.full (J.full f)) h=Fm.val x (J.full f) (J.full h)+c) →
      ∀ {ε δ : ℝ}, ε<1/4 → 0<δ → (k=0 ∨ a=angularExponent k ε) →
      ∀ (D : AngularEnergySection G.fibre k a δ), D.J=J.value →
      ContDiff ℝ ∞ (fun x : Phys => D.χ ‖x‖) → HasCompactSupport (fun x : Phys => D.χ ‖x‖) →
      (∀ r>0, DifferentiableAt ℝ D.χ r) → Measurable D.χ → (∀ r>R, D.χ r=0) →
      ∀ (u : Lp F 2 μ), D.u=G.kinetic.compLp u →
      (D.formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖) • J.form (G.spectator (angularTail k u x))) →
      ∀ (P : List ConormalGenerator → AngularEnergySection G.fibre k a δ)
        (Pl : List ConormalGenerator → ∀ d : Fin k, AngularEnergySection G.fibre d (angularExponent d ε) δ),
      (∀ s∈conormalWordSources word, (P s.column).χ=D.χ ∧ (P s.column).J=J.value ∧
        (P s.column).u=G.kinetic.compLp (C.column s.column) ∧
        ((P s.column).formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖) •
          J.form (G.spectator (angularTail k (C.column s.column) x))) ∧
        ∀ d, (Pl s.column d).χ=D.χ ∧ (Pl s.column d).J=J.value ∧
          (Pl s.column d).u=G.kinetic.compLp (C.column s.column) ∧
          ((Pl s.column d).formRep =ᵐ[μ] fun x => (angularWeight (angularExponent d ε) δ ‖x‖*D.χ ‖x‖) •
            J.form (G.spectator (angularTail d (C.column s.column) x)))) →
      ∀ (t : ProductChartGraph 3 F H) {dom : F → Prop}, t∈productChartCore G.kinetic O dom →
      (⇑t.1 =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • J.full (J.full (angularTail k u x))) →
      ‖((conormalWordSources word).map (fun s => C.graphTerm Fm Z s t)).sum‖ ≤
        Kw*(1+C₀)*Real.sqrt D.xSourceBudget*
          Real.sqrt ((conormalWordSources word).map (fun s => (P s.column).xSourceBudget+
            ∑ d, (Pl s.column d).xSourceBudget)).sum := by
  obtain ⟨Cu,hCu,tp⟩ := graphTerm_tagPole_budget.{0,0,0} k ha hab hZmax
  let c := fun s : ConormalWordSource => |s.factor| * (Cu+sourceWordConst k Rb s*(Rb+k))
  have hc (s : ConormalWordSource) : 0≤c s :=
    mul_nonneg (abs_nonneg _) (add_nonneg hCu (mul_nonneg (sourceWordConst_nonneg k Rb s) (by positivity)))
  refine ⟨((conormalWordSources word).map c).sum,List.sum_nonneg (by simp [hc]),?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ n N G J C hN norming U O openO convO OU zeroO ballO R hR hRR inside Fm Z hZ C₀ hC₀
    Fjet commF ε δ he hδ stage D hDJ smooth compact diff hχm hout u hDu hDForm P Pl hyp t dom ht ttest
  let X := D.xSourceBudget
  let Y := fun s : ConormalWordSource => (P s.column).xSourceBudget+∑ d, (Pl s.column d).xSourceBudget
  have hX : 0≤X := (budget_nonneg G D).1
  have hY (s : ConormalWordSource) : 0≤Y s :=
    add_nonneg (budget_nonneg G (P s.column)).1 (Finset.sum_nonneg fun d _ => (budget_nonneg G (Pl s.column d)).1)
  have hχmem : MemLp (fun x : Phys => D.χ ‖x‖) (⊤ : ENNReal) μ := smooth.continuous.memLp_top_of_hasCompactSupport compact volume
  have ktest : ⇑(G.kinetic.compLp t.1) =ᵐ[μ] fun x =>
      (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x)) := by
    filter_upwards [G.kinetic.coeFn_compLp t.1,ttest,kinetic_tail_ae G k u] with x h1 h2 h3
    rw [h1,h2,hDJ,hDu,h3,← J.squared_kinetic,ContinuousLinearMap.comp_apply]
    exact G.kinetic.map_smul_of_tower _ _
  have Ht : (∫ x : Phys, ‖(angularWeight a δ ‖x‖*D.χ ‖x‖) • J.full (angularTail k u x)‖^2) ≤ X := by
    rw [fullMass_eq G J norming D u hDu hDJ hDForm]; exact form_y_le_budget G D
  have per : ∀ s∈conormalWordSources word, ‖C.graphTerm Fm Z s t‖ ≤
      (c s*(1+C₀))*Real.sqrt X*Real.sqrt (Y s) := by
    intro s hs
    obtain ⟨hPχ,hPJ,hPu,hPform,hPl⟩ := hyp s hs
    have hlen : s.column.length<N := (conormalWordSources_shorter word s hs).trans_le hN
    have L0 : 0≤∑ d, (Pl s.column d).xSourceBudget := Finset.sum_nonneg fun d _ => (budget_nonneg G (Pl s.column d)).1
    have sY0 := Real.sqrt_nonneg (Y s)
    have sX0 := Real.sqrt_nonneg X
    have bY : Real.sqrt (P s.column).xSourceBudget≤Real.sqrt (Y s) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right L0)
    have C1 : 1≤1+C₀ := by linarith
    rcases s with ⟨cf,kind,col⟩
    cases kind with
    | tag =>
      have b := tp G C Fm Z hZ ⟨cf,.tag,col⟩ hlen (Or.inl rfl) hδ D (P col) hPχ (hPJ.trans hDJ.symm) smooth
        compact diff hPu t ht ktest
      have cs : c ⟨cf,.tag,col⟩=|cf| * Cu := by simp [c,sourceWordConst]
      rw [cs]
      refine b.trans ?_
      have m : Cu*Real.sqrt D.xSourceBudget*Real.sqrt (P col).xSourceBudget≤Cu*Real.sqrt X*Real.sqrt (Y ⟨cf,.tag,col⟩) := by
        gcongr
      calc |cf| * (Cu*Real.sqrt D.xSourceBudget*Real.sqrt (P col).xSourceBudget)
          ≤ |cf| * (Cu*Real.sqrt X*Real.sqrt (Y ⟨cf,.tag,col⟩)) := mul_le_mul_of_nonneg_left m (abs_nonneg _)
        _ ≤ |cf| * (Cu*Real.sqrt X*Real.sqrt (Y ⟨cf,.tag,col⟩))*(1+C₀) :=
          le_mul_of_one_le_right (by positivity) C1
        _ = _ := by ring
    | pole =>
      have b := tp G C Fm Z hZ ⟨cf,.pole,col⟩ hlen (Or.inr rfl) hδ D (P col) hPχ (hPJ.trans hDJ.symm) smooth
        compact diff hPu t ht ktest
      have cs : c ⟨cf,.pole,col⟩=|cf| * Cu := by simp [c,sourceWordConst]
      rw [cs]
      refine b.trans ?_
      have m : Cu*Real.sqrt D.xSourceBudget*Real.sqrt (P col).xSourceBudget≤Cu*Real.sqrt X*Real.sqrt (Y ⟨cf,.pole,col⟩) := by
        gcongr
      calc |cf| * (Cu*Real.sqrt D.xSourceBudget*Real.sqrt (P col).xSourceBudget)
          ≤ |cf| * (Cu*Real.sqrt X*Real.sqrt (Y ⟨cf,.pole,col⟩)) := mul_le_mul_of_nonneg_left m (abs_nonneg _)
        _ ≤ |cf| * (Cu*Real.sqrt X*Real.sqrt (Y ⟨cf,.pole,col⟩))*(1+C₀) :=
          le_mul_of_one_le_right (by positivity) C1
        _ = _ := by ring
    | coefficient w =>
      obtain ⟨hw0,hwl⟩ := conormalWordSources_order word _ hs w rfl
      have spec := (graphTerm_coefficient_bound w k Rb).choose_spec
      set Dw := (graphTerm_coefficient_bound w k Rb).choose with hDw
      have Dw0 : 0≤Dw := spec.1
      have mono : max k 1+w.length ≤ max k 1+word.length := by simp at hwl ⊢; omega
      have b := spec.2 G.kinetic C openO convO OU zeroO ballO hR inside Fm Z hC₀
        (fun j hj1 hj => Fjet j hj1 (hj.trans mono))
        J.full J.full commF ⟨cf,.coefficient w,col⟩ rfl hw0 ha he hδ stage D.χ hχmem hout u t ttest
      dsimp only at b
      have Hs : (∫ x : Phys, ‖(angularWeight a δ ‖x‖*D.χ ‖x‖) • J.full (angularTail k (C.column col) x)‖^2) ≤
          Y ⟨cf,.coefficient w,col⟩ := by
        have e := fullMass_eq G J norming (P col) (C.column col) hPu hPJ (by rw [hPχ]; exact hPform)
        rw [hPχ] at e
        rw [e]
        exact (form_y_le_budget G (P col)).trans (le_add_of_nonneg_right L0)
      have low : (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*
          ‖D.χ ‖x‖ • J.full (angularProj d.val (C.column col) x)‖^2) ≤ Y ⟨cf,.coefficient w,col⟩ := by
        refine (lower_le_fullMass J.full (C.column col) D.χ hχm hχmem he hδ k).trans ?_
        refine le_trans ?_ (le_add_of_nonneg_left (budget_nonneg G (P col)).1)
        apply Finset.sum_le_sum
        intro d _
        obtain ⟨hlχ,hlJ,hlu,hlform⟩ := hPl d
        have e := fullMass_eq G J norming (Pl col d) (C.column col) hlu hlJ (by rw [hlχ]; exact hlform)
        rw [hlχ] at e
        rw [e]
        exact form_y_le_budget G (Pl col d)
      have cs : c ⟨cf,.coefficient w,col⟩=|cf| * (Cu+Dw*(Rb+k)) := by simp [c,sourceWordConst,hDw]
      rw [cs]
      refine b.trans ?_
      have DC : 0≤Dw*C₀ := mul_nonneg Dw0 hC₀
      have a1 := Real.sqrt_le_sqrt Ht
      have a2 := Real.sqrt_le_sqrt Hs
      have a3 := Real.sqrt_le_sqrt low
      set sX := Real.sqrt X
      set sY := Real.sqrt (Y ⟨cf,.coefficient w,col⟩)
      have m1 : (Dw*C₀)*R*Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*D.χ ‖x‖) • J.full (angularTail k u x)‖^2)*
          Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*D.χ ‖x‖) • J.full (angularTail k (C.column col) x)‖^2) ≤
          (Dw*C₀)*Rb*sX*sY := by gcongr
      have m2 : ((k:ℝ)*(Dw*C₀))*Real.sqrt (∫ x : Phys, ‖(angularWeight a δ ‖x‖*D.χ ‖x‖) • J.full (angularTail k u x)‖^2)*
          Real.sqrt (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*
            ‖D.χ ‖x‖ • J.full (angularProj d.val (C.column col) x)‖^2) ≤ ((k:ℝ)*(Dw*C₀))*sX*sY := by gcongr
      have q : 0 ≤ sX*sY := by positivity
      have m3 : (Dw*C₀)*Rb*sX*sY+((k:ℝ)*(Dw*C₀))*sX*sY ≤ (Cu+Dw*(Rb+k))*(1+C₀)*sX*sY := by
        have e : (Dw*C₀)*Rb*sX*sY+((k:ℝ)*(Dw*C₀))*sX*sY=(Dw*(Rb+k)*C₀)*(sX*sY) := by ring
        have e2 : (Cu+Dw*(Rb+k))*(1+C₀)*sX*sY=((Cu+Dw*(Rb+k))*(1+C₀))*(sX*sY) := by ring
        rw [e,e2]
        apply mul_le_mul_of_nonneg_right _ q
        have r0 : 0≤Dw*(Rb+k) := mul_nonneg Dw0 (by positivity)
        nlinarith
      calc _ ≤ |cf| * ((Dw*C₀)*Rb*sX*sY+((k:ℝ)*(Dw*C₀))*sX*sY) :=
            mul_le_mul_of_nonneg_left (add_le_add m1 m2) (abs_nonneg _)
        _ ≤ |cf| * ((Cu+Dw*(Rb+k))*(1+C₀)*sX*sY) := mul_le_mul_of_nonneg_left m3 (abs_nonneg _)
        _ = _ := by ring
  refine (list_sum_norm_le _ _ _ per).trans ?_
  refine (list_sum_sqrt_le _ (fun s => c s*(1+C₀)) Y X (fun s _ => mul_nonneg (hc s) (by linarith))
    (fun s _ => hY s)).trans (le_of_eq ?_)
  rw [List.sum_map_mul_right]

end ConormalChartColumns

end ThermalCrystals.Ground.ColumnEngine
