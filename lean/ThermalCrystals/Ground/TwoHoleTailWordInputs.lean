import ThermalCrystals.Ground.TwoHoleTailWordStep
import ThermalCrystals.Ground.GenericConormalOriginalWordEquation
import ThermalCrystals.Ground.GenericConormalMaskedWord
import ThermalCrystals.Ground.GenericConormalSourceOrders

/-!
# Inputs of the word step from a chart form and the native row

The word step `angular_energy_word_step` takes three inputs about the chart form and the column
family. This file derives them from the data the physical chart provides (the x-layer uses them
in `xword_pad_assembly_orders`):

* `ChartForm.form_jets_of_chart`: if the complete chart form agrees on an open set with the full
  form of a primitive chart form of degree `k'`, its jets of orders `1…k'` are bounded by
  `C₁+C₂` (the frozen part is constant), measured in the energy norm when the spectator is a
  contraction;
* `ChartForm.form_comm_of_chart`: the same form commutes with the mask up to an `x`-independent
  constant (the frozen part), by the primitive multiplication law;
* `ConormalChartColumns.masked_word_row`: a homogeneous row of the root column on a set of test
  vectors gives, at every word, the row whose right side is the sum of the shorter-column sources
  of the varying form.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The transported source of the zero functional vanishes. -/
theorem conormalTransportedSource_zero {P : Type*} (word : List ConormalGenerator) (φ : Phys → ℝ) (a : P) :
    conormalTransportedSource (fun _ _ => (0:ℂ)) word φ a=0 := by
  induction word generalizing φ with
  | nil => rfl
  | cons V w ih => simp [conormalTransportedSource,ih]

namespace AngularChartDomain.Mask.ChartForm

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n k m : ℕ} {G : AngularChartDomain F Q H n} {J : G.Mask}
  {V : Set Phys} {σ C₁ C₂ : ℝ}

omit [CompleteSpace F] [CompleteSpace Q] in
theorem full_apply (A : J.ChartForm V k m σ C₁ C₂) (x : Phys) (f h : F) :
    A.full x f h=A.frozen (G.spectator f) (G.spectator h)+
      (A.spec x (G.spectator f) (G.spectator h)+A.pair x (G.spectator f) (G.spectator h)) := by
  simp [full,action,ContinuousLinearMap.bilinearComp_apply]

omit [CompleteSpace F] [CompleteSpace Q] in
/-- Jets of orders `1…k` of the full form of a primitive chart form. -/
theorem full_jet (A : J.ChartForm V k m σ C₁ C₂) {O : Set Phys} (openO : IsOpen O) (OV : O ⊆ V)
    {j : ℕ} (hj1 : 1≤j) (hj : j≤k) {x : Phys} (hx : x∈O) (f h : F) :
    ‖iteratedFDeriv ℝ j (fun y => A.full y f h) x‖ ≤ (C₁+C₂)*‖G.spectator f‖*‖G.spectator h‖ := by
  set p := G.spectator f
  set q := G.spectator h
  have e : (fun y => A.full y f h)=(fun _ => A.frozen p q)+((fun y => A.spec y p q)+(fun y => A.pair y p q)) := by
    funext y; simp only [full_apply,Pi.add_apply,p,q]
  have hs : ContDiffAt ℝ j (fun y => A.spec y p q) x :=
    (((A.spec_smooth p q).mono OV).contDiffAt (openO.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hp : ContDiffAt ℝ j (fun y => A.pair y p q) x :=
    (((A.pair_smooth p q).mono OV).contDiffAt (openO.mem_nhds hx)).of_le (by exact_mod_cast hj)
  have hc : ContDiffAt ℝ j (fun _ : Phys => A.frozen p q) x := contDiffAt_const
  have hsp : ContDiffAt ℝ j ((fun y => A.spec y p q)+(fun y => A.pair y p q)) x := hs.add hp
  rw [e,iteratedFDeriv_add_apply hc hsp,iteratedFDeriv_add_apply hs hp,
    iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,zero_add]
  calc _ ≤ ‖iteratedFDeriv ℝ j (fun y => A.spec y p q) x‖+‖iteratedFDeriv ℝ j (fun y => A.pair y p q) x‖ :=
        norm_add_le _ _
    _ ≤ C₁*‖p‖*‖q‖+C₂*‖p‖*‖q‖ := add_le_add (A.spec_bound j hj x (OV hx) p q) (A.pair_bound j hj x (OV hx) p q)
    _ = _ := by ring

omit [CompleteSpace F] [CompleteSpace Q] in
/-- A chart form agreeing on an open set with a primitive chart form of degree `k` has jets of
orders `1…k` bounded by `C₁+C₂` in the energy norm, when the spectator is a contraction. -/
theorem form_jets_of_chart (A : J.ChartForm V k m σ C₁ C₂) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (contract : ∀ f, ‖G.spectator f‖≤‖f‖) {U O : Set Phys} (openO : IsOpen O) (OV : O ⊆ V)
    (F₀ : ConormalChartForm F U) (same : ∀ x∈O, F₀.val x=A.full x) :
    ∀ j, 1≤j → j≤k → ∀ x∈O, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => F₀.val y f h) x‖≤(C₁+C₂)*‖f‖*‖h‖ := by
  intro j hj1 hj x hx f h
  have ev : (fun y => F₀.val y f h)=ᶠ[nhds x] fun y => A.full y f h :=
    Filter.mem_of_superset (openO.mem_nhds hx) fun y hy => by simp only [mem_ofPred_eq,same y hy]
  rw [(ev.iteratedFDeriv ℝ j).self_of_nhds]
  have hC : 0≤C₁+C₂ := add_nonneg hc₁ hc₂
  calc _ ≤ (C₁+C₂)*‖G.spectator f‖*‖G.spectator h‖ := A.full_jet openO OV hj1 hj hx f h
    _ ≤ _ := by gcongr <;> exact contract _

omit [CompleteSpace F] [CompleteSpace Q] in
/-- The same chart form commutes with the mask up to an `x`-independent constant. -/
theorem form_comm_of_chart (A : J.ChartForm V k m σ C₁ C₂) {U O : Set Phys} (OV : O ⊆ V)
    (F₀ : ConormalChartForm F U) (same : ∀ x∈O, F₀.val x=A.full x) :
    ∀ f h, ∃ c : ℂ, ∀ x∈O, F₀.val x (J.full (J.full f)) h=F₀.val x (J.full f) (J.full h)+c := by
  intro f h
  set p := G.spectator f
  set q := G.spectator h
  refine ⟨A.frozen (J.form (J.form p)) q-A.frozen (J.form p) (J.form q),fun x hx => ?_⟩
  have mul := A.multiply x (OV hx) p q
  simp only [add_apply] at mul
  rw [same x hx,full_apply,full_apply,J.spec,J.spec,J.spec]
  linear_combination mul

omit [CompleteSpace F] [CompleteSpace Q] in
/-- A primitive chart form restricts to any smaller set (the generic twin of `ChartForm.restrict`,
which lives in a physical module). -/
def mono (A : J.ChartForm V k m σ C₁ C₂) {O : Set Phys} (OV : O ⊆ V) : J.ChartForm O k m σ C₁ C₂ where
  frozen := A.frozen
  spec := A.spec
  pair := A.pair
  spec_smooth f h := (A.spec_smooth f h).mono OV
  pair_smooth f h := (A.pair_smooth f h).mono OV
  spec_bound j hj x hx := A.spec_bound j hj x (OV hx)
  pair_bound j hj x hx := A.pair_bound j hj x (OV hx)
  multiply x hx := A.multiply x (OV hx)
  derivative := A.derivative
  ims x hx := A.ims x (OV hx)
  coercive x hx := A.coercive x (OV hx)

omit [CompleteSpace F] [CompleteSpace Q] in
@[simp] theorem mono_full (A : J.ChartForm V k m σ C₁ C₂) {O : Set Phys} (OV : O ⊆ V) (x : Phys) :
    (A.mono OV).full x=A.full x := rfl

omit [CompleteSpace F] [CompleteSpace Q] in
@[simp] theorem mono_derivative (A : J.ChartForm V k m σ C₁ C₂) {O : Set Phys} (OV : O ⊆ V) :
    (A.mono OV).derivative=A.derivative := rfl

end AngularChartDomain.Mask.ChartForm

namespace ConormalChartColumns

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [CompleteSpace H] in
/-- The physical sources of a word do not see a constant added to the chart form. -/
theorem terms_addConstant {E : Q →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) {U : Set Phys}
    (F : ConormalChartForm Q U) (ho : IsOpen U) (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (Z : ℝ) (word : List ConormalGenerator)
    (φ : Phys → ℝ) (a : Q) :
    ((conormalWordSources word).map (fun s => C.term (F.addConstant ho B) Z s φ a)).sum =
      ((conormalWordSources word).map (fun s => C.term F Z s φ a)).sum := by
  refine congrArg List.sum (List.map_congr_left ?_)
  rintro ⟨c,k,col⟩ hs
  cases k with
  | tag => rfl
  | pole => rfl
  | coefficient v =>
    have hv := (conormalWordSources_order word _ hs v rfl).1
    cases v with
    | nil => cases hv
    | cons g v =>
      change c • (∫ x : Phys, φ x • conormalScalarWord (g::v)
        (fun y => F.val y a (C.column col x)+B a (C.column col x)) x)=_
      apply congrArg (c • ·) (integral_congr_ae _)
      exact .of_forall fun x => by dsimp only; rw [conormalScalarWord_nonempty_add_const]

/-- **The masked word row.** A homogeneous row of the root column, on the test vectors of a
predicate `D`, gives at every word the row whose right side is the sum of the shorter-column
sources of the varying chart form. -/
theorem masked_word_row {E : Q →L[ℂ] H} (inj : Function.Injective E) {N : ℕ} (C : ConormalChartColumns E N)
    {U : Set Phys} (ho : IsOpen U) {R : ℝ} (ball : ∀ x∈U, ‖x‖≤R) (Z : ℝ) (F₀ : ConormalChartForm Q U)
    (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (D : Q → Prop)
    (row : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ f, D f →
      tagFormRow E Z (F₀.addConstant ho B).val (C.column []) φ f=0)
    (word : List ConormalGenerator) (legal : word.length≤N) :
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ f, D f →
      tagFormRow E Z (F₀.addConstant ho B).val (C.column word) φ f =
        ((conormalWordSources word).map (fun s => C.term F₀ Z s φ f)).sum := by
  intro φ hs hc hu f hf
  have eq := C.original_word_equation inj ho ball Z (F₀.addConstant ho B)
    (fun φ a => tagFormRow E Z (F₀.addConstant ho B).val (C.column []) φ a) (fun _ _ _ _ _ => rfl) word legal
    φ hs hc hu f
  have tz : conormalTransportedSource (fun φ a => tagFormRow E Z (F₀.addConstant ho B).val (C.column []) φ a)
      word φ f=0 := by
    rw [conormalTransportedSource_local D (T:=fun _ _ => (0:ℂ)) (fun φ hs hc hu f hf => row φ hs hc hu f hf)
      word φ hs hc hu f hf,conormalTransportedSource_zero]
  dsimp only at eq
  rw [tz,zero_add,terms_addConstant] at eq
  exact eq

end ConormalChartColumns

end ThermalCrystals.Ground.ColumnEngine
