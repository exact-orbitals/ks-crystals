module

public import ThermalCrystals.Ground.ConormalColumnFormSource

/-! The mixed form source for a second-tag difference quotient is estimated with different masks on
the test and the column. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "μ" => (volume : Measure Phys)
local notation "V" => Lp Q 2 μ
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- **Two-mask mixed coefficient source.** The target is masked by `J₁` and the column by
`J₂`: the held and incremental forms satisfy
`A (B f) h = A (J₁ f) (J₂ h)`. -/
theorem angular_mixed_form_source [TopologicalSpace.SeparableSpace Q] (k : ℕ) {U : Set Phys} (ho : IsOpen U)
    {R : ℝ} (hR : 0≤R) (inside : closedBall (0:Phys) R ⊆ U)
    {a ε δ C₀ C₁ C₂ : ℝ} (ha : 0≤a) (he : ε<1/4) (hδ : 0<δ) (stage : k=0 ∨ a=angularExponent k ε)
    (hc₀ : 0≤C₀) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (frozen : Form) (cap₀ : ∀ f h, ‖frozen f h‖≤C₀*‖f‖*‖h‖)
    (S : AngularChartIncrement Q U k C₁) (P : AngularChartIncrement Q U k C₂)
    (J₁ J₂ B : Q →L[ℂ] Q) (comm₀ : ∀ f h, frozen (B f) h=frozen (J₁ f) (J₂ h))
    (comm : ∀ x∈U, ∀ f h, (S.val x+P.val x) (B f) h=(S.val x+P.val x) (J₁ f) (J₂ h))
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ∞ μ) (outside : ∀ r>R, χ r=0)
    (w t p : V) (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*χ ‖x‖)^2 • B (angularTail k t x)) :
    let g := fun r => angularWeight a δ r*χ r
    let H₁ := fun (x : Phys) => g ‖x‖ • J₁ (angularTail k t x)
    let H₂ := fun (x : Phys) => g ‖x‖ • J₂ (angularTail k p x)
    let low := ∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*
      ‖χ ‖x‖ • J₂ (angularProj d.val p x)‖^2
    ‖∫ x : Phys, (frozen+(S.val x+P.val x)) (w x) (p x)‖ ≤
      (C₀+(C₁+C₂)*R)*Real.sqrt (∫ x, ‖H₁ x‖^2)*Real.sqrt (∫ x, ‖H₂ x‖^2) +
      ((k:ℝ)*(C₁+C₂))*Real.sqrt (∫ x, ‖H₁ x‖^2)*Real.sqrt low := by
  intro g H₁ H₂ low
  let A := fun x => S.val x+P.val x
  let cap := C₀+(C₁+C₂)*R
  have hcap : 0≤cap := by dsimp [cap];positivity
  have m : MemLp (fun x : Phys => g ‖x‖) ∞ μ := (memLp_top_angularWeight ha hδ).mul hχ
  have hH₁ : MemLp H₁ 2 μ := m.smul (r:=2) (J₁.comp_memLp (angularTail k t))
  have hH₂ : MemLp H₂ 2 μ := m.smul (r:=2) (J₂.comp_memLp (angularTail k p))
  have off : ∀ᵐ x ∂μ, x∉U → w x=0 := by
    filter_upwards [test] with x hw hx
    simp [hw,outside _ (lt_of_not_ge fun h => hx (inside (mem_closedBall_zero_iff.mpr h)))]
  have allcap (x : Phys) (hx : x∈U) (f h : Q) : ‖A x f h‖ ≤ (C₁+C₂)*‖f‖*‖h‖ :=
    (norm_add_le _ _).trans ((add_le_add (S.bounded x hx f h) (P.bounded x hx f h)).trans_eq (by ring))
  have h := angular_original_form_split k frozen A ho.measurableSet
    (fun f h => (S.smooth f h).continuousOn.add (P.smooth f h).continuousOn) allcap w p
    (angularTail_fixed_of_radial k t w B (fun r => (g r)^2) test) off
  have small (x : Phys) (hx : ‖x‖≤R) (f h : Q) : ‖(frozen+A x) f h‖≤cap*‖f‖*‖h‖ := by
    have e := (norm_add_le _ _).trans (add_le_add (S.linear_bound ho inside x hx f h) (P.linear_bound ho inside x hx f h))
    change ‖frozen f h + (S.val x f h+P.val x f h)‖ ≤ _
    calc _ ≤ C₀*‖f‖*‖h‖+((C₁*‖x‖)*‖f‖*‖h‖+(C₂*‖x‖)*‖f‖*‖h‖) := (norm_add_le _ _).trans (add_le_add (cap₀ _ _) e)
         _ = (C₀+(C₁+C₂)*‖x‖)*‖f‖*‖h‖ := by ring
         _ ≤ _ := by dsimp [cap];gcongr
  have point : ∀ᵐ x ∂μ, ‖(frozen+A x) (w x) (angularTail k p x)‖ ≤ cap*(‖H₁ x‖*‖H₂ x‖) := by
    filter_upwards [test] with x ew
    change w x=(g ‖x‖)^2 • B (angularTail k t x) at ew
    by_cases hx : ‖x‖≤R
    · have mult (f h : Q) : (frozen+A x) (B f) h=(frozen+A x) (J₁ f) (J₂ h) := by
        simp only [add_apply];rw [comm₀,show A x (B f) h=A x (J₁ f) (J₂ h) from comm x (inside (mem_closedBall_zero_iff.mpr hx)) f h]
      have realLeft (L : Form) (r : ℝ) (a b : Q) : L (r • a) b=r • L a b := by simp [←Complex.coe_smul]
      rw [ew,realLeft,mult]
      dsimp only [H₁,H₂]
      have e := small x hx (H₁ x) (H₂ x)
      dsimp only [H₁,H₂] at e
      rw [realLeft,(frozen+A x) (J₁ (angularTail k t x)) |>.map_smul_of_tower,smul_smul,←sq] at e
      exact e.trans_eq (mul_assoc _ _ _)
    · simp [ew,H₁,H₂,g,outside _ (lt_of_not_ge hx)]
  have im := (hH₁.norm.integrable_mul hH₂.norm).const_mul cap
  have diag := (norm_integral_le_of_norm_le im point).trans
    ((le_of_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (angular_integral_cauchy hH₁.norm hH₂.norm
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)) hcap))
  have cross : ‖∑ d : Fin k, ∫ x : Phys, A x (w x) (angularProj d.val p x)‖ ≤
      ((k:ℝ)*(C₁+C₂))*Real.sqrt (∫ x, ‖H₁ x‖^2)*Real.sqrt low := by
    rcases stage with hz | eq
    · subst k;simp
    · subst a
      exact angular_mixed_offDiagonal S.val P.val k ho hR inside he hδ hc₁ hc₂
        (fun f q => (S.smooth f q).of_le (by exact le_max_left _ _))
        (fun f q => (P.smooth f q).of_le (by exact le_max_left _ _))
        (fun j hj => S.jet j (hj.trans (Nat.le_max_left _ _))) (fun j hj => P.jet j (hj.trans (Nat.le_max_left _ _)))
        J₁ J₂ B comm χ hχ outside w t p test
  change ‖∫ x : Phys, (frozen+A x) (w x) (p x)‖ ≤ _
  rw [h]
  apply (norm_add_le _ _).trans (add_le_add _ cross)
  simpa only [cap,mul_assoc] using diag

end ThermalCrystals.Ground.ColumnRegularity
