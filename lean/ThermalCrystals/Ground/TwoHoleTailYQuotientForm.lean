import ThermalCrystals.Ground.GenericConormalPhysicalFormSource

/-!
# The mixed form source with different masks on the two slots

The source of the y-difference quotient is the y-difference of the chart form. Under the cut-off
y-shift a spectator mask on the test slot moves to the shifted mask on the column slot, so the
mask identity of the source form reads `A (B f) h = A (J₁ f) (J₂ h)` with two different masks.
`angular_mixed_offDiagonal₂` and `angular_mixed_form_source₂` state the off-diagonal bound and the
coefficient source with two masks: the target is masked by `J₁`, the column by `J₂`, and the
lower Taylor modes of the column are measured with `J₂`.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "μ" => (volume : Measure Phys)
local notation "V" => Lp Q 2 μ
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- The mixed off-diagonal bound with the target masked by `J₁` and the column by `J₂`. -/
theorem angular_mixed_offDiagonal₂ [TopologicalSpace.SeparableSpace Q]
    (Bspec Bpair : Phys → Form) (k : ℕ) {U : Set Phys} (ho : IsOpen U)
    {R : ℝ} (hR : 0≤R) (inside : closedBall (0:Phys) R ⊆ U)
    {ε δ : ℝ} (he : ε<1/4) (hδ : 0<δ) {C₁ C₂ : ℝ} (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (s₁ : ∀ f h, ContDiffOn ℝ k (fun x => Bspec x f h) U)
    (s₂ : ∀ f h, ContDiffOn ℝ k (fun x => Bpair x f h) U)
    (b₁ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bspec y f h) x‖ ≤ C₁*‖f‖*‖h‖)
    (b₂ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bpair y f h) x‖ ≤ C₂*‖f‖*‖h‖)
    (J₁ J₂ B : Q →L[ℂ] Q)
    (mult : ∀ x∈U, ∀ f h, (Bspec x+Bpair x) (B f) h = (Bspec x+Bpair x) (J₁ f) (J₂ h))
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ∞ μ) (outside : ∀ r>R, χ r=0)
    (w target u : V) (test : ⇑w =ᵐ[μ] fun x => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖)^2 • B (angularTail k target x)) :
    let high := fun x : Phys => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖) • J₁ (angularTail k target x)
    let low := fun (d : Fin k) (x : Phys) => χ ‖x‖ • J₂ (angularProj d.val u x)
    ‖∑ d : Fin k, ∫ x : Phys, (Bspec x+Bpair x) (w x) (angularProj d.val u x)‖ ≤
      ((k:ℝ)*(C₁+C₂))*Real.sqrt (∫ x, ‖high x‖^2)*Real.sqrt
        (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 * ‖low d x‖^2) := by
  intro high low
  let a := angularExponent k ε
  let g := fun r => angularWeight a δ r * χ r
  have hn : 0≤a := by dsimp [a,angularExponent]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hg : MemLp (fun x : Phys => g ‖x‖) ∞ μ := (memLp_top_physicalAngularWeight hn hδ).mul hχ
  obtain ⟨v,hv,_⟩ := exists_radially_masked_modes k target J₁ g hg
  obtain ⟨y,_,hy⟩ := exists_radially_masked_modes k u J₂ χ hχ
  have supp (d : ℕ) (_ : d<k) : ∀ᵐ x ∂μ, R<‖x‖ → angularProj d y x=0 := by
    filter_upwards [hy d] with x hx larger
    rw [hx,outside _ larger,zero_smul]
  have bound := angular_chartForm_offDiagonal Bspec Bpair k ho hR inside he hδ hc₁ hc₂ s₁ s₂ b₁ b₂ v y supp
  have left (d : Fin k) : (∫ x : Phys, (Bspec x+Bpair x) (w x) (angularProj d.val u x)) =
      ∫ x : Phys, angularWeight a δ ‖x‖ • (Bspec x+Bpair x) (angularTail k v x) (angularProj d.val y x) := by
    apply integral_congr_ae
    filter_upwards [test,hv,hy d.val] with x ht hv' hy'
    by_cases mem : ‖x‖≤R
    · have hx := inside (mem_closedBall_zero_iff.mpr mem)
      have first (A : Form) (t : ℝ) (p q : Q) : A (t • p) q=t • A p q := by
        simp [←Complex.coe_smul]
      rw [ht,hv',hy',first,mult x hx,first,ContinuousLinearMap.map_smul_of_tower,smul_smul,smul_smul]
      congr 1
      dsimp only [g,a]
      ring
    · simp [ht,hv',g,outside _ (lt_of_not_ge mem)]
  have hi : (∫ x : Phys, ‖high x‖^2) = ∫ x : Phys, ‖angularTail k v x‖^2 :=
    integral_congr_ae (hv.symm.mono fun x e => congrArg (fun q : Q => ‖q‖^2) e)
  have l (d : Fin k) : (∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 * ‖low d x‖^2) =
      ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 * ‖angularProj d.val y x‖^2 :=
    integral_congr_ae ((hy d.val).symm.mono fun x e => congrArg (fun q : Q => (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*‖q‖^2) e)
  simp only [left,hi,l]
  exact bound

/-- **Two-mask mixed coefficient source.** The target is masked by `J₁` and the column by
`J₂`: the frozen and incremental forms satisfy
`A (B f) h = A (J₁ f) (J₂ h)`. -/
theorem angular_mixed_form_source₂ [TopologicalSpace.SeparableSpace Q] (k : ℕ) {U : Set Phys} (ho : IsOpen U)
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
  have m : MemLp (fun x : Phys => g ‖x‖) ∞ μ := (memLp_top_physicalAngularWeight ha hδ).mul hχ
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
      exact angular_mixed_offDiagonal₂ S.val P.val k ho hR inside he hδ hc₁ hc₂
        (fun f q => (S.smooth f q).of_le (by exact le_max_left _ _))
        (fun f q => (P.smooth f q).of_le (by exact le_max_left _ _))
        (fun j hj => S.jet j (hj.trans (Nat.le_max_left _ _))) (fun j hj => P.jet j (hj.trans (Nat.le_max_left _ _)))
        J₁ J₂ B comm χ hχ outside w t p test
  change ‖∫ x : Phys, (frozen+A x) (w x) (p x)‖ ≤ _
  rw [h]
  apply (norm_add_le _ _).trans (add_le_add _ cross)
  simpa only [cap,mul_assoc] using diag

end ThermalCrystals.Ground.ColumnEngine
