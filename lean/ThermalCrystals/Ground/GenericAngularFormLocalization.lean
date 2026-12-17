import ThermalCrystals.Ground.GenericAngularOriginalForm

/-! # Localizing both slots of the off-diagonal chart form -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "μ" => (volume : Measure Phys)
local notation "V" => Lp Q 2 μ
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- The same actual masked input supplies all its degree projections and its high tail.
Only a bound on the scalar multiplier in physical volume is used. -/
theorem exists_radially_masked_modes (k : ℕ) (u : V) (J : Q →L[ℂ] Q) (g : ℝ → ℝ)
    (hg : MemLp (fun x : Phys => g ‖x‖) ∞ μ) :
    ∃ z : V, (⇑(angularTail k z) =ᵐ[μ] fun x => g ‖x‖ • J (angularTail k u x)) ∧
      ∀ d : ℕ, ⇑(angularProj d z) =ᵐ[μ] fun x => g ‖x‖ • J (angularProj d u x) := by
  let p := J.compLp u
  let f := fun r => (g r : ℂ)
  have mem (y : V) : MemLp (fun x : Phys => f ‖x‖ • y x) 2 μ := by
    simp only [f,Complex.coe_smul]
    exact hg.smul (r:=2) (Lp.memLp y)
  let z := (mem p).toLp _
  have val : ⇑z =ᵐ[μ] fun x => g ‖x‖ • J (u x) := by
    filter_upwards [(mem p).coeFn_toLp,J.coeFn_compLp u] with x hx he
    change z x = f ‖x‖ • p x at hx
    rw [hx]
    simp only [p,f,Complex.coe_smul,he]
  have proj (d : ℕ) : ⇑(angularProj d z) =ᵐ[μ] fun x => g ‖x‖ • J (angularProj d u x) := by
    dsimp only [z]
    rw [angularProj_radial_smul d f p (mem p) (mem (angularProj d p))]
    filter_upwards [(mem (angularProj d p)).coeFn_toLp,J.coeFn_compLp (angularProj d u)] with x hx he
    simpa only [p,f,Complex.coe_smul,angularProj_compLp,he] using hx
  refine ⟨z,?_,proj⟩
  filter_upwards [ae_original_angular_split k u,ae_original_angular_split k z,val,
    ae_all_iff.mpr (fun d : Fin k => proj d.val)] with x bare masked hx low
  have scaled := congrArg (fun b : Q => g ‖x‖ • J b) bare
  simp only [map_add,map_sum,smul_add,Finset.smul_sum] at scaled
  rw [hx,scaled] at masked
  simp only [low] at masked
  exact add_right_cancel masked.symm

/-- Move the real spectator mask into both arguments of its genuine multiplying
chart form. The squared-test off-diagonal cost is estimated from the raw scalar
jets of both spectator and selected-pair increments, for the original unweighted
predecessor and an independent target with the same physical x cutoff in every lower degree. -/
theorem angular_mixed_offDiagonal [TopologicalSpace.SeparableSpace Q]
    (Bspec Bpair : Phys → Form) (k : ℕ) {U : Set Phys} (ho : IsOpen U)
    {R : ℝ} (hR : 0≤R) (inside : closedBall (0:Phys) R ⊆ U)
    {ε δ : ℝ} (he : ε<1/4) (hδ : 0<δ) {C₁ C₂ : ℝ} (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (s₁ : ∀ f h, ContDiffOn ℝ k (fun x => Bspec x f h) U)
    (s₂ : ∀ f h, ContDiffOn ℝ k (fun x => Bpair x f h) U)
    (b₁ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bspec y f h) x‖ ≤ C₁*‖f‖*‖h‖)
    (b₂ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bpair y f h) x‖ ≤ C₂*‖f‖*‖h‖)
    (J B : Q →L[ℂ] Q)
    (mult : ∀ x∈U, ∀ f h, (Bspec x+Bpair x) (B f) h = (Bspec x+Bpair x) (J f) (J h))
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ∞ μ) (outside : ∀ r>R, χ r=0)
    (w target u : V) (test : ⇑w =ᵐ[μ] fun x => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖)^2 • B (angularTail k target x)) :
    let high := fun x : Phys => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖) • J (angularTail k target x)
    let low := fun (d : Fin k) (x : Phys) => χ ‖x‖ • J (angularProj d.val u x)
    ‖∑ d : Fin k, ∫ x : Phys, (Bspec x+Bpair x) (w x) (angularProj d.val u x)‖ ≤
      ((k:ℝ)*(C₁+C₂))*Real.sqrt (∫ x, ‖high x‖^2)*Real.sqrt
        (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 * ‖low d x‖^2) := by
  intro high low
  let a := angularExponent k ε
  let g := fun r => angularWeight a δ r * χ r
  have hn : 0≤a := by dsimp [a,angularExponent]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hg : MemLp (fun x : Phys => g ‖x‖) ∞ μ := (memLp_top_physicalAngularWeight hn hδ).mul hχ
  obtain ⟨v,hv,_⟩ := exists_radially_masked_modes k target J g hg
  obtain ⟨y,_,hy⟩ := exists_radially_masked_modes k u J χ hχ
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

/-- Move the real spectator mask into both arguments of its genuine multiplying
chart form. The squared-test off-diagonal cost is estimated from the raw scalar
jets of both spectator and selected-pair increments, for the original unweighted
input u and the same physical x cutoff in every lower degree. -/
theorem angular_original_offDiagonal [TopologicalSpace.SeparableSpace Q]
    (Bspec Bpair : Phys → Form) (k : ℕ) {U : Set Phys} (ho : IsOpen U)
    {R : ℝ} (hR : 0≤R) (inside : closedBall (0:Phys) R ⊆ U)
    {ε δ : ℝ} (he : ε<1/4) (hδ : 0<δ) {C₁ C₂ : ℝ} (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (s₁ : ∀ f h, ContDiffOn ℝ k (fun x => Bspec x f h) U)
    (s₂ : ∀ f h, ContDiffOn ℝ k (fun x => Bpair x f h) U)
    (b₁ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bspec y f h) x‖ ≤ C₁*‖f‖*‖h‖)
    (b₂ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bpair y f h) x‖ ≤ C₂*‖f‖*‖h‖)
    (J B : Q →L[ℂ] Q)
    (mult : ∀ x∈U, ∀ f h, (Bspec x+Bpair x) (B f) h = (Bspec x+Bpair x) (J f) (J h))
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ∞ μ) (outside : ∀ r>R, χ r=0)
    (w u : V) (test : ⇑w =ᵐ[μ] fun x => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖)^2 • B (angularTail k u x)) :
    let high := fun x : Phys => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖) • J (angularTail k u x)
    let low := fun (d : Fin k) (x : Phys) => χ ‖x‖ • J (angularProj d.val u x)
    ‖∑ d : Fin k, ∫ x : Phys, (Bspec x+Bpair x) (w x) (angularProj d.val u x)‖ ≤
      ((k:ℝ)*(C₁+C₂))*Real.sqrt (∫ x, ‖high x‖^2)*Real.sqrt
        (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 * ‖low d x‖^2) :=
  angular_mixed_offDiagonal Bspec Bpair k ho hR inside he hδ hc₁ hc₂ s₁ s₂ b₁ b₂ J B mult χ hχ outside w u u test

/-- Difference between the complete original chart-form pairing and its diagonal
part. All integrals use the original squared test w, including its actual masks. -/
theorem angular_original_form_remainder [TopologicalSpace.SeparableSpace Q]
    (A₀ : Form) (Bspec Bpair : Phys → Form) (k : ℕ) {U : Set Phys} (ho : IsOpen U)
    {R : ℝ} (hR : 0≤R) (inside : closedBall (0:Phys) R ⊆ U)
    {ε δ : ℝ} (he : ε<1/4) (hδ : 0<δ) {C₁ C₂ : ℝ} (hc₁ : 0≤C₁) (hc₂ : 0≤C₂)
    (s₁ : ∀ f h, ContDiffOn ℝ k (fun x => Bspec x f h) U)
    (s₂ : ∀ f h, ContDiffOn ℝ k (fun x => Bpair x f h) U)
    (b₁ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bspec y f h) x‖ ≤ C₁*‖f‖*‖h‖)
    (b₂ : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => Bpair y f h) x‖ ≤ C₂*‖f‖*‖h‖)
    (J B : Q →L[ℂ] Q)
    (mult : ∀ x∈U, ∀ f h, (Bspec x+Bpair x) (B f) h = (Bspec x+Bpair x) (J f) (J h))
    (χ : ℝ → ℝ) (hχ : MemLp (fun x : Phys => χ ‖x‖) ∞ μ) (outside : ∀ r>R, χ r=0)
    (w u : V) (test : ⇑w =ᵐ[μ] fun x => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖)^2 • B (angularTail k u x)) :
    let high := fun x : Phys => (angularWeight (angularExponent k ε) δ ‖x‖*χ ‖x‖) • J (angularTail k u x)
    let low := fun (d : Fin k) (x : Phys) => χ ‖x‖ • J (angularProj d.val u x)
    ‖(∫ x : Phys, (A₀+(Bspec x+Bpair x)) (w x) (u x)) -
        ∫ x : Phys, (A₀+(Bspec x+Bpair x)) (w x) (angularTail k u x)‖ ≤
      ((k:ℝ)*(C₁+C₂))*Real.sqrt (∫ x, ‖high x‖^2)*Real.sqrt
        (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 * ‖low d x‖^2) := by
  intro high low
  let F := fun x => Bspec x+Bpair x
  let g := fun r => angularWeight (angularExponent k ε) δ r*χ r
  have fixed := angularTail_fixed_of_radial k u w B (fun r => (g r)^2) test
  have off : ∀ᵐ x ∂μ, x∉U → w x=0 := by
    filter_upwards [test] with x hx out
    have far : R<‖x‖ := lt_of_not_ge fun small => out (inside (mem_closedBall_zero_iff.mpr small))
    simp [hx,outside _ far]
  have cont (p q : Q) : ContinuousOn (fun x => F x p q) U :=
    (s₁ p q).continuousOn.add (s₂ p q).continuousOn
  have cap (x : Phys) (hx : x∈U) (p q : Q) : ‖F x p q‖ ≤ (C₁+C₂)*‖p‖*‖q‖ := by
    have c₁ := b₁ 0 (Nat.zero_le _) x hx p q
    have c₂ := b₂ 0 (Nat.zero_le _) x hx p q
    simp only [norm_iteratedFDeriv_zero] at c₁ c₂
    exact (norm_add_le _ _).trans ((add_le_add c₁ c₂).trans_eq (by ring))
  have eq := angular_original_form_split k A₀ F ho.measurableSet cont cap w u fixed off
  change ‖(∫ x : Phys, (A₀+F x) (w x) (u x)) - ∫ x : Phys, (A₀+F x) (w x) (angularTail k u x)‖ ≤ _
  rw [eq,add_sub_cancel_left]
  exact angular_original_offDiagonal Bspec Bpair k ho hR inside he hδ hc₁ hc₂ s₁ s₂ b₁ b₂ J B mult χ hχ outside w u test

end ThermalCrystals.Ground.ColumnEngine
