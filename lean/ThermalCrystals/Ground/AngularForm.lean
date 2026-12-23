module

public import ThermalCrystals.Ground.AngularPrimitiveDomain
public import ThermalCrystals.Ground.AngularDiagonalIMS
public import ThermalCrystals.Ground.AngularFormLocalization

/-! # The original spectator form and its angular cutoff costs -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity.AngularChartDomain.Mask

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n k m : ℕ} {G : AngularChartDomain F Q H n} (J : G.Mask)
local notation "μ" => (volume : Measure Phys)
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- The form of the chart. The part independent of `x` contains the transverse geometry.
The other two terms are the spectator and selected-pair multiplication increments.
The localization and coercivity hypotheses are inequalities for single vectors without weight. -/
structure ChartForm (U : Set Phys) (k m : ℕ) (σ C₁ C₂ : ℝ) where
  held : Form
  (spec pair : Phys → Form)
  spec_smooth : ∀ f h, ContDiffOn ℝ k (fun x => spec x f h) U
  pair_smooth : ∀ f h, ContDiffOn ℝ k (fun x => pair x f h) U
  spec_bound : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => spec y f h) x‖ ≤ C₁*‖f‖*‖h‖
  pair_bound : ∀ j≤k, ∀ x∈U, ∀ f h, ‖iteratedFDeriv ℝ j (fun y => pair y f h) x‖ ≤ C₂*‖f‖*‖h‖
  multiply : ∀ x∈U, ∀ f h, (spec x+pair x) (J.form (J.form f)) h=(spec x+pair x) (J.form f) (J.form h)
  derivative : Fin m → Q →L[ℂ] H
  ims : ∀ x∈U, ∀ f, let A := held+(spec x+pair x)
    (A (J.form f) (J.form f)).re=(A (J.form (J.form f)) f).re+(∑ i, ‖derivative i f‖^2)/2
  coercive : ∀ x∈U, ∀ f, ‖f‖^2 ≤ ((held+(spec x+pair x)) f f).re + σ*‖G.embed f‖^2

namespace ChartForm
variable {J} {U : Set Phys} {σ C₁ C₂ : ℝ} (A : J.ChartForm U k m σ C₁ C₂)
/-- The held form and the changes in the spectator and pair potentials. -/
def action (x : Phys) : Form := A.held+(A.spec x+A.pair x)
/-- The chart form acting on two spectator columns. -/
def full (x : Phys) : F →L⋆[ℂ] F →L[ℂ] ℂ := (A.action x).bilinearComp G.spectator G.spectator

omit [CompleteSpace F] [CompleteSpace Q] in
theorem bounded (x : Phys) (hx : x∈U) (p q : Q) : ‖A.action x p q‖ ≤ (‖A.held‖+C₁+C₂)*‖p‖*‖q‖ := by
  have tf := ((A.held p).le_opNorm q).trans (mul_le_mul_of_nonneg_right (A.held.le_opNorm p) (norm_nonneg q))
  have t₁ := A.spec_bound 0 (Nat.zero_le _) x hx p q
  have t₂ := A.pair_bound 0 (Nat.zero_le _) x hx p q
  simp only [norm_iteratedFDeriv_zero] at t₁ t₂
  exact (norm_add_le _ _).trans ((add_le_add tf ((norm_add_le _ _).trans (add_le_add t₁ t₂))).trans_eq (by ring))

omit [CompleteSpace F] [CompleteSpace Q] in
theorem continuous (p q : Q) : ContinuousOn (fun x => A.action x p q) U :=
  continuousOn_const.add ((A.spec_smooth p q).continuousOn.add (A.pair_smooth p q).continuousOn)

omit [CompleteSpace F] [CompleteSpace Q] in
theorem full_cap (hc₁ : 0≤C₁) (hc₂ : 0≤C₂) (x : Phys) (hx : x∈U) (p q : F) :
    ‖A.full x p q‖ ≤ ((‖A.held‖+C₁+C₂)*‖G.spectator‖^2)*‖p‖*‖q‖ := by
  apply (A.bounded x hx (G.spectator p) (G.spectator q)).trans
  calc _ ≤ ((‖A.held‖+C₁+C₂)*(‖G.spectator‖*‖p‖))*(‖G.spectator‖*‖q‖) := by
             gcongr <;> apply G.spectator.le_opNorm
       _ = _ := by ring

/-- The sum of squared form-derivative norms with radial weight g. -/
def loss (k : ℕ) (u : Lp F 2 μ) (g : ℝ → ℝ) : ℝ :=
  ∑ i, ∫ x : Phys, ‖g ‖x‖ • A.derivative i (angularTail k (G.spectator.compLp u) x)‖^2

/-- The sum of weighted form norms of all harmonic degrees below k. -/
def lower (k : ℕ) (u : Lp F 2 μ) (χ : ℝ → ℝ) (ε δ : ℝ) : ℝ :=
  ∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2 *
    ‖χ ‖x‖ • J.form (angularProj d.val (G.spectator.compLp u) x)‖^2

/-- The spectator Hilbert norm is measured in Q, independently of the transverse
derivative norm on F. Both the complete original form and all lower modes refer to
the same input and squared test. At k=0 the assertion also applies with a=0. -/
theorem original_bound [TopologicalSpace.SeparableSpace Q] (ho : IsOpen U)
    {R : ℝ} (hR : 0≤R) (inside : closedBall (0:Phys) R ⊆ U)
    {ε a δ : ℝ} (he : ε<1/4) (hδ : 0<δ) (stage : k=0 ∨ a=angularExponent k ε)
    (hc₁ : 0≤C₁) (hc₂ : 0≤C₂) (D : AngularEnergySection G.fibre k a δ)
    (u w : Lp F 2 μ) (outside : ∀ r>R, D.χ r=0)
    (hχ : MemLp (fun x : Phys => D.χ ‖x‖) ∞ μ) (hg : MemLp (fun x : Phys => angularWeight a δ ‖x‖*D.χ ‖x‖) ∞ μ)
    (form : D.formRep =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖) • J.form (G.spectator (angularTail k u x)))
    (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • J.full (J.full (angularTail k u x))) :
    let g := fun r => angularWeight a δ r * D.χ r
    D.formEnergy ≤ (∫ x : Phys, A.full x (w x) (u x)).re +
      A.loss k u g/2 + σ*D.mass + ((k:ℝ)*(C₁+C₂))*Real.sqrt D.formEnergy*Real.sqrt (lower (J:=J) k u D.χ ε δ) := by
  intro g
  let p := G.spectator.compLp u
  let t := G.spectator.compLp w
  let v := angularTail k p
  have vp : ⇑v =ᵐ[μ] fun x => G.spectator (angularTail k u x) := by
    change ⇑(angularTail k (G.spectator.compLp u)) =ᵐ[μ] _
    rw [angularTail_compLp_between];exact G.spectator.coeFn_compLp _
  have wt : ⇑t =ᵐ[μ] fun x => (g ‖x‖)^2 • (J.form.comp J.form) (v x) := by
    filter_upwards [G.spectator.coeFn_compLp w,test,vp] with x hx hw hv
    rw [hx,hw,G.spectator.map_smul_of_tower,J.spec,J.spec,hv];rfl
  have fi : D.formRep =ᵐ[μ] fun x => g ‖x‖ • J.form (v x) := by
    filter_upwards [form,vp] with x hx hp
    rw [hx,hp]
  have fe : D.formEnergy=(∫ x : Phys, ‖g ‖x‖ • J.form (v x)‖^2) :=
    integral_congr_ae (fi.mono fun x hx => congrArg (fun z : Q => ‖z‖^2) hx)
  have mass : D.mass=(∫ x : Phys, ‖g ‖x‖ • G.embed (J.form (v x))‖^2) := by
    apply integral_congr_ae
    filter_upwards [D.form_coe,fi] with x hx hf
    change G.embed (D.formRep x)=D.weighted x at hx
    rw [←hx,hf,G.embed.map_smul_of_tower]
  have zero (x : Phys) (hx : x∉U) : g ‖x‖=0 := by
    simp [g,outside _ (lt_of_not_ge fun h => hx (inside (mem_closedBall_zero_iff.mpr h)))]
  have di := angular_original_form_diagonal A.action ho.measurableSet A.continuous A.bounded J.form (J.form.comp J.form)
    G.embed A.derivative σ A.ims A.coercive k t p g hg zero wt
  have full : (∫ x : Phys, A.full x (w x) (u x)) = ∫ x : Phys, A.action x (t x) (p x) := by
    apply integral_congr_ae
    filter_upwards [G.spectator.coeFn_compLp w,G.spectator.coeFn_compLp u] with x hw hu
    change _=A.action x (G.spectator.compLp w x) (G.spectator.compLp u x)
    rw [hw,hu];rfl
  let d := ∫ x : Phys, A.action x (t x) (v x)
  let z := ∫ x : Phys, A.action x (t x) (p x)
  have e : ‖z-d‖ ≤ ((k:ℝ)*(C₁+C₂))*Real.sqrt D.formEnergy*Real.sqrt (lower (J:=J) k u D.χ ε δ) := by
    rcases stage with hz | eq
    · subst k
      have vt : v=p := by simp [v,angularTail]
      simp [d,z,vt]
    · subst a
      rw [fe]
      exact angular_original_form_remainder A.held A.spec A.pair k ho hR inside he hδ hc₁ hc₂
        A.spec_smooth A.pair_smooth A.spec_bound A.pair_bound J.form (J.form.comp J.form)
        A.multiply D.χ hχ outside t p wt
  change (∫ x : Phys, ‖g ‖x‖ • J.form (v x)‖^2) ≤ d.re + A.loss k u g/2 + σ*(∫ x : Phys, ‖g ‖x‖ • G.embed (J.form (v x))‖^2) at di
  rw [←fe,←mass] at di
  rw [full]
  have b := (neg_le_abs (z-d).re).trans ((Complex.abs_re_le_norm _).trans e)
  rw [Complex.sub_re] at b
  change _ ≤ z.re + _
       + _ + _
  linarith only [b,di]

end ChartForm
end ThermalCrystals.Ground.ColumnRegularity.AngularChartDomain.Mask
