import ThermalCrystals.Ground.GenericAngularPhysicalForm
/-! # Assembly of the normalized frozen, spectator, and selected-pair chart -/
noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.AngularChartDomain.Mask
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n k m : ℕ} {G : AngularChartDomain F Q H n}
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

private theorem scaled_jet (r : ℝ) (hscale : 0≤r) (h : Phys → ℂ) {x : Phys} {i : ℕ}
    (s : ContDiffAt ℝ i h x) :
    ‖iteratedFDeriv ℝ i (fun z => r • h z) x‖=r*‖iteratedFDeriv ℝ i h x‖ := by
  rw [iteratedFDeriv_const_smul_apply' s,norm_smul,Real.norm_of_nonneg hscale]

private theorem split_jet (h p : Phys → ℂ) {x : Phys} {i : ℕ}
    (s : ContDiffAt ℝ i h x) (t : ContDiffAt ℝ i p x) {C B : ℝ} (hC : 0≤C)
    (b : ‖iteratedFDeriv ℝ i h x‖≤C) (c : ‖h 0‖≤C) (e : ‖iteratedFDeriv ℝ i p x‖≤B) :
    ‖iteratedFDeriv ℝ i (fun z => h z-h 0-p z) x‖≤2*C+B := by
  have const : ‖iteratedFDeriv ℝ i (fun _ : Phys => h 0) x‖≤C := by
    by_cases hi : i=0
    · subst i; simpa only [norm_iteratedFDeriv_zero] using c
    · rw [iteratedFDeriv_const_of_ne hi]
      simpa using hC
  change ‖iteratedFDeriv ℝ i ((h-(fun _ : Phys => h 0))-p) x‖≤_
  rw [iteratedFDeriv_sub_apply (f:=h-(fun _ : Phys => h 0)) (g:=p) (s.sub contDiffAt_const) t,
    iteratedFDeriv_sub_apply (f:=h) (g:=fun _ : Phys => h 0) s contDiffAt_const]
  apply (norm_sub_le _ _).trans
  linarith only [norm_sub_le (iteratedFDeriv ℝ i h x) (iteratedFDeriv ℝ i (fun _ : Phys => h 0) x),const,b,e]

omit [CompleteSpace F] [CompleteSpace Q] in
/-- Form the actual chart with the frozen action at zero, the observed selected
pair, and the remaining spectator increment. A single positive normalization
of the physical state and energy is used in every term of the IMS identity. -/
theorem normalized_physical_split_chart (J : G.Mask) {U : Set Phys} (openU : IsOpen U) (zero : (0:Phys)∈U)
    {α A₀ B₀ : ℝ} (hα : 0≤α) (hA : 0≤A₀)
    (A P : Phys → Form) (sA : ∀ u v, ContDiffOn ℝ k (fun x => A x u v) U)
    (sP : ∀ u v, ContDiffOn ℝ k (fun x => P x u v) U)
    (bA : ∀ i≤k, ∀ x∈U, ∀ u v, ‖iteratedFDeriv ℝ i (fun x => A x u v) x‖≤ A₀*‖u‖*‖v‖)
    (bP : ∀ i≤k, ∀ x∈U, ∀ u v, ‖iteratedFDeriv ℝ i (fun x => P x u v) x‖≤ B₀*‖u‖*‖v‖)
    (comm : ∀ x∈U, ∀ f h, (A x-A 0) (J.form (J.form f)) h=(A x-A 0) (J.form f) (J.form h))
    (D : Fin m → Q →L[ℂ] H) (ims : ∀ x∈U, ∀ f, (A x (J.form f) (J.form f)).re=
      (A x (J.form (J.form f)) f).re+(∑ i, ‖D i f‖^2)/2)
    (coer : ∀ x∈U, ∀ f, ‖f‖^2≤α*(A x f f).re) :
    ∃ B : J.ChartForm U k m 0 (α*(2*A₀+B₀)) (α*B₀),
      B.frozen=α • A 0 ∧ (∀ x, B.pair x=α • P x) ∧
      (∀ x, B.spec x=α • (A x-A 0-P x)) ∧ (∀ x, B.action x=α • A x) ∧
      ∀ i, B.derivative i=Real.sqrt α • D i := by
  let W : Form := α • A 0
  let S (x : Phys) : Form := α • (A x-A 0-P x)
  let T (x : Phys) : Form := α • P x
  have st (x : Phys) : S x+T x=α • (A x-A 0) := by
    ext u v
    change α • (A x u v-A 0 u v-P x u v)+α • P x u v=α • (A x u v-A 0 u v)
    simp only [smul_sub,sub_add_cancel]
  have all (x : Phys) : W+(S x+T x)=α • A x := by
    rw [st]
    ext u v
    change α • A 0 u v+α • (A x u v-A 0 u v)=α • A x u v
    rw [smul_sub]
    abel
  have val (L : Form) (u v : Q) : (α • L) u v=α • L u v := rfl
  have re (L : Form) (u v : Q) : ((α • L) u v).re=α*(L u v).re := by
    rw [val,←Complex.coe_smul,smul_eq_mul,Complex.re_ofReal_mul]
  have scalar (x : Phys) (u v : Q) : S x u v = α • (A x u v-A 0 u v-P x u v) := rfl
  let D' (i : Fin m) : Q →L[ℂ] H := Real.sqrt α • D i
  have dn (i : Fin m) (u : Q) : ‖D' i u‖^2=α*‖D i u‖^2 := by
    change ‖Real.sqrt α • D i u‖^2=_
    rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hα]
  refine ⟨{
    frozen := W
    spec := S
    pair := T
    derivative := D'
    spec_smooth := ?_
    pair_smooth := ?_
    spec_bound := ?_
    pair_bound := ?_
    multiply := ?_
    ims := ?_
    coercive := ?_ },rfl,fun _ => rfl,fun _ => rfl,all,fun _ => rfl⟩
  · intro u v
    change ContDiffOn ℝ k (fun x => α • (A x u v-A 0 u v-P x u v)) U
    exact (contDiffOn_const (c:=α)).smul (((sA u v).sub (contDiffOn_const (c:=A 0 u v))).sub (sP u v))
  · intro u v
    change ContDiffOn ℝ k (fun x => α • P x u v) U
    exact (contDiffOn_const (c:=α)).smul (sP u v)
  · intro i hi x hx u v
    have sm := ((sA u v).contDiffAt (openU.mem_nhds hx)).of_le (Nat.cast_le.mpr hi)
    have tm := ((sP u v).contDiffAt (openU.mem_nhds hx)).of_le (Nat.cast_le.mpr hi)
    have c := bA 0 (Nat.zero_le _) 0 zero u v
    rw [norm_iteratedFDeriv_zero] at c
    have h := split_jet _ _ sm tm (mul_nonneg (mul_nonneg hA (norm_nonneg _)) (norm_nonneg _))
      (bA i hi x hx u v) c (bP i hi x hx u v)
    simp_rw [scalar]
    rw [scaled_jet α hα _ ((sm.sub contDiffAt_const).sub tm)]
    exact (mul_le_mul_of_nonneg_left h hα).trans_eq (by ring)
  · intro i hi x hx u v
    change ‖iteratedFDeriv ℝ i (fun y => α • P y u v) x‖≤_
    rw [scaled_jet α hα _ (((sP u v).contDiffAt (openU.mem_nhds hx)).of_le (Nat.cast_le.mpr hi))]
    exact (mul_le_mul_of_nonneg_left (bP i hi x hx u v) hα).trans_eq (by ring)
  · intro x hx f h
    rw [st,val,val,comm x hx]
  · intro x hx f
    dsimp only
    rw [all,re,re,ims x hx]
    simp_rw [dn,←Finset.mul_sum]
    ring
  · intro x hx f
    rw [all,re,zero_mul,add_zero]
    exact coer x hx f

end ThermalCrystals.Ground.ColumnEngine.AngularChartDomain.Mask
