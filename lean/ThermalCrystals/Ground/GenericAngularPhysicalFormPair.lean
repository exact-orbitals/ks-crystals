import ThermalCrystals.Ground.GenericAngularFormOperator
import ThermalCrystals.Ground.GenericAngularBoundedWeight

/-! # The actual angular form cross term from primitive scalar-pair chart regularity -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

private theorem regularized_mode {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (d : ℕ)
    (u : Lp Q 2 (volume : Measure Phys)) : ∃ v : Lp Q 2 (volume : Measure Phys),
    ∀ᵐ x ∂(volume : Measure Phys), angularProj d v x = angularWeight a δ ‖x‖ • angularProj d u x := by
  let ψ := fun r => (angularWeight a δ r : ℂ)
  have hm : MemLp (fun x : Phys => ψ ‖x‖) ⊤ (volume : Measure Phys) := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.comp
      (contDiff_physicalAngularWeight a hδ).continuous).aestronglyMeasurable (δ^(-a))
    exact .of_forall fun x => by
      simpa [ψ,Complex.norm_real,abs_of_pos (angularWeight_pos a hδ _)] using angularWeight_bounded ha hδ ‖x‖
  have h₁ : MemLp (fun x : Phys => ψ ‖x‖ • u x) 2 (volume : Measure Phys) := hm.smul (r := 2) (Lp.memLp u)
  have h₂ : MemLp (fun x : Phys => ψ ‖x‖ • angularProj d u x) 2 (volume : Measure Phys) := hm.smul (r := 2) (Lp.memLp (angularProj d u))
  refine ⟨h₁.toLp _,?_⟩
  rw [angularProj_radial_smul d ψ u h₁ h₂]
  filter_upwards [h₂.coeFn_toLp] with x hx
  simpa only [Pi.smul_apply,ψ,Complex.coe_smul] using hx

/-- Absolute integrability of a true chart-form pairing. Scalar continuity is
sufficient even when the form itself has no chosen measurable operator-valued representative. -/
theorem chartForm_pair_integrable [TopologicalSpace.SeparableSpace Q]
    (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) {U : Set Phys} (hU : MeasurableSet U)
    (hs : ∀ a b, ContinuousOn (fun x => F x a b) U) {C : ℝ}
    (cap : ∀ x ∈ U, ∀ a b, ‖F x a b‖ ≤ C*‖a‖*‖b‖)
    (v u : Lp Q 2 (volume : Measure Phys)) (supp : ∀ᵐ x ∂(volume : Measure Phys), x ∉ U → u x=0) :
    Integrable (fun x => F x (v x) (u x)) (volume : Measure Phys) := by
  classical
  let := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let T := fun (p : Q × Q) (x : Phys) => if x ∈ U then F x p.1 p.2 else 0
  have ht (p : Q × Q) : Measurable (T p) := (hs p.1 p.2).measurable_piecewise continuousOn_const hU
  have ct (x : Phys) : Continuous (fun p : Q × Q => T p x) := by
    by_cases hx : x ∈ U
    · simpa [T,hx] using ((F x).continuous.comp continuous_fst).clm_apply continuous_snd
    · simp [T,hx,continuous_const]
  have hm := (measurable_uncurry_of_continuous_of_measurable ct ht).comp
    (((Lp.stronglyMeasurable v).measurable.prodMk (Lp.stronglyMeasurable u).measurable).prodMk measurable_id)
  have e : (fun x : Phys => T (v x,u x) x) =ᵐ[volume] fun x => F x (v x) (u x) := by
    filter_upwards [supp] with x h
    by_cases hx : x ∈ U <;> simp [T,hx,show x ∉ U → u x=0 from h]
  apply (((Lp.memLp v).norm.integrable_mul (Lp.memLp u).norm).const_mul C).mono'
    (hm.aestronglyMeasurable.congr e)
  filter_upwards [supp] with x h
  by_cases hx : x ∈ U
  · exact (cap x hx _ _).trans_eq (mul_assoc _ _ _)
  · simp [h hx]

/-- The actual integrated form against a high angular test and a single lower mode.
The bound uses the same δ at both degrees. The coefficient Taylor polynomial and its
exact vanishing against the weighted high test are obtained within the proof. -/
theorem angular_chartForm_pair [TopologicalSpace.SeparableSpace Q] (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    {U : Set Phys} (ho : IsOpen U) {R : ℝ} (hR : 0 ≤ R)
    (inside : closedBall (0:Phys) R ⊆ U) (d p : ℕ) {k : ℕ} (hk : d+(p+1)=k)
    {ε δ : ℝ} (he : ε < 1/4) (hδ : 0 < δ)
    (hs : ∀ a b, ContDiffOn ℝ (p+1) (fun x => F x a b) U) (C : ℕ → ℝ)
    (hC : ∀ j, 0 ≤ C j) (cap : ∀ j ≤ p+1, ∀ x ∈ U, ∀ a b : Q,
      ‖iteratedFDeriv ℝ j (fun y => F y a b) x‖ ≤ C j*‖a‖*‖b‖)
    (v u : Lp Q 2 (volume : Measure Phys))
    (supp : ∀ᵐ x ∂(volume : Measure Phys), R < ‖x‖ → angularProj d u x=0) :
    ‖∫ x : Phys, angularWeight (angularExponent k ε) δ ‖x‖ •
      F x (angularTail k v x) (angularProj d u x)‖ ≤
      C (p+1)*Real.sqrt (∫ x : Phys, ‖angularTail k v x‖^2)*
        Real.sqrt (∫ x : Phys, (angularWeight (angularExponent d ε) δ ‖x‖)^2*‖angularProj d u x‖^2) := by
  let w := fun (i : ℕ) (x : Phys) => angularWeight (angularExponent i ε) δ ‖x‖
  let h := angularTail k v
  let z := angularProj d u
  have ha (i : ℕ) : 0 ≤ angularExponent i ε := by dsimp [angularExponent]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have wp (i : ℕ) (x : Phys) : 0 < w i x := angularWeight_pos _ hδ _
  have h0 := inside (mem_closedBall_self hR)
  obtain ⟨P,rem,kill⟩ := angular_form_taylor_selection F ho h0 p hs C hC cap
  obtain ⟨u',weights⟩ := regularized_mode (ha k) hδ d u
  have supp' : ∀ᵐ x ∂(volume : Measure Phys), R < ‖x‖ → angularProj d u' x=0 := by
    filter_upwards [weights,supp] with x hw hl hx
    simp [hw,hl hx]
  obtain ⟨W,gone,rep⟩ := kill d k (by omega) u' hR supp'
  let l := fun x : Phys => w k x • F x (h x) (z x)
  let b := fun x : Phys => w k x • P x (h x) (z x)
  have ident : b =ᵐ[volume] fun x : Phys => ⟪h x,W x⟫_ℂ := by
    filter_upwards [rep,weights] with x hx hy
    rw [hx (h x),hy,ContinuousLinearMap.map_smul_of_tower]
  have bi : Integrable b volume := (L2.integrable_inner (𝕜 := ℂ) h W).congr ident.symm
  have bz : (∫ x, b x) = 0 := by
    rw [integral_congr_ae ident,←L2.inner_def]
    change ⟪angularTail k v,W⟫_ℂ = 0
    rw [inner_angularTail_left,gone,inner_zero_right]
  have wz : MemLp (fun x : Phys => w d x*‖z x‖) 2 (volume : Measure Phys) :=
    (memLp_top_physicalAngularWeight (ha d) hδ).mul (Lp.memLp z).norm
  let M := fun x : Phys => C (p+1)*(‖h x‖*(w d x*‖z x‖))
  have mi : Integrable M volume := ((Lp.memLp h).norm.integrable_mul wz).const_mul _
  have bound : ∀ᵐ x ∂(volume : Measure Phys), ‖l x-b x‖ ≤ M x := by
    filter_upwards [supp] with x hx
    by_cases hr : ‖x‖ ≤ R
    · have seg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t • x ∈ U := by
        apply inside
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hr
      have fr : ‖F x-P x‖ ≤ C (p+1)*‖x‖^(p+1) :=
        (rem x seg).trans (div_le_self (mul_nonneg (hC _) (by positivity)) (by exact_mod_cast Nat.factorial_pos p))
      have m := angularWeight_taylor_regularized (d := d) (k := k) (by omega) ε hδ (norm_nonneg x)
      rw [show k-d=p+1 by omega] at m
      have ar : ‖(F x-P x) (h x) (z x)‖ ≤ ((C (p+1)*‖x‖^(p+1))*‖h x‖)*‖z x‖ :=
        (((F x-P x) (h x)).le_opNorm _).trans <| mul_le_mul_of_nonneg_right
          (((F x-P x).le_opNorm _).trans (mul_le_mul_of_nonneg_right fr (norm_nonneg _))) (norm_nonneg _)
      change ‖w k x • F x (h x) (z x)-w k x • P x (h x) (z x)‖ ≤ _
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (wp _ _)]
      calc _ ≤ w k x*((C (p+1)*‖x‖^(p+1))*‖h x‖*‖z x‖) :=
               mul_le_mul_of_nonneg_left ar (wp _ _).le
           _ = C (p+1)*(‖h x‖*((w k x*‖x‖^(p+1))*‖z x‖)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
               (mul_le_mul_of_nonneg_right m (norm_nonneg _)) (norm_nonneg _)) (hC _)
    · have hz : z x=0 := hx (lt_of_not_ge hr)
      simp [l,b,M,hz]
  have cc := angular_integral_cauchy (Lp.memLp h).norm wz
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun x => mul_nonneg (wp d x).le (norm_nonneg _))
  change (∫ x, ‖h x‖*(w d x*‖z x‖)) ≤ _ at cc
  change ‖∫ x, l x‖ ≤ _
  have zi : Integrable (fun x : Phys => F x (h x) (z x)) (volume : Measure Phys) :=
    chartForm_pair_integrable F ho.measurableSet (fun a b => (hs a b).continuousOn)
      (C := C 0) (fun x hx a b => by simpa only [norm_iteratedFDeriv_zero] using cap 0 (by omega) x hx a b) h z
      (supp.mono fun x hh hx => hh (lt_of_not_ge (fun hr => hx (inside (mem_closedBall_zero_iff.mpr hr)))))
  have li : Integrable l volume := memLp_one_iff_integrable.mp <|
    (memLp_top_physicalAngularWeight (ha k) hδ).smul (r := 1) (memLp_one_iff_integrable.mpr zi)
  have eq : (∫ x, l x) = ∫ x, l x-b x := by rw [integral_sub li bi,bz,sub_zero]
  rw [eq]
  apply (norm_integral_le_of_norm_le mi bound).trans
  rw [show (∫ x, M x) = _ from integral_const_mul (C (p+1)) (fun x => ‖h x‖*(w d x*‖z x‖))]
  simpa only [w,h,z,mul_pow,mul_assoc] using mul_le_mul_of_nonneg_left cc (hC _)


/-- Actual combined spectator and pair cross terms over all degrees below k. Scalar
bounds on finite chart jets suffice on both components. The constant is independent
of the regularization and of the physical Hilbert fibre. -/
theorem angular_chartForm_offDiagonal [TopologicalSpace.SeparableSpace Q]
    (Bspec Bpair : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) (k : ℕ) {U : Set Phys} (ho : IsOpen U)
    {R : ℝ} (hR : 0 ≤ R) (inside : closedBall (0:Phys) R ⊆ U)
    {ε δ : ℝ} (he : ε < 1/4) (hδ : 0 < δ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (s₁ : ∀ a b, ContDiffOn ℝ k (fun x => Bspec x a b) U)
    (s₂ : ∀ a b, ContDiffOn ℝ k (fun x => Bpair x a b) U)
    (b₁ : ∀ j ≤ k, ∀ x ∈ U, ∀ a b : Q, ‖iteratedFDeriv ℝ j (fun y => Bspec y a b) x‖ ≤ C₁*‖a‖*‖b‖)
    (b₂ : ∀ j ≤ k, ∀ x ∈ U, ∀ a b : Q, ‖iteratedFDeriv ℝ j (fun y => Bpair y a b) x‖ ≤ C₂*‖a‖*‖b‖)
    (v u : Lp Q 2 (volume : Measure Phys))
    (supp : ∀ d < k, ∀ᵐ x ∂(volume : Measure Phys), R < ‖x‖ → angularProj d u x=0) :
    ‖∑ d : Fin k, ∫ x : Phys, angularWeight (angularExponent k ε) δ ‖x‖ •
      (Bspec x+Bpair x) (angularTail k v x) (angularProj d.val u x)‖ ≤
      ((k:ℝ)*(C₁+C₂))*Real.sqrt (∫ x : Phys, ‖angularTail k v x‖^2)*Real.sqrt
        (∑ d : Fin k, ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*‖angularProj d.val u x‖^2) := by
  let B := fun x => Bspec x+Bpair x
  let X := Real.sqrt (∫ x : Phys, ‖angularTail k v x‖^2)
  let M := fun (d : Fin k) => ∫ x : Phys, (angularWeight (angularExponent d.val ε) δ ‖x‖)^2*‖angularProj d.val u x‖^2
  let L := fun (d : Fin k) => ∫ x : Phys, angularWeight (angularExponent k ε) δ ‖x‖ • B x (angularTail k v x) (angularProj d.val u x)
  have Cpos := add_nonneg hC₁ hC₂
  have mpos (d : Fin k) : 0 ≤ M d := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have xm : 0 ≤ X := Real.sqrt_nonneg _
  have h (d : Fin k) : ‖L d‖ ≤ (C₁+C₂)*X*Real.sqrt (∑ i, M i) := by
    let p := k-(d.val+1)
    have eq : d.val+(p+1)=k := by dsimp [p]; omega
    have le : p+1 ≤ k := by omega
    apply (angular_chartForm_pair B ho hR inside d.val p eq he hδ (fun a b => ?_)
      (fun _ => C₁+C₂) (fun _ => Cpos) (fun j hj x hx a b => ?_) v u (supp _ d.isLt)).trans
    · apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.single_le_sum
        (fun i _ => mpos i) (Finset.mem_univ d))) (mul_nonneg Cpos xm)
    · change ContDiffOn ℝ (p+1) (fun x => Bspec x a b+Bpair x a b) U
      exact ((s₁ a b).add (s₂ a b)).of_le (by exact_mod_cast le)
    · have hjk := hj.trans le
      change ‖iteratedFDeriv ℝ j ((fun y => Bspec y a b)+(fun y => Bpair y a b)) x‖ ≤ _
      rw [iteratedFDeriv_add_apply (((s₁ a b).of_le (by exact_mod_cast hjk)) x hx |>.contDiffAt (ho.mem_nhds hx))
        (((s₂ a b).of_le (by exact_mod_cast hjk)) x hx |>.contDiffAt (ho.mem_nhds hx))]
      exact (norm_add_le _ _).trans ((add_le_add (b₁ j hjk x hx a b) (b₂ j hjk x hx a b)).trans_eq (by ring))
  change ‖∑ d, L d‖ ≤ ((k:ℝ)*(C₁+C₂))*X*Real.sqrt (∑ d, M d)
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum fun d _ => h d).trans_eq (by simp; ring)

end ThermalCrystals.Ground.ColumnEngine
