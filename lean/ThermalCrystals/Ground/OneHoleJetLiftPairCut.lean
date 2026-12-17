import ThermalCrystals.Ground.OneHoleJetLiftPairRows
import ThermalCrystals.Ground.OneHoleJetLiftHessian

/-! # The signed cutoff commutator at the fourth graph

Pay all three differentiated-cutoff summands and the translation
commutator on the undifferentiated cutoff. The sole remaining term has
the difference quotient on the padded Hessian, inside the inner cutoff.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private diff_add from ThermalCrystals.Ground.OneHoleJetLiftPairBound

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem compact_mass (ψ : Cutoff n) {R : ℝ} (hR : 0 < R)
    (sub : tsupport (⇑ψ) ⊆ ball 0 R) (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (cutColumn ψ f) (fun i => g i)) (i : Fin n) :
    ‖cutColumn ψ f‖ ≤ 3*R * ‖g i‖ := by
  let e := EuclideanSpace.single i (1:ℝ)
  let u := cutColumn ψ f
  let a := (3*R) • e
  have ha : ‖a‖ = 3*R := by
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 3*R)]
    simp [e]
  have sep : ‖u‖ ≤ ‖translate a u - u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have shift := (measurePreserving_add_right (volume : Measure (Space n)) a).quasiMeasurePreserving.ae_eq
      (cutColumn_ae ψ f)
    filter_upwards [Lp.coeFn_sub (translate a u) u,translate_ae a u,cutColumn_ae ψ f,shift]
      with x d t v b
    change u x = ψ x • f x at v
    change u (x+a) = ψ (x+a) • f (x+a) at b
    by_cases hx : x ∈ tsupport (⇑ψ)
    · have out : x+a ∉ tsupport (⇑ψ) := by
        intro h
        have bound := norm_sub_le (x+a) x
        rw [add_sub_cancel_left,ha] at bound
        linarith only [hR,bound,mem_ball_zero_iff.mp (sub hx),mem_ball_zero_iff.mp (sub h)]
      rw [d,Pi.sub_apply,t,b,image_eq_zero_of_notMem_tsupport out,zero_smul,zero_sub,norm_neg]
    · rw [v,image_eq_zero_of_notMem_tsupport hx,zero_smul,norm_zero]
      exact norm_nonneg _
  have h := difference_norm_le _ _ weak i (3*R)
  rw [difference,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0 < 3*R)] at h
  exact sep.trans ((inv_mul_le_iff₀ (by positivity : 0 < 3*R)).mp h)

private theorem compact_grad (ψ : Cutoff n) {R B : ℝ} (hR : 0 < R)
    (sub : tsupport (⇑ψ) ⊆ ball 0 R) (f : Column n H) (g : Fin n → Column n H)
    (p : Fin n → Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (cutColumn ψ f) (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    (cap : ∀ i j, ‖p i j‖ ≤ B) (i : Fin n) : ‖g i‖ ≤ 3*R*B := by
  have first : ‖g i‖^2 ≤ ‖cutColumn ψ f‖ * ‖p i i‖ := by
    rw [← real_inner_self_eq_norm_sq,weakColumn_green _ _ _ _ weak (grad i) i]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have top := first.trans (mul_le_mul (compact_mass ψ hR sub f g weak i) (cap i i)
    (norm_nonneg _) (by positivity))
  have pos := (norm_nonneg _).trans (cap i i)
  by_contra! bad
  nlinarith only [top,mul_pos (sub_pos.mpr bad) (lt_of_le_of_lt (by positivity : 0 ≤ 3*R*B) bad)]

private theorem cut_quotient (φ : Cutoff n) (k : Fin n) {D : ℝ}
    (cap : ∀ x, |cutDeriv k φ x| ≤ D) (x : Space n) (h : ℝ) :
    |h⁻¹ * (φ (x+h • EuclideanSpace.single k (1:ℝ)) - φ x)| ≤ D := by
  let e := EuclideanSpace.single k (1:ℝ)
  have der (t : ℝ) : HasDerivAt (fun s : ℝ => φ (x+s • e)) (cutDeriv k φ (x+t • e)) t := by
    have path : HasDerivAt (fun s : ℝ => x+s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t path)
  have mv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => φ (x+s • e)) (f' := fun s => cutDeriv k φ (x+s • e))
    (C := D) (x := 0) (y := h) (fun s _ => (der s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; exact cap _) (mem_univ _) (mem_univ _)
  by_cases hz : h = 0
  · simpa [hz] using (abs_nonneg _).trans (cap x)
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hz),mul_comm |h|]
  simpa only [zero_smul,add_zero,sub_zero,Real.norm_eq_abs,e] using mv

private theorem cut_comm (φ : Cutoff n) (k : Fin n) {D B : ℝ}
    (cap : ∀ x, |cutDeriv k φ x| ≤ D) (u : Column n H) (paid : ‖u‖ ≤ B) (h : ℝ) :
    let e := EuclideanSpace.single k (1:ℝ)
    ‖difference e h (cutColumn φ u) - cutColumn φ (difference e h u)‖ ≤ D*B := by
  intro e
  let a := h • e
  let v := translate a u
  have cost : ‖v‖ ≤ B := ((translate a).norm_map u).le.trans paid
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost ((abs_nonneg _).trans (cap 0)))
  have diff (w : Column n H) :
      ⇑(difference e h w) =ᵐ[volume] fun x => h⁻¹ • (w (x+a) - w x) := by
    filter_upwards [Lp.coeFn_smul h⁻¹ (translate a w - w),Lp.coeFn_sub (translate a w) w,
      translate_ae a w] with x b c d
    change (difference e h w) x = _ at b
    rw [b,Pi.smul_apply,c,Pi.sub_apply,d]
  have shift := (measurePreserving_add_right (volume : Measure (Space n)) a).quasiMeasurePreserving.ae_eq
    (cutColumn_ae φ u)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (difference e h (cutColumn φ u)) (cutColumn φ (difference e h u)),
    diff (cutColumn φ u),cutColumn_ae φ (difference e h u),diff u,cutColumn_ae φ u,shift,
    translate_ae a u] with x b c d q g s t
  change (cutColumn φ u) (x+a) = φ (x+a) • u (x+a) at s
  change v x = u (x+a) at t
  rw [b,Pi.sub_apply,c,d,q,g,s,t]
  have eq : h⁻¹ • (φ (x+a) • u (x+a) - φ x • u x) - φ x • (h⁻¹ • (u (x+a) - u x)) =
      (h⁻¹ * (φ (x+a) - φ x)) • u (x+a) := by
    rw [smul_comm (φ x) h⁻¹,mul_smul,sub_smul]
    simp only [smul_sub]
    abel
  rw [eq,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (cut_quotient φ k cap x h) (norm_nonneg _)

private theorem cut_first (φ : Cutoff n) (u : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) (k : Fin n) (h : ℝ)
    {D A B : ℝ} (c : ∀ x, |φ x| ≤ D) (d : ∀ x, |cutDeriv k φ x| ≤ D)
    (val : ‖u‖ ≤ A) (gr : ‖g k‖ ≤ B) :
    ‖difference (EuclideanSpace.single k 1) h (cutColumn φ u)‖ ≤ D*A + D*B :=
  (difference_norm_le _ _ (cutColumn_gradient φ u g weak) k h).trans
    ((norm_add_le _ _).trans (add_le_add (oneHole_cut_le _ _ d val) (oneHole_cut_le _ _ c gr)))

/-- Three terms where a derivative hits the cutoff and one translation
commutator. R is the original chart radius, B the padded Hessian cost,
and D bounds cutoff derivatives through order three. -/
def oneHoleSignedCommCost (R D B : ℝ) : ℝ :=
  let V := 3*R*B
  ((D*(3*R*V) + D*V) + (D*V + D*B)) + ((D*V + D*B) + D*B)

/-- Move the last quotient entirely inside the tag cutoff. The paid
padded Hessian suffices for the whole remainder, with no inverse step. -/
theorem oneHole_signed_hessian_cut_comm (ψ φ : Cutoff n) (f : Column n H)
    {R D B : ℝ} (hR : 0 < R) (sub : tsupport (⇑ψ) ⊆ ball 0 R)
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (pad : OneHoleHessian (cutColumn ψ f) B) :
    ∃ p : Fin n → Fin n → Column n H, OneHoleHessianRows (cutColumn ψ f) p ∧
      (∀ i j, ‖p i j‖ ≤ B) ∧
      ∀ q : Fin n → Fin n → Column n H, OneHoleHessianRows (cutColumn φ f) q →
        ∀ i j k : Fin n, ∀ h : ℝ,
          let e := EuclideanSpace.single k (1:ℝ)
          ‖difference e h (q i j) - cutColumn φ (difference e h (p i j))‖ ≤
            oneHoleSignedCommCost R D B := by
  obtain ⟨g,p,w,d,b⟩ := pad
  refine ⟨p,⟨g,w,d⟩,b,?_⟩
  intro q rows i j k h e
  let u := cutColumn ψ f
  have eq : cutColumn φ f = cutColumn φ u := by
    apply Lp.ext
    filter_upwards [cutColumn_ae φ f,cutColumn_ae φ u,cutColumn_ae ψ f] with x a c t
    change u x = ψ x • f x at t
    rw [a,c,t]
    by_cases hx : x ∈ tsupport (⇑φ)
    · rw [(flat x hx).eq_of_nhds,one_smul]
    · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  obtain ⟨v,hv,dv⟩ := rows
  rw [eq] at hv
  have first : v i = cutColumn (cutDeriv i φ) u + cutColumn φ (g i) :=
    tendsto_nhds_unique (difference_tendsto _ _ hv i)
      (difference_tendsto _ _ (cutColumn_gradient φ u g w) i)
  have next := dv i
  rw [first] at next
  have second : q i j =
      (cutColumn (cutDeriv j (cutDeriv i φ)) u + cutColumn (cutDeriv i φ) (g j)) +
      (cutColumn (cutDeriv j φ) (g i) + cutColumn φ (p i j)) :=
    tendsto_nhds_unique (difference_tendsto _ _ next j)
      (difference_tendsto _ _ (gradient_add (cutColumn_gradient (cutDeriv i φ) u g w)
        (cutColumn_gradient φ (g i) (p i) (d i))) j)
  have cost := compact_grad ψ hR sub f g p w d b
  have mass : ‖u‖ ≤ 3*R*(3*R*B) := (compact_mass ψ hR sub f g w k).trans
    (mul_le_mul_of_nonneg_left (cost k) (by positivity))
  rw [second,diff_add,diff_add,diff_add,add_sub_assoc,add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (cut_first _ u g w k h (cap.2.2 i j) ((dcap i).2.2 j k) mass (cost k))
      (cut_first _ _ (p j) (d j) k h (cap.2.1 i) (cap.2.2 i k) (cost j) (b j k))))
    ((norm_add_le _ _).trans (add_le_add
      (cut_first _ _ (p i) (d i) k h (cap.2.1 j) (cap.2.2 j k) (cost i) (b i k))
      (cut_comm φ k (cap.2.1 k) _ (b i j) h))))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

end ThermalCrystals.Ground.LiftRegularity
