import ThermalCrystals.Ground.GenericAngularTaylorForm

/-! # Bounded sesquilinear jets from scalar derivatives of the chart form -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- Scalar-pair derivatives actually define a bounded sesquilinear form on the
spectators. The coefficient bound and the resulting operator norm are uniform in
the Hilbert dimension. -/
theorem exists_angular_scalar_jet (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) (z : Phys) (j : ℕ)
    (v : Fin j → Phys) (hs : ∀ a b : Q, ContDiffAt ℝ j (fun x => F x a b) z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ a b : Q, ‖iteratedFDeriv ℝ j (fun x => F x a b) z‖ ≤ C*‖a‖*‖b‖) :
    ∃ A : Q →L⋆[ℂ] Q →L[ℂ] ℂ, ‖A‖ ≤ C*∏ i, ‖v i‖ ∧
      ∀ a b, A a b = iteratedFDeriv ℝ j (fun x => F x a b) z v := by
  let f := fun a b : Q => iteratedFDeriv ℝ j (fun x => F x a b) z v
  have add_l (a₁ a₂ b : Q) : f (a₁+a₂) b = f a₁ b+f a₂ b := by
    have e : (fun x => F x (a₁+a₂) b) = (fun x => F x a₁ b)+(fun x => F x a₂ b) := by
      funext x; simp
    simp only [f,e,iteratedFDeriv_add_apply (hs a₁ b) (hs a₂ b),_root_.add_apply]
  have smul_l (c : ℂ) (a b : Q) : f (c • a) b = (starRingEnd ℂ c) • f a b := by
    have e : (fun x => F x (c • a) b) = (starRingEnd ℂ c) • (fun x => F x a b) := by
      funext x; simp
    simp only [f,e,iteratedFDeriv_const_smul_apply (hs a b),_root_.smul_apply]
  have add_r (a b₁ b₂ : Q) : f a (b₁+b₂) = f a b₁+f a b₂ := by
    have e : (fun x => F x a (b₁+b₂)) = (fun x => F x a b₁)+(fun x => F x a b₂) := by
      funext x; simp
    simp only [f,e,iteratedFDeriv_add_apply (hs a b₁) (hs a b₂),_root_.add_apply]
  have smul_r (c : ℂ) (a b : Q) : f a (c • b) = c • f a b := by
    have e : (fun x => F x a (c • b)) = c • (fun x => F x a b) := by funext x; simp
    simp only [f,e,iteratedFDeriv_const_smul_apply (hs a b),_root_.smul_apply]
  let G := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) f add_l smul_l add_r smul_r
  have h (a b : Q) : ‖G a b‖ ≤ (C*∏ i, ‖v i‖)*‖a‖*‖b‖ := by
    change ‖iteratedFDeriv ℝ j (fun x => F x a b) z v‖ ≤ _
    apply ((iteratedFDeriv ℝ j (fun x => F x a b) z).le_opNorm v).trans
    exact (mul_le_mul_of_nonneg_right (hb a b) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq (by ring)
  exact ⟨G.mkContinuous₂ _ h,G.mkContinuous₂_norm_le (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _)) h,fun _ _ => rfl⟩

/-- The entire physical Taylor polynomial and its Q-to-Q* remainder follow from
scalar-pair chart regularity. Both the polynomial and every fixed Cartesian
coefficient are constructed from these data; no operator-valued smoothness or
Taylor-identification premise is needed. -/
theorem exists_angular_form_taylor_polynomial (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) {U : Set Phys}
    (hU : IsOpen U) (h0 : (0:Phys) ∈ U) (n : ℕ)
    (hs : ∀ a b : Q, ContDiffOn ℝ (n+1) (fun y => F y a b) U) (C : ℕ → ℝ)
    (hC : ∀ j, 0 ≤ C j) (hb : ∀ j ≤ n+1, ∀ z ∈ U, ∀ a b : Q,
      ‖iteratedFDeriv ℝ j (fun y => F y a b) z‖ ≤ C j*‖a‖*‖b‖) :
    ∃ A : (j : Fin (n+1)) → (Fin j.val → Fin 3) → Q →L⋆[ℂ] Q →L[ℂ] ℂ,
      (∀ j σ, ‖A j σ‖ ≤ C j.val) ∧
      ∀ x : Phys, (∀ t ∈ Icc (0:ℝ) 1, t • x ∈ U) →
        ‖F x - ∑ j : Fin (n+1), ∑ σ : Fin j.val → Fin 3,
          peval (angularJetMonomial σ) x • ((j.val.factorial:ℝ)⁻¹ • A j σ)‖ ≤
            C (n+1)*‖x‖^(n+1)/(n.factorial:ℝ) := by
  have coeff (j : Fin (n+1)) (σ : Fin j.val → Fin 3) := exists_angular_scalar_jet F 0 j.val
    (fun i => EuclideanSpace.single (σ i) (1:ℝ))
    (fun a b => ((hs a b).of_le (by exact_mod_cast j.isLt.le) 0 h0).contDiffAt (hU.mem_nhds h0))
    (hC _) (hb _ j.isLt.le 0 h0)
  choose A bound val using coeff
  refine ⟨A,(fun j σ => by simpa using bound j σ),?_⟩
  intro x hseg
  let P := fun x : Phys => ∑ j : Fin (n+1), ∑ σ : Fin j.val → Fin 3,
    peval (angularJetMonomial σ) x • ((j.val.factorial:ℝ)⁻¹ • A j σ)
  apply angularTaylor_scalar_form_remainder F P hU n x hseg (hC _) hs (fun t ht => hb _ le_rfl _ (hseg t ht))
  intro a b
  rw [←Fin.sum_univ_eq_sum_range]
  unfold P
  simp only [_root_.sum_apply,_root_.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [angularTaylorTerm_expansion]
  apply Finset.sum_congr rfl
  intro σ _
  rw [val]

end ThermalCrystals.Ground.ColumnEngine
