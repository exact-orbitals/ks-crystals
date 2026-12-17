import ThermalCrystals.Ground.OneHoleJetLiftProjectedRadial
import ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
import ThermalCrystals.Ground.OneHoleJetLiftDoubleHessian

/-! # Weak derivative of the principal kinetic product

Use the coordinate estimate on the difference of the kinetic column.
The coefficient difference acts on a translated L² column. Its bound
uses only the original first symbol derivative on the half-width gate.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private multiplierOp from ThermalCrystals.Ground.OneHoleJetLiftProduct
open private cutProduct cutProduct_ae
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond
open private reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

/-- The sign is included in the operator M. The principal and
commutator terms are formed from exactly the same kinetic column. -/
theorem oneHole_product_steps {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : Phys → H →L[ℝ] H)
    (u f : Column 3 H) {J B T : ℝ} (hJ : 0 ≤ J) (mass : ‖u‖ ≤ B)
    (val : ∀ᵐ x ∂volume, f x = M x (u x))
    (diff : ∀ (i : Fin 3) (x : Phys) (h : ℝ) (v : H),
      ‖h⁻¹ • (M (x + h • EuclideanSpace.single i 1) v - M x v)‖ ≤ J*‖v‖)
    (principal : ∀ (i : Fin 3) (h : ℝ), ∃ z : Column 3 H, ‖z‖ ≤ T ∧
      ∀ᵐ x ∂volume, z x = M x (difference (EuclideanSpace.single i 1) h u x)) :
    OneHoleGradient f (J*B + T) := by
  apply oneHole_gradient_of_steps
  intro i h
  let e := EuclideanSpace.single i (1:ℝ)
  let a := h • e
  obtain ⟨z,hz,ez⟩ := principal i h
  have step (w : Column 3 H) :
      ⇑(difference e h w) =ᵐ[volume] fun x => h⁻¹ • (w (x+a) - w x) := by
    filter_upwards [Lp.coeFn_smul h⁻¹ (translate a w - w),Lp.coeFn_sub (translate a w) w,
      translate_ae a w] with x b c d
    change (difference e h w) x = _ at b
    rw [b,Pi.smul_apply,c,Pi.sub_apply,d]
  have shift := (measurePreserving_add_right (volume : Measure Phys) a).quasiMeasurePreserving.ae_eq val
  have cost : ‖difference e h f - z‖ ≤ J*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (((translate a).norm_map u).le.trans mass) hJ)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (difference e h f) z,step f,step u,ez,val,shift,
      translate_ae a u] with x d s t q r b c
    change z x = M x (difference e h u x) at q
    change f (x+a) = M (x+a) (u (x+a)) at b
    change translate a u x = u (x+a) at c
    rw [d,Pi.sub_apply,s,q,t,r,b,c,map_smul,map_sub,← smul_sub,sub_sub_sub_cancel_right]
    exact diff i x h (u (x+a))
  have pay := (norm_add_le (difference e h f - z) z).trans (add_le_add cost hz)
  rwa [sub_add_cancel] at pay

end LiftRegularity

private theorem scalar_step (χ : Cutoff 3) (β : Phys → ℝ) (i : Fin 3)
    (s : ContDiff ℝ ∞ β) {R D A B : ℝ} (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (sub : tsupport (⇑χ) ⊆ ball 0 R) (cap : OneHoleCutBudget χ D)
    (val : ∀ x ∈ ball (0:Phys) R, |β x| ≤ A)
    (der : ∀ x ∈ ball (0:Phys) R, |fderiv ℝ β x (EuclideanSpace.single i 1)| ≤ B)
    (x : Phys) (h : ℝ) :
    |h⁻¹ * (χ (x+h • EuclideanSpace.single i 1) * β (x+h • EuclideanSpace.single i 1) -
      χ x * β x)| ≤ D*A+D*B := by
  let e := EuclideanSpace.single i (1:ℝ)
  let p := fun t : ℝ => x+t • e
  let g := fun t => χ (p t)*β (p t)
  let dg := fun t => cutDeriv i χ (p t)*β (p t) + χ (p t)*fderiv ℝ β (p t) e
  have line (t : ℝ) : HasDerivAt g (dg t) t := by
    have path : HasDerivAt p e t := by simpa [p] using ((hasDerivAt_id t).smul_const e).const_add x
    have a : HasDerivAt (fun u => χ (p u)) (cutDeriv i χ (p t)) t :=
      (χ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t path
    have b : HasDerivAt (fun u => β (p u)) (fderiv ℝ β (p t) e) t :=
      (s.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t path
    exact a.mul b
  have bd (t : ℝ) : ‖dg t‖ ≤ D*A+D*B := by
    rw [Real.norm_eq_abs]
    unfold dg
    by_cases ht : p t ∈ ball (0:Phys) R
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (cap.2.1 i _) (val _ ht) (abs_nonneg _) hD)
        (mul_le_mul (cap.1 _) (der _ ht) (abs_nonneg _) hD)
    · have out : p t ∉ tsupport (⇑χ) := fun h => ht (sub h)
      have off : p t ∉ tsupport (⇑(cutDeriv i χ)) :=
        fun h => out (tsupport_fderiv_apply_subset ℝ e h)
      have zero : χ (p t) = 0 := image_eq_zero_of_notMem_tsupport out
      rw [image_eq_zero_of_notMem_tsupport off,zero,zero_mul,zero_mul,add_zero,abs_zero]
      positivity
  have mv := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := dg) (C := D*A+D*B) (x := 0) (y := h)
    (fun t _ => (line t).hasDerivWithinAt) (fun t _ => bd t) (mem_univ _) (mem_univ _)
  by_cases hz : h = 0
  · rw [hz,inv_zero,zero_mul,abs_zero]
    positivity
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hz),mul_comm |h|]
  simpa only [g,p,e,zero_smul,add_zero,sub_zero,Real.norm_eq_abs] using mv

/-- First difference of the compact signed multiplier on the original gate. -/
theorem oneHole_axis_step {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (χ : Cutoff 3) (sub : tsupport (⇑χ) ⊆ ball 0 (r_obs/4)) :
    ∃ (J : ℝ) (L₀ : ℕ), 0 ≤ J ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let L := (gateCLM S n (oneHoleSmoothRep z a n *
        E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
      let G := oneHoleSignedCompactOp L χ (E.oneHoleIncrementRep η hη c)
      ∀ (i : Fin 3) (x : Phys) (h : ℝ) (v : ColumnSpace S n),
        ‖h⁻¹ • (G (x+h • EuclideanSpace.single i 1) v - G x v)‖ ≤ J * ‖v‖ := by
  let R := r_obs/4
  have hRo : R ≤ r_obs/4 := le_rfl
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨A,L₁,hA,val⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  obtain ⟨P,L₂,hP,der⟩ := oneHole_lower_four_half M c hc hδ η hη hr hfit hclear
  obtain ⟨D,d₀,d₁,d₂⟩ := cut_budget_two χ
  have hD : 0 ≤ D := (abs_nonneg _).trans (d₀ 0)
  let J := D*(A*R)+D*P
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨J,max L₁ L₂,hJ,?_⟩
  intro l hl hL E S n z a L G
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hL
  let β := E.oneHoleIncrementRep η hη c
  let F := fun x => χ x • β x
  let X := multiplierOp S n
  let Y := fun x => (-L).comp (X (F x))
  have eval (g : Rep n) (v : ColumnSpace S n) : X g v = columnMult S g v := gateCLM_apply _ _
  have act (x : Phys) (v : ColumnSpace S n) : Y x v = -(χ x • L (columnMult S (β x) v)) := by
    change -L (X (F x) v) = _
    rw [eval,show F x = χ x • β x from rfl,columnMult_smul_rep,map_smul]
  have op (x : Phys) (v : ColumnSpace S n) : G x v = Y x v := by
    rw [act]
    change χ x • -L (gateCLM S n (β x) v) = _
    rw [gateCLM_apply,smul_neg]
  intro i x h v
  rw [op,op]
  let y := x+h • EuclideanSpace.single i (1:ℝ)
  let g := h⁻¹ • (F y - F x)
  have cost (t : SectorConfig n) (ht : oneHoleSmoothRep z a n t ≠ 0) :
      |g t| ≤ J * E.oneHoleFieldFn η c r_obs (fun j => (t j).1) := by
    let H := E.oneHoleFieldFn η c r_obs (fun j => (t j).1)
    have pos : 0 ≤ H := zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
    have v₀ (w : Phys) (hw : w ∈ ball 0 R) : |β w t| ≤ A*R*H :=
      (val l hl l₁ E t ht w ((mem_ball_zero_iff.mp hw).trans_le hRo)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mem_ball_zero_iff.mp hw).le hA) pos)
    have v₁ (w : Phys) (hw : w ∈ ball 0 R) :
        |fderiv ℝ (fun x => β x t) w (EuclideanSpace.single i 1)| ≤ P*H :=
      der l hl l₂ E t ht w ((mem_ball_zero_iff.mp hw).trans_le hRo) [i] (by simp)
    have est := scalar_step χ (fun x => β x t) i (E.contDiff_oneHoleIncrementRep η hη c t)
      hD (by positivity : 0 ≤ A*R*H) (mul_nonneg hP pos) sub ⟨d₀,d₁,d₂⟩ v₀ v₁ x h
    exact est.trans_eq (show D*(A*R*H)+D*(P*H) = J*H by unfold J; ring)
  have e : h⁻¹ • (Y y v - Y x v) = -L (columnMult S g v) := by
    rw [← eval]
    change h⁻¹ • ((-L) (X (F y) v) - (-L) (X (F x) v)) = (-L) (X g v)
    dsimp only [g]
    let atV : Rep n →L[ℝ] ColumnSpace S n := (-L).comp (X.flip v)
    have step (a b : Rep n) (t : ℝ) : t • (atV a - atV b) = atV (t • (a - b)) := by
      have sub : atV (a - b) = atV a - atV b := map_sub atV a b
      have scale : atV (t • (a - b)) = t • atV (a - b) := map_smul atV t (a - b)
      exact (congrArg (fun z : ColumnSpace S n => t • z) sub.symm).trans scale.symm
    exact step (F y) (F x) h⁻¹
  change ‖h⁻¹ • (Y y v - Y x v)‖ ≤ _
  rw [e,norm_neg]
  exact reciprocal_bound E η hη c r_obs z a g hJ cost v

/-- The principal signed term of Δ(−χLβV) has a weak derivative with
a pre-cell bound. This statement concerns the product χLβΔV only.
Here χ is an arbitrary physical cutoff in the common tag ball. -/
theorem oneHole_signed_kinetic_gradient {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧ ∀ χ : Cutoff 3,
      tsupport (⇑χ) ⊆ ball 0 R → ∀ p q m : ℕ,
      ∃ (B T C : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let a := δ / 2 / (l : ℝ)
        let W := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
        let K := (oneHoleLiftGateMap S z a W (m+4)).restrictScalars ℝ
        let L := (gateCLM S n (oneHoleSmoothRep z a n *
          E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ V u : Column 3 (ColumnSpace S n), OneHoleCoordRows χ V u B T ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (b (E.chartColumn c x))) ∧
          ∃ f : Column 3 (ColumnSpace S n), OneHoleGradient f C ∧
            ∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (E.oneHoleIncrementRep η hη c x) (u x))) := by
  obtain ⟨R,hR,hRc,hRo,rows⟩ := oneHole_signed_kinetic_difference M c hc hδ η hη hr hfit hclear
  refine ⟨R,hR,hRc,hRo,?_⟩
  intro χ sub p q m
  obtain ⟨B,T,U,L₃,_,paid⟩ := rows χ sub p q m
  obtain ⟨J,L₂,hJ,steps⟩ := oneHole_axis_step M c hc hδ η hη hr hfit hclear χ
    (sub.trans (ball_subset_ball hRo))
  refine ⟨B,T,J*(3*B)+U,max L₂ L₃,?_⟩
  intro l hl hL E S n z a W K L b
  obtain ⟨l₂,l₃⟩ := max_le_iff.mp hL
  obtain ⟨V,u,hv,rep,principal⟩ := paid l hl l₃ E
  have mass : ‖u‖ ≤ 3*B := by
    obtain ⟨_,s,_,_,_,_,bd,eq,_⟩ := hv
    rw [eq]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ => bd j j)
  let β := E.oneHoleIncrementRep η hη c
  let F := fun x => χ x • β x
  let X := multiplierOp S n
  let Y := fun x => (-L).comp (X (F x))
  let f := cutProduct L χ β u
  have eval (g : Rep n) (v : ColumnSpace S n) : X g v = columnMult S g v := gateCLM_apply _ _
  have act (x : Phys) (v : ColumnSpace S n) : Y x v = -(χ x • L (columnMult S (β x) v)) := by
    change -L (X (F x) v) = _
    rw [eval,show F x = χ x • β x from rfl,columnMult_smul_rep,map_smul]
  have read : ∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (u x))) := by
    filter_upwards [cutProduct_ae L χ β (E.continuous_oneHoleIncrementRep η hη c) u] with x e
    unfold f
    rw [e,columnMult_smul_rep,map_smul]
  refine ⟨V,u,hv,rep,f,oneHole_product_steps Y u f hJ mass ?_ ?_ (T := U) ?_,read⟩
  · exact read.mono fun x hx => hx.trans (act x _).symm
  · intro i x h v
    have op (x : Phys) : oneHoleSignedCompactOp L χ β x v = Y x v := by
      rw [act]
      change χ x • -L (gateCLM S n (β x) v) = _
      rw [gateCLM_apply,smul_neg]
    have hs : ‖h⁻¹ • (oneHoleSignedCompactOp L χ β (x + h • EuclideanSpace.single i (1:ℝ)) v -
        oneHoleSignedCompactOp L χ β x v)‖ ≤ J * ‖v‖ := steps l hl l₂ E i x h v
    rw [op,op] at hs
    exact hs
  · intro i h
    obtain ⟨z₀,hz,ez⟩ := principal i h
    exact ⟨z₀,hz,ez.mono fun x hx => hx.trans (act x _).symm⟩

end ThermalCrystals.Ground
