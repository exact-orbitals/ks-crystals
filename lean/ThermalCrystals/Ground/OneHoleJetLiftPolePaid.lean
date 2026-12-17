import ThermalCrystals.Ground.OneHoleJetLiftPoleProduct
import ThermalCrystals.Ground.OneHoleJetLiftProjectedProduct

/-! # Singular derivative on the physical one-hole row

The signed increment and its principal kinetic term use one common
coordinate row V. Recover the original gate by the reciprocal identity.
The additional derivative cost of the primary pole uses only the
physical tag estimates on this row.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private reciprocal_bound reciprocal_action from ThermalCrystals.Ground.OneHoleJetLiftKinetic
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
attribute [local instance] InnerProductSpace.complexToReal

private def signedPoleBounds {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) : Prop :=
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧ ∀ χ : Cutoff 3,
      tsupport (⇑χ) ⊆ ball 0 R → ∀ p q m : ℕ,
      ∃ (B T U J Y : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let a := δ / 2 / (l : ℝ)
        let W := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
        let K := (oneHoleLiftGateMap S z a W (m+4)).restrictScalars ℝ
        let L := (gateCLM S n (oneHoleSmoothRep z a n *
          E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let K₀ := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p q)
          (m+5)).restrictScalars ℝ
        let β := E.oneHoleIncrementRep η hη c
        ∃ V v u f : Column 3 (ColumnSpace S n), OneHoleCoordRows χ V v B T ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (b (E.chartColumn c x))) ∧
          (∀ᵐ x ∂volume, u x = -(χ x • L (columnMult S (β x) (V x)))) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            u x = -(χ x • K₀ (columnMult S (β x) (b (E.chartColumn c x))))) ∧
          (∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (v x)))) ∧
          ‖u‖ ≤ Y ∧ OneHoleGradient u (3*Y) ∧ OneHoleHessian u (9*Y) ∧
          ‖f‖ ≤ 3*Y ∧ OneHoleGradient f U ∧
          ‖parentPrimaryPole Z u‖ ≤ oneHoleHardyCost Z (3*Y) ∧
          OneHoleGradient (parentPrimaryPole Z u) (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y)) ∧
          OneHoleGradient (u - parentPrimaryPole Z u - (1/2:ℝ) • f)
            (3*Y + (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y)) + (1/2)*U)

private theorem signed_pole_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a w : H} {t : ℝ} (h : a = -(t • w)) :
    ‖a‖ = |t| * ‖w‖ := by
  rw [h, norm_neg, norm_smul, Real.norm_eq_abs]

private theorem signed_pole_outside (χ : Cutoff 3) {R : ℝ}
    (sub : tsupport (⇑χ) ⊆ ball 0 R) (x : Phys) (hx : x ∉ ball (0 : Phys) R)
    {D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (a b : ℝ) (hb : 0 ≤ b) :
    |χ x| * a ≤ D * (C * b) := by
  have off : x ∉ tsupport (⇑χ) := fun h => hx (sub h)
  have zero : χ x = 0 := image_eq_zero_of_notMem_tsupport off
  rw [zero, abs_zero, zero_mul]
  exact mul_nonneg hD (mul_nonneg hC hb)

private theorem signed_pole_rows {S : Lattice} {n : ℕ} {χ : Cutoff 3}
    {V v : Column 3 (ColumnSpace S n)} {B T : ℝ} (hv : OneHoleCoordRows χ V v B T) :
    OneHolePhysicalTwo V B ∧ ‖v‖ ≤ 3*B := by
  have two : OneHolePhysicalTwo V B := by
    obtain ⟨g,t,w,d,r,s,b,_,_⟩ := hv
    exact ⟨g,t,w,d,r,s,b⟩
  have lap : ‖v‖ ≤ 3*B := by
    obtain ⟨_,t,_,_,_,_,bd,eq,_⟩ := hv
    rw [eq]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ => bd j j)
  exact ⟨two, lap⟩

private theorem signed_pole_mass {S : Lattice} {n : ℕ} {χ : Cutoff 3}
    (L : ColumnSpace S n →L[ℝ] ColumnSpace S n) (β : Phys → Rep n)
    {R B C D : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑χ) ⊆ ball 0 R)
    (cap : OneHoleCutBudget χ D)
    (pv : ∀ x ∈ ball (0 : Phys) R, ∀ y : ColumnSpace S n, ‖L (columnMult S (β x) y)‖ ≤ C * ‖y‖)
    (v f : Column 3 (ColumnSpace S n)) (lap : ‖v‖ ≤ 3*B)
    (rf : ∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (v x)))) :
    ‖f‖ ≤ 3*(D*C*B) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (cap.1 0)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left lap (mul_nonneg hD hC)).trans_eq (by ring))
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rf] with x h
  have nx : ‖f x‖ = |χ x| * ‖L (columnMult S (β x) (v x))‖ :=
    signed_pole_norm (H := ColumnSpace S n) (t := χ x)
      (w := L (columnMult S (β x) (v x))) h
  rw [nx, mul_assoc]
  by_cases hx : x ∈ ball (0 : Phys) R
  · exact mul_le_mul (cap.1 x) (pv x hx (v x)) (norm_nonneg _) hD
  · exact signed_pole_outside χ sub x hx hD hC
      ‖L (columnMult S (β x) (v x))‖ ‖v x‖ (norm_nonneg _)

private theorem signed_pole_assemble {S : Lattice} {n : ℕ} (χ : Cutoff 3)
    (K L K₀ : ColumnSpace S n →L[ℝ] ColumnSpace S n)
    (β : Phys → Rep n) (w : Phys → ColumnSpace S n)
    {R Z B T U J Y : ℝ} (V v f : Column 3 (ColumnSpace S n))
    (hv : OneHoleCoordRows χ V v B T)
    (rep : ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (w x))
    (gf : OneHoleGradient f U)
    (rf : ∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (v x))))
    (mf : ‖f‖ ≤ 3*Y)
    (act : ∀ x, L (columnMult S (β x) (K (w x))) = K₀ (columnMult S (β x) (w x)))
    (product : ∃ u : Column 3 (ColumnSpace S n),
      (∀ᵐ x ∂volume, u x = -(χ x • L (columnMult S (β x) (V x)))) ∧
      ‖u‖ ≤ Y ∧ OneHoleGradient u (3*Y) ∧ OneHoleHessian u (9*Y) ∧
      ‖parentPrimaryPole Z u‖ ≤ oneHoleHardyCost Z (3*Y) ∧
      OneHoleGradient (parentPrimaryPole Z u)
        (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y))) :
        ∃ V v u f : Column 3 (ColumnSpace S n), OneHoleCoordRows χ V v B T ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (w x)) ∧
          (∀ᵐ x ∂volume, u x = -(χ x • L (columnMult S (β x) (V x)))) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            u x = -(χ x • K₀ (columnMult S (β x) (w x)))) ∧
          (∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (v x)))) ∧
          ‖u‖ ≤ Y ∧ OneHoleGradient u (3*Y) ∧ OneHoleHessian u (9*Y) ∧
          ‖f‖ ≤ 3*Y ∧ OneHoleGradient f U ∧
          ‖parentPrimaryPole Z u‖ ≤ oneHoleHardyCost Z (3*Y) ∧
          OneHoleGradient (parentPrimaryPole Z u) (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y)) ∧
          OneHoleGradient (u - parentPrimaryPole Z u - (1/2:ℝ) • f)
            (3*Y + (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y)) + (1/2)*U) := by
  obtain ⟨u,read,mass,grad,second,pole,dpole⟩ := product
  refine ⟨V,v,u,f,hv,rep,read,?_,rf,mass,grad,second,mf,gf,pole,dpole,
    oneHole_gradient_sub (oneHole_gradient_sub grad dpole)
      (oneHole_gradient_smul gf (by norm_num : |(1/2:ℝ)| ≤ 1/2))⟩
  filter_upwards [read,rep] with x h he
  intro hx
  rw [h, he hx, act x]

private theorem signed_pole_bounds {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    signedPoleBounds M c hc hδ η hη hr hfit hclear := by
  delta signedPoleBounds
  obtain ⟨R,hR,hRc,hRo,rows⟩ := oneHole_signed_kinetic_gradient M c hc hδ η hη hr hfit hclear
  obtain ⟨A,L₀,hA,val⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  obtain ⟨P,L₁,_,word⟩ := oneHole_lower_four_half M c hc hδ η hη hr hfit hclear
  refine ⟨R,hR,hRc,hRo,?_⟩
  intro χ sub p q m
  obtain ⟨B,T,U,L₃,paid⟩ := rows χ sub p q m
  obtain ⟨D,cap⟩ := cut_budget_two χ
  let C := max (A*R) P
  have hC : 0 ≤ C := (mul_nonneg hA hR.le).trans (le_max_left _ _)
  refine ⟨B,T,U,D*A,D*C*B,max (max L₀ L₁) L₃,?_⟩
  intro l hl hL E S n z a W K L b K₀ β
  obtain ⟨h01,h₃⟩ := max_le_iff.mp hL
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h01
  obtain ⟨V,v,hv,rep,f,gf,rf⟩ := paid l hl h₃ E
  obtain ⟨two,lap⟩ := signed_pole_rows (S := S) (n := n) hv
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let df := fun i => E.oneHoleLowerWord η hη c [i]
  let dd := fun i j => E.oneHoleLowerWord η hη c [j, i]
  have price (β : Rep n) (cost : ∀ y, oneHoleSmoothRep z a n y ≠ 0 →
      |β y| ≤ C * E.oneHoleFieldFn η c r_obs (fun i => (y i).1)) (y : ColumnSpace S n) :
      ‖L (columnMult S β y)‖ ≤ C * ‖y‖ :=
    reciprocal_bound E η hη c r_obs z a β hC cost y
  have pos (y : SectorConfig n) : 0 ≤ E.oneHoleFieldFn η c r_obs (fun i => (y i).1) :=
    zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
  have pv (x : Phys) (hx : x ∈ ball 0 R) := price (β x) (fun y hy =>
    (val l hl h₀ E y hy x ((mem_ball_zero_iff.mp hx).trans_le hRo)).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (mem_ball_zero_iff.mp hx).le hA).trans (le_max_left _ _)) (pos y)))
  have pd (i : Fin 3) (x : Phys) (hx : x ∈ ball 0 R) := price (df i x) (fun y hy =>
    (word l hl h₁ E y hy x ((mem_ball_zero_iff.mp hx).trans_le hRo) [i] (by simp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos y)))
  have ps (i j : Fin 3) (x : Phys) (hx : x ∈ ball 0 R) := price (dd i j x) (fun y hy =>
    (word l hl h₁ E y hy x ((mem_ball_zero_iff.mp hx).trans_le hRo) [j, i] (by simp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos y)))
  have zero (x : Phys) (hx : x ∈ ball 0 R) (y : ColumnSpace S n) :
      ‖L (columnMult S (β x) y)‖ ≤ A*‖x‖*‖y‖ :=
    reciprocal_bound E η hη c r_obs z a (β x) (mul_nonneg hA (norm_nonneg x))
      (fun t ht => val l hl h₀ E t ht x ((mem_ball_zero_iff.mp hx).trans_le hRo)) y
  have product := oneHole_cut_product_pole Z L χ β df dd
    (E.continuous_oneHoleIncrementRep η hη c)
    (fun i => E.oneHoleLowerWord_continuous η hη c [i])
    (fun i j => E.oneHoleLowerWord_continuous η hη c [j, i])
    (fun i => E.oneHoleIncrementRep_line η hη c i)
    (fun i j => E.oneHoleLowerWord_line η hη c [i] j)
    hA hC sub cap pv pd ps zero V two
  have mf := signed_pole_mass (S := S) (n := n) L β hC sub cap pv v f lap rf
  exact signed_pole_assemble (S := S) (n := n) (Z := Z) (J := D*A) (Y := D*C*B)
    χ K L K₀ β (fun x => b (E.chartColumn c x)) V v f hv rep gf rf mf
    (fun x => reciprocal_action E η hη c r_obs z a p q (m+1) (β x) (b (E.chartColumn c x)))
    product

/-- Simultaneous physical bounds before any lifted trace hypothesis.
Here v is ΔV and f is the signed principal term in Δu. All constants
are chosen before the cell and its ground state. -/
theorem oneHole_signed_pole_gradient {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧ ∀ χ : Cutoff 3,
      tsupport (⇑χ) ⊆ ball 0 R → ∀ p q m : ℕ,
      ∃ (B T U J Y : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let a := δ / 2 / (l : ℝ)
        let W := E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q
        let K := (oneHoleLiftGateMap S z a W (m+4)).restrictScalars ℝ
        let L := (gateCLM S n (oneHoleSmoothRep z a n *
          E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let K₀ := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p q)
          (m+5)).restrictScalars ℝ
        let β := E.oneHoleIncrementRep η hη c
        ∃ V v u f : Column 3 (ColumnSpace S n), OneHoleCoordRows χ V v B T ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (b (E.chartColumn c x))) ∧
          (∀ᵐ x ∂volume, u x = -(χ x • L (columnMult S (β x) (V x)))) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            u x = -(χ x • K₀ (columnMult S (β x) (b (E.chartColumn c x))))) ∧
          (∀ᵐ x ∂volume, f x = -(χ x • L (columnMult S (β x) (v x)))) ∧
          ‖u‖ ≤ Y ∧ OneHoleGradient u (3*Y) ∧ OneHoleHessian u (9*Y) ∧
          ‖f‖ ≤ 3*Y ∧ OneHoleGradient f U ∧
          ‖parentPrimaryPole Z u‖ ≤ oneHoleHardyCost Z (3*Y) ∧
          OneHoleGradient (parentPrimaryPole Z u) (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y)) ∧
          OneHoleGradient (u - parentPrimaryPole Z u - (1/2:ℝ) • f)
            (3*Y + (J*oneHoleHardyCost Z B + oneHoleHardyCost Z (9*Y)) + (1/2)*U) := by
  exact signed_pole_bounds M c hc hδ η hη hr hfit hclear

end ThermalCrystals.Ground
