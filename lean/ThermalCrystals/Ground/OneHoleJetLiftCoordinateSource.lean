import ThermalCrystals.Ground.OneHoleJetLiftCoordinateCut
import ThermalCrystals.Ground.OneHoleJetLiftKinetic
import ThermalCrystals.Ground.LiftRadialDriftDerivativeBudget

/-! # The actual pole and regular source on a coordinate cutoff

The centre is unchanged. Multiplication by xⱼ turns the primary pole
into a direction cosine. The remaining source uses the signed product
at the next field weight and the original scalar form shift.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

def oneHolePoleCoordCost (Z Q : ℝ) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, (Real.sqrt ((liftDriftConstant Z j [i])^2 *
    ((2/(((3 : ℕ) : ℝ)-2))^2 * (3 * Q^2))) + |liftDriftConstant Z j []| * |Q|)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem pole_dir (Z : ℝ) (j : Fin 3) (u : Column 3 H) {Q : ℝ}
    (h : OneHoleGradient u Q) :
    OneHoleGradient (jetColumn (fun x => liftDriftComponent Z j x • u x))
      (oneHolePoleCoordCost Z Q) := by
  obtain ⟨du,weak,b⟩ := h
  obtain ⟨_,_,d⟩ := radial_drift_column_gradient (by decide : 2 < 3) Z j u du weak
  have sq : (∑ k, ‖du k‖^2) ≤ 3 * Q^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ)
        (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (b k) 2)
  refine ⟨_,d,fun i => ?_⟩
  unfold oneHolePoleCoordCost
  refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin 3 =>
    ∑ i : Fin 3, (Real.sqrt ((liftDriftConstant Z j [i])^2 *
      ((2/(((3 : ℕ) : ℝ)-2))^2 * (3 * Q^2))) + |liftDriftConstant Z j []| * |Q|))
    (fun _ _ => by positivity) (Finset.mem_univ j))
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin 3 =>
    Real.sqrt ((liftDriftConstant Z j [i])^2 *
      ((2/(((3 : ℕ) : ℝ)-2))^2 * (3 * Q^2))) + |liftDriftConstant Z j []| * |Q|)
    (fun _ _ => by positivity) (Finset.mem_univ i))
  exact (radial_drift_derivative_budget (by decide : 2 < 3) Z j i u du weak).trans
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left sq (sq_nonneg _)) (sq_nonneg _)))
      (mul_le_mul (le_abs_self _) ((b i).trans (le_abs_self Q)) (norm_nonneg _) (abs_nonneg _)))

/-- The primary pole has a bounded weak gradient after the coordinate
cut. No derivative of the pole alone occurs. -/
theorem oneHole_coord_pole (Z : ℝ) (j : Fin 3) (χ φ : Cutoff 3)
    (eq : ∀ x, φ x = χ x * x j) (K : H →L[ℝ] H)
    (P : Column 3 H) (dP : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN P (fun i => dP i)) {Q : ℝ}
    (h : OneHoleGradient (tagMaskedColumn χ K P) Q) :
    OneHoleGradient (tagMaskedColumn φ K (parentPrimaryPole Z P))
      (oneHolePoleCoordCost Z Q) := by
  let u := tagMaskedColumn χ K P
  have val := (liftDriftComponent_memLp_top (by decide : 2 < 3) Z j).smul (r := 2) (Lp.memLp u)
  have same : tagMaskedColumn φ K (parentPrimaryPole Z P) =
      jetColumn (fun x => liftDriftComponent Z j x • u x) := by
    apply Lp.ext
    filter_upwards [tagMaskedColumn_ae φ K (parentPrimaryPole Z P),parentPrimaryPole_ae Z P dP weak,
      jetColumn_ae val,tagMaskedColumn_ae χ K P] with x a b c e
    change u x = χ x • K (P x) at e
    change jetColumn (fun x => liftDriftComponent Z j x • u x) x =
      liftDriftComponent Z j x • u x at c
    rw [a,b,c,e,eq]
    simp only [map_smul,liftDriftComponent,smul_smul]
    congr 1
    ring
  rw [same]
  exact pole_dir Z j u h

end LiftRegularity

open private reciprocal_action reciprocal_bound from ThermalCrystals.Ground.OneHoleJetLiftKinetic

namespace LiftRegularity
open private cutProduct cutProduct_ae cutProduct_weak cutDiff_le
  from ThermalCrystals.Ground.OneHoleJetLiftProductSecond

-- Do the real/complex scalar cancellation on a plain Hilbert column.
private theorem coord_sub_read {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (f P : Column 3 H) (t : ℝ) (X : Phys → H → H) {R : ℝ}
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 R → f x = (t : ℂ) • P x - X x (P x)) :
    ∀ᵐ x ∂volume, x ∈ ball 0 R → (f - t • P : Column 3 H) x = -X x (P x) := by
  filter_upwards [Lp.coeFn_sub f (t • P),Lp.coeFn_smul t P,act] with x s d h hx
  have scale : (t : ℂ) • P x = t • P x := IsScalarTower.algebraMap_smul ℂ t (P x)
  rw [s,Pi.sub_apply,d,Pi.smul_apply,h hx,scale,sub_right_comm,sub_self,zero_sub]

section
variable {S : Lattice} {n : ℕ}
local notation "Y" => ColumnSpace S n
local notation "U" => Column 3 (ColumnSpace S n)

private theorem coord_cut_eq (K L : Y →L[ℝ] Y) (φ : Cutoff 3)
    (β : Phys → Rep n) (cf : Continuous β) (v f P : U) (t : ℝ) {R : ℝ}
    (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 R → f x = (t : ℂ) • P x - columnMult S (β x) (P x))
    (link : ∀ᵐ x ∂volume, x ∈ ball 0 R →
      L (columnMult S (β x) (v x)) = K (columnMult S (β x) (P x))) :
    tagMaskedColumn φ K (f - t • P) = cutProduct L φ β v := by
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae φ K (f - t • P),cutProduct_ae L φ β cf v,
    coord_sub_read f P t (fun x y => columnMult S (β x) y) act,link] with x h u e a
  have left : tagMaskedColumn φ K (f - t • P) x = φ x • K ((f - t • P : U) x) := h
  rw [left,u,columnMult_smul_rep,map_smul]
  by_cases hx : x ∈ ball (0 : Phys) R
  · have step : (f - t • P : U) x = -columnMult S (β x) (P x) := e hx
    rw [step,map_neg,smul_neg,a hx]
  · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (sub h))
    rw [hz,zero_smul,zero_smul,neg_zero]

private theorem coord_cut_gradient (L : Y →L[ℝ] Y) (φ : Cutoff 3)
    (β : Phys → Rep n) (dβ : Fin 3 → Phys → Rep n)
    (cf : Continuous β) (cd : ∀ i, Continuous (dβ i))
    (line : ∀ i x, HasLineDerivAt ℝ β (dβ i x) x (EuclideanSpace.single i (1:ℝ)))
    {R C D T : ℝ} (hC : 0 ≤ C) (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (cap : OneHoleCutBudget φ D)
    (pv : ∀ x ∈ ball (0 : Phys) R, ∀ y : Y, ‖L (columnMult S (β x) y)‖ ≤ C * ‖y‖)
    (pd : ∀ i, ∀ x ∈ ball (0 : Phys) R, ∀ y : Y, ‖L (columnMult S (dβ i x) y)‖ ≤ C * ‖y‖)
    (v : U) (paid : OneHolePhysicalTwo v T) :
    OneHoleGradient (cutProduct L φ β v) (3*(D*C*T)) := by
  refine Exists.elim paid (fun g byG => ?_)
  refine Exists.elim byG (fun _ row => ?_)
  exact ⟨_,cutProduct_weak L φ β dβ cf cd line v g row.1,
    cutDiff_le L φ β dβ cf cd v g hC sub cap.1 cap.2.1 pv pd row.2.2.1 row.2.2.2.1⟩

end
end LiftRegularity

/-- First derivative of the regular part with a fixed half-width gate.
The only additional weight is on an existing physical H² row. -/
theorem oneHole_coord_regular {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r_obs / 4 ∧ ∀ (p q m : ℕ) (D : ℝ),
      ∃ (T : ℝ) (L : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∀ (R t : ℝ) (f P : Column 3 (ColumnSpace S n)), R ≤ r →
          (∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (E.chartColumn c x)) →
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            f x = (t : ℂ) • P x - columnMult S (E.oneHoleIncrementRep η hη c x) (P x)) →
          ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ ball 0 R → OneHoleCutBudget φ D →
            OneHoleGradient (tagMaskedColumn φ K (f - t • P)) T := by
  refine Exists.elim (oneHole_tag_second_budget M c hc hδ η hη hr hfit hclear) (fun r tag => ?_)
  have hr₀ := tag.1
  have hro := tag.2.2.1
  obtain ⟨A,L₀,hA,val⟩ := oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear
  obtain ⟨B,L₁,_,der⟩ := oneHole_lower_four_half M c hc hδ η hη hr hfit hclear
  refine ⟨r,hr₀,hro,?_⟩
  intro p q m D
  refine Exists.elim (tag.2.2.2 (p+1) q m) (fun V byV => ?_)
  refine Exists.elim byV (fun L₂ row => ?_)
  let C := max (A*r) B
  have hC : 0 ≤ C := (mul_nonneg hA hr₀.le).trans (le_max_left _ _)
  refine ⟨3*(D*C*V),max L₀ (max L₁ L₂),?_⟩
  intro l hl hL E S n z W K b R t f P le rd act φ sub cap
  obtain ⟨l₀,l₁,l₂⟩ := (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l by simpa only [max_le_iff] using hL)
  refine Exists.elim (row.2 l hl l₂ E) (fun v data => ?_)
  let a := δ / 2 / (l : ℝ)
  let L := (gateCLM S n (oneHoleSmoothRep z a n *
    E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
  let β := E.oneHoleIncrementRep η hη c
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let dβ := fun i => E.oneHoleLowerWord η hη c [i]
  have cf := E.continuous_oneHoleIncrementRep η hη c
  have cd := fun i => E.oneHoleLowerWord_continuous η hη c [i]
  have link : ∀ᵐ x ∂volume, x ∈ ball 0 R →
      L (columnMult S (β x) (v x)) = K (columnMult S (β x) (P x)) := by
    filter_upwards [rd,data.2] with x h u hx
    rw [h hx,u (ball_subset_ball le hx)]
    exact reciprocal_action E η hη c r_obs z a p q m (β x) (b (E.chartColumn c x))
  rw [coord_cut_eq K L φ β cf v f P t sub act link]
  have price (β₀ : Rep n) (cost : ∀ y, oneHoleSmoothRep z a n y ≠ 0 →
      |β₀ y| ≤ C * E.oneHoleFieldFn η c r_obs (fun i => (y i).1)) (y : ColumnSpace S n) :
      ‖L (columnMult S β₀ y)‖ ≤ C * ‖y‖ :=
    reciprocal_bound E η hη c r_obs z a β₀ hC cost y
  have pos (y : SectorConfig n) : 0 ≤ E.oneHoleFieldFn η c r_obs (fun i => (y i).1) :=
    zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
  have pv (x : Phys) (hx : x ∈ ball 0 R) := price (β x) (fun y hy =>
    (val l hl l₀ E y hy x ((mem_ball_zero_iff.mp hx).trans_le (le.trans hro))).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        ((mem_ball_zero_iff.mp hx).le.trans le) hA).trans (le_max_left _ _)) (pos y)))
  have pd (i : Fin 3) (x : Phys) (hx : x ∈ ball 0 R) := price (dβ i x) (fun y hy =>
    (der l hl l₁ E y hy x ((mem_ball_zero_iff.mp hx).trans_le (le.trans hro)) [i] (by simp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pos y)))
  exact coord_cut_gradient L φ β dβ cf cd (fun i => E.oneHoleIncrementRep_line η hη c i)
    hC sub cap pv pd v data.1

end ThermalCrystals.Ground
