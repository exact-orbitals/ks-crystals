import ThermalCrystals.Ground.OneHoleJetLiftCoordinateSource
import ThermalCrystals.Ground.OneHoleJetLiftThree

/-! # Uniform physical kinetic differences with an interior coordinate

Use the original quarter-width column for the tested law, the previous
H² row for the target and the H² row with one more count for the IMS
error. All three coordinate cutoffs act on the same representative.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private cut_budget_three from ThermalCrystals.Ground.OneHoleJetLiftThree
open private mode_column_test from ThermalCrystals.Ground.OneHoleJetLiftMode
open private LiftRegularity.tag_tensor_law from ThermalCrystals.Ground.OneHoleJetLiftTag
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

def oneHoleCoordCut (χ : Cutoff 3) (j : Fin 3) : Cutoff 3 :=
  ⟨fun x => χ x * x j,
    χ.contDiff.mul (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).contDiff,
    χ.hasCompactSupport.mul_right,fun _ _ => trivial⟩

private theorem coord_caps (χ : Cutoff 3) :
    ∃ D : ℝ, OneHoleCutBudget χ D ∧ ∀ j, OneHoleCutBudget (oneHoleCoordCut χ j) D ∧
      ∀ i, OneHoleCutBudget (cutDeriv i (oneHoleCoordCut χ j)) D := by
  obtain ⟨C,a,b,c,_⟩ := cut_budget_three χ
  choose d hd using (fun j => cut_budget_three (oneHoleCoordCut χ j))
  obtain ⟨U,hu⟩ := (Set.finite_range d).bddAbove
  refine ⟨max C U,⟨fun x => (a x).trans (le_max_left _ _),
    fun i x => (b i x).trans (le_max_left _ _),
    fun i j x => (c i j x).trans (le_max_left _ _)⟩,?_⟩
  intro j
  have bd : d j ≤ max C U := (hu ⟨j,rfl⟩).trans (le_max_right _ _)
  obtain ⟨u,v,w,z⟩ := hd j
  exact ⟨⟨fun x => (u x).trans bd,fun i x => (v i x).trans bd,
    fun i k x => (w i k x).trans bd⟩,fun i => ⟨fun x => (v i x).trans bd,
    fun k x => (w i k x).trans bd,fun k l x => (z i k l x).trans bd⟩⟩

/-- The same Laplacian is used in all three coordinate estimates. -/
def OneHoleCoordRows {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (χ : Cutoff 3) (V u : Column 3 H) (B T : ℝ) : Prop :=
  ∃ (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H),
    HasHilbertWeakGradientN V (fun i => g i) ∧
    (∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) ∧
    ‖V‖ ≤ B ∧ (∀ i, ‖g i‖ ≤ B) ∧ (∀ i j, ‖p i j‖ ≤ B) ∧
    u = ∑ i, p i i ∧ ∀ (j k : Fin 3) (h : ℝ),
      ‖cutColumn (oneHoleCoordCut χ j) (difference (EuclideanSpace.single k 1) h u)‖ ≤ T

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem coord_rows (I : F →L[ℝ] H) (H₀ : F → Prop) (w : energyGraph 3 I)
    (f : Column 3 H) (Z t : ℝ) (U : Set Phys)
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, H₀ (energyTransverse I θ x)) →
        EnergyEquationAt I w θ (parentPrimaryPole Z (energyValue I w) + f) 0)
    (A : F →L[ℝ] F) (K J : H →L[ℝ] H) (C : ℝ) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖(Real.sqrt C • J) (I v)‖^2)
    (range : ∀ v, H₀ (A (A v))) (χ : Cutoff 3) (inside : tsupport (⇑χ) ⊆ U)
    {B D Y T N : ℝ} (ht : |t| ≤ N) (cap : OneHoleCutBudget χ D)
    (caps : ∀ j, OneHoleCutBudget (oneHoleCoordCut χ j) D ∧
      ∀ i, OneHoleCutBudget (cutDeriv i (oneHoleCoordCut χ j)) D)
    (src : ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ U → OneHoleCutBudget φ D →
      OneHoleGradient (tagMaskedColumn φ K (f - t • energyValue I w)) T)
    (V y : Column 3 H) (hv : OneHolePhysicalTwo V B) (hy : OneHolePhysicalTwo y Y)
    (same : ∀ᵐ x ∂volume, x ∈ U → V x = K (energyValue I w x))
    (loss : ∀ᵐ x ∂volume, x ∈ U → y x = J (energyValue I w x)) :
    let Q := D*B+D*B
    let S := oneHolePoleCoordCost Z Q + (T + N*Q)
    ∃ u, OneHoleCoordRows χ V u B (3*oneHoleCoordCost D B C S (4*D*Y) + D*(3*B)) := by
  intro Q S
  obtain ⟨g,p,weak,grad,vb,gb,pb⟩ := hv
  obtain ⟨l,r,wy,dy,yb,lb,rb⟩ := hy
  let P := energyValue I w
  let G := parentPrimaryPole Z P + f
  let u := ∑ i, p i i
  have mass : ‖u‖ ≤ 3*B := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => pb i i)
  have first (φ : Cutoff 3) (sub : tsupport (⇑φ) ⊆ U) (hφ : OneHoleCutBudget φ D) :
      OneHoleGradient (tagMaskedColumn φ K P) Q := by
    rw [oneHole_coord_match K P V same φ sub]
    exact oneHole_gradient_cut φ hφ.1 hφ.2.1 V g weak vb gb
  refine ⟨u,g,p,weak,grad,vb,gb,pb,rfl,?_⟩
  intro j k h
  let φ := oneHoleCoordCut χ j
  have sub : tsupport (⇑φ) ⊆ U := by
    change tsupport ((⇑χ) * (fun x : Phys => x j)) ⊆ U
    exact tsupport_mul_subset_left.trans inside
  obtain ⟨a,d⟩ := caps j
  have err : OneHoleHessian (tagMaskedColumn φ J P) (4*D*Y) := by
    rw [oneHole_coord_match J P y loss φ sub]
    exact oneHole_hessian_cut φ a y l r wy dy yb lb rb
  have force : OneHoleGradient (tagMaskedColumn φ K G) S := by
    have pole := oneHole_coord_pole Z j χ φ (fun _ => rfl) K P _
      (energyValue_gradient I w) (first χ inside cap)
    have reg := oneHole_gradient_add (src φ sub a) (oneHole_gradient_smul (first φ sub a) ht)
    have eq : tagMaskedColumn φ K (f - t • P) + t • tagMaskedColumn φ K P =
        tagMaskedColumn φ K f := by rw [map_sub,map_smul,sub_add_cancel]
    change OneHoleGradient (tagMaskedColumn φ K (f - t • P) + t • tagMaskedColumn φ K P) _ at reg
    rw [eq] at reg
    unfold G
    rw [map_add]
    exact oneHole_gradient_add pole reg
  refine oneHole_coord_difference φ k (a.2.1 k) u mass ?_ h
  change OneHoleGradient (tagCutMap φ (∑ i, p i i)) _
  rw [map_sum]
  exact oneHole_gradient_sum _ (fun i =>
    oneHole_coord_cut I H₀ w G base A K J C compat sym ims range φ sub a d err force
      V g p same weak grad vb gb pb i)

end LiftRegularity

/-- Uniform kinetic differences for one field power before the final
signed multiplication. The estimate is valid for every real step. -/
theorem oneHole_coord_physical {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧ ∀ χ : Cutoff 3,
      tsupport (⇑χ) ⊆ ball 0 R → ∀ p q m : ℕ,
      ∃ (B T : ℝ) (L : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ V u : Column 3 (ColumnSpace S n), OneHoleCoordRows χ V u B T ∧
          ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (b (E.chartColumn c x)) := by
  obtain ⟨s,L₀,hs,hsc,_,row⟩ := oneHole_lift_physical_row_half M c hc hδ η hη hr hfit hclear
  obtain ⟨shift,L₁,_,form⟩ := oneHole_shifted_form_realization_holds M c (δ/4) (by positivity)
  obtain ⟨r,hr₀,_,hro,tag⟩ := oneHole_tag_second_budget M c hc hδ η hη hr hfit hclear
  obtain ⟨r',hr',_,reg⟩ := oneHole_coord_regular M c hc hδ η hη hr hfit hclear
  obtain ⟨N,_,L₂,nuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  let R := min s (min r r')
  have sub : ball (0 : Phys) R ⊆ ball 0 s := ball_subset_ball (min_le_left _ _)
  have le : R ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have le' : R ≤ r' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,lt_min hs (lt_min hr₀ hr'),(min_le_left _ _).trans hsc,le.trans hro,?_⟩
  intro χ inside p q m
  obtain ⟨D,cap,caps⟩ := LiftRegularity.coord_caps χ
  obtain ⟨C,L₃,_,gate⟩ := oneHole_lift_power_gate M c hδ η hη r_obs p q (m+3)
  obtain ⟨B,L₄,_,value⟩ := tag p q (m+1)
  obtain ⟨Y,L₅,_,err⟩ := tag p (q+1) m
  obtain ⟨T,L₆,src⟩ := reg p q m D
  let X := D*B+D*B
  let U := oneHolePoleCoordCost Z X + (T + (|shift|+N)*X)
  refine ⟨B,3*oneHoleCoordCost D B C U (4*D*Y) + D*(3*B),
    max L₀ (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ L₆))))),?_⟩
  intro l hl hL E S n z W K b
  obtain ⟨l₀,l₁,l₂,l₃,l₄,l₅,l₆⟩ :=
    (show L₀ ≤ l ∧ L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l ∧ L₄ ≤ l ∧ L₅ ≤ l ∧ L₆ ≤ l by
      simpa only [max_le_iff] using hL)
  obtain ⟨g,-⟩ := E.exists_greenLocalRepresentative
  obtain ⟨Q⟩ := form l hl l₁ E g shift le_rfl
  obtain ⟨u,du,f,weak,read,act,test⟩ := row l hl l₀ E g shift Q
  let I := Q.evaluation.restrictScalars ℝ
  let w := energyOf I u du weak
  let P := I.compLpL 2 volume u
  let G := parentPrimaryPole Z P + f
  let a := δ / 2 / (l : ℝ)
  let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ))
    (m+3)).restrictScalars ℝ
  let H := fun v : Q.Carrier => OneHoleLiftTest z a (δ / 4 / (l : ℝ)) (Q.evaluation v)
  let t := shift + oneHoleNuclearPart M l hl g z 0
  have ht : |t| ≤ |shift|+N :=
    (abs_add_le _ _).trans (add_le_add le_rfl (nuc l hl l₂ E.cell.green_eq g))
  have base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
      (∀ᵐ x ∂volume, H (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0 :=
    LiftRegularity.tag_tensor_law I Q.evaluation_injective' H u du weak G R
      (fun ψ sm cp support v hv =>
        mode_column_test (inner ℝ (∫ x, ψ x • u x) v) (modeKinetic ψ (fun i => du i))
          (∫ x, ψ x • G x) (I v) (test ψ sm cp (support.trans sub) v hv))
  obtain ⟨A,compat,sym,range,ims⟩ := gate l hl l₃ E g shift Q
  obtain ⟨V,hv,rv⟩ := value l hl l₄ E
  obtain ⟨y,hy,ry⟩ := err l hl l₅ E
  have rd : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = b (E.chartColumn c x) :=
    read.mono fun _ h hx => h (sub hx)
  have same : ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = K (P x) := by
    filter_upwards [rd,rv] with x a₀ a₁ hx
    rw [a₀ hx]
    exact a₁ (ball_subset_ball le hx)
  have loss : ∀ᵐ x ∂volume, x ∈ ball 0 R → y x = J (P x) := by
    filter_upwards [rd,ry] with x a₀ a₁ hx
    rw [a₀ hx]
    exact a₁ (ball_subset_ball le hx)
  obtain ⟨v,hv'⟩ := LiftRegularity.coord_rows I H w f Z t (ball 0 R) base
    A K J C compat sym ims range χ inside ht cap caps
    (src l hl l₆ E R t f P le' rd (act.mono fun _ h hx => h (sub hx)))
    V y hv hy same loss
  exact ⟨V,v,hv',rv.mono fun _ h hx => h (ball_subset_ball le hx)⟩

end ThermalCrystals.Ground
