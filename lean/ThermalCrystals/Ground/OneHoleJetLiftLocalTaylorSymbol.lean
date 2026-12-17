import ThermalCrystals.Ground.OneHoleJetLiftLocalTaylorLine
import ThermalCrystals.Ground.OneHoleJetLiftLocalQuadCollar
import ThermalCrystals.Ground.OneHoleJetLiftModeGeometry

/-! # The actual signed operator for the degree-three Taylor expansion

The multiplier is diagonal on the ambient spectator space. The cutoff
keeps every coefficient estimate on the original physical chart, even
though the resulting table is defined globally. No form commutation is used.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

open private multiplierOp multiplier_sym from ThermalCrystals.Ground.OneHoleJetLiftProduct

namespace LiftRegularity
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Op" => H →L[ℝ] H
local notation "Word" => List (Fin 3)

private theorem rows_plus {k : ℕ} {C : ℝ} {F G : Word → Phys → Op}
    (f : OneHoleMatrixRows k C F) (g : OneHoleMatrixRows k C G) :
    OneHoleMatrixRows k (C+C) (fun w x => F w x + G w x) := by
  intro w hw
  obtain ⟨c,s,b,d⟩ := f w hw
  obtain ⟨c',s',b',d'⟩ := g w hw
  refine ⟨c.add c',fun x => (s x).add (s' x),?_,?_⟩
  · intro x y
    rw [ContinuousLinearMap.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (b x y) (b' x y))
  · intro h i x
    have a := d h i x
    have e := d' h i x
    unfold HasLineDerivAt at a e ⊢
    exact a.add e

private theorem rows_join {k : ℕ} {C : ℝ} (f : Phys → Op) (c : Continuous f)
    (s : ∀ x, (f x).toLinearMap.IsSymmetric) (b : ∀ x y, ‖f x y‖ ≤ C*‖y‖)
    (G : Fin 3 → Word → Phys → Op) (h : ∀ i, OneHoleMatrixRows k C (G i))
    (d : ∀ i x, HasLineDerivAt ℝ f (G i [] x) x (EuclideanSpace.single i (1:ℝ))) :
    ∃ F : Word → Phys → Op, F [] = f ∧ OneHoleMatrixRows (k+1) C F := by
  let F := fun w : Word => List.reverseRecOn (motive := fun _ => Phys → Op) w f (fun a i _ => G i a)
  have nil : F [] = f := by simp [F]
  have snoc (a : Word) (i : Fin 3) : F (a++[i]) = G i a := by simp [F]
  refine ⟨F,nil,?_⟩
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    rw [nil]
    refine ⟨c,s,b,?_⟩
    intro _ i x
    rw [show F [i] = G i [] from snoc [] i]
    exact d i x
  | append_singleton a i _ =>
    intro l
    obtain ⟨c',s',b',d'⟩ := h i a (by simpa using l)
    rw [snoc]
    refine ⟨c',s',b',?_⟩
    intro lt j x
    rw [show F (j::(a++[i])) = G i (j::a) from snoc (j::a) i]
    exact d' (by simpa using lt) j x

private theorem signed_rows {N : ℕ} {R C D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (F : Word → Phys → Op) (c : ∀ w, Continuous (F w))
    (sym : ∀ w x, (F w x).toLinearMap.IsSymmetric)
    (line : ∀ w i x, HasLineDerivAt ℝ (F w) (F (i::w) x) x (EuclideanSpace.single i (1:ℝ)))
    (bd : ∀ w : Word, w.length ≤ N → ∀ x ∈ ball 0 R, ∀ y, ‖F w x y‖ ≤ C*‖y‖)
    (k : ℕ) (w : Word) (len : k+w.length ≤ N) (χ : Cutoff 3)
    (sub : tsupport (⇑χ) ⊆ ball 0 R) (cap : OneHoleLocalCap k χ D) :
    ∃ G : Word → Phys → Op, G [] = (fun x => (-χ x) • F w x) ∧
      OneHoleMatrixRows k (2^k*(D*C)) G := by
  induction k generalizing w χ with
  | zero =>
    refine ⟨fun _ x => (-χ x) • F w x,rfl,?_⟩
    intro v l
    refine ⟨χ.continuous.neg.smul (c w),fun x =>
      (sym w x).smul (c := -χ x) (by simp),?_,fun h => (Nat.not_lt_zero _ h).elim⟩
    intro x y
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_neg,pow_zero,one_mul,
      mul_assoc]
    by_cases hx : x ∈ ball (0:Phys) R
    · exact mul_le_mul (LiftRegularity.oneHole_cap_zero cap x) (bd w (by omega) x hx y) (norm_nonneg _) hd
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (sub h)),abs_zero,zero_mul]
      positivity
  | succ k ih =>
    let T := (2:ℝ)^k*(D*C)
    have low := LiftRegularity.oneHole_cap_down cap
    have ds (i : Fin 3) : tsupport (⇑(cutDeriv i χ)) ⊆ ball 0 R :=
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans sub
    rw [OneHoleLocalCap] at cap
    choose A a ha using fun i => ih (i::w) (by rw [List.length_cons]; omega) χ sub low
    choose B b hb using fun i => ih w (by omega) (cutDeriv i χ) (ds i) (cap.2 i)
    let G := fun i v x => A i v x + B i v x
    have next (i : Fin 3) : OneHoleMatrixRows k (T+T) (G i) := rows_plus (ha i) (hb i)
    rw [show (2:ℝ)^(k+1)*(D*C) = T+T by unfold T; ring]
    refine rows_join (fun x => (-χ x) • F w x) (χ.continuous.neg.smul (c w))
      (fun x => (sym w x).smul (c := -χ x) (by simp)) ?_ G next ?_
    · intro x y
      have lo := ih w (by omega) χ sub low
      obtain ⟨U,r,cost⟩ := lo
      have e := (cost [] (by simp)).2.2.1 x y
      rw [r] at e
      have ht : 0 ≤ T := by unfold T; positivity
      exact e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) (norm_nonneg _))
    · intro i x
      let e := EuclideanSpace.single i (1:ℝ)
      have d : HasDerivAt (fun t : ℝ => χ (x + t • e)) (cutDeriv i χ x) 0 :=
        (χ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt e
      have df : HasDerivAt (fun t : ℝ => F w (x+t • e)) (F (i::w) x) 0 := line w i x
      have prod := d.neg.smul df
      change HasDerivAt (fun t : ℝ => (-χ (x+t • e)) • F w (x+t • e)) _ 0 at prod
      simpa only [G,a i,b i,Pi.neg_apply,zero_smul,add_zero,HasLineDerivAt,e] using prod

end
end LiftRegularity

private theorem tag_signed_table {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (N : ℕ) (χ : Cutoff 3) (sub : tsupport (⇑χ) ⊆ ball 0 (r_obs/4)) :
    ∃ (D : ℝ) (L₀ : ℕ), 0 ≤ D ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let L := (gateCLM S n (oneHoleSmoothRep z a n *
        E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
      ∃ G : List (Fin 3) → Phys → ColumnSpace S n →L[ℝ] ColumnSpace S n,
        OneHoleMatrixRows N D G ∧ G [] 0 = 0 ∧
        ∀ x y, G [] x y = -(χ x • L (columnMult S (E.oneHoleIncrementRep η hη c x) y)) := by
  obtain ⟨L₀,words⟩ := oneHole_lower_word_budget M c hc hδ η hη hr hfit hclear
  obtain ⟨C,hC,bound⟩ := words N
  obtain ⟨D,hD,cap⟩ := oneHole_local_cap N χ
  refine ⟨2^N*(D*C),L₀,by positivity,?_⟩
  intro l hl hL E S n z a L
  let b := oneHoleSmoothRep z a n * E.oneHoleWeightRep η hη c r_obs (-1) 0
  let U := (multiplierOp S n).comp (ContinuousLinearMap.mul ℝ (Rep n) b)
  let f := E.oneHoleLowerWord η hη c
  let F := fun w x => U (f w x)
  have applyU (g : Rep n) (v : ColumnSpace S n) : U g v = L (columnMult S g v) := by
    change gateCLM S n (b*g) v = gateCLM S n b (columnMult S g v)
    rw [gateCLM_apply,gateCLM_apply,columnMult_gate_mul]
  have paid (w : List (Fin 3)) (len : w.length ≤ N) (x : Phys) (hx : x ∈ ball 0 (r_obs/4))
      (v : ColumnSpace S n) : ‖F w x v‖ ≤ C * ‖v‖ := by
    unfold F
    rw [applyU]
    exact bound l hl hL E w len x hx v
  obtain ⟨G,root,rows⟩ := LiftRegularity.signed_rows (N := N) hC hD F
    (fun w => U.continuous.comp (E.oneHoleLowerWord_continuous η hη c w))
    (fun w x => multiplier_sym (b*f w x))
    (fun w i x => U.hasFDerivAt.comp_hasDerivAt 0 (E.oneHoleLowerWord_line η hη c w i x))
    paid N [] (by simp) χ sub cap
  have nil : f [] = E.oneHoleIncrementRep η hη c := by
    funext x
    apply ContinuousMap.ext
    intro q
    rfl
  have zero : G [] 0 = 0 := by
    have e : E.oneHoleIncrementRep η hη c 0 = 0 := by
      apply ContinuousMap.ext
      intro q
      rw [GroundCell.oneHoleIncrementRep_apply,sub_self] <;> rfl
    rw [root]
    change (-χ 0) • U (f [] 0) = 0
    rw [nil,e]
    exact (congrArg _ (map_zero U)).trans (smul_zero _)
  refine ⟨G,rows,zero,?_⟩
  intro x y
  rw [root]
  change ((-χ x) • U (f [] x)) y = _
  rw [ContinuousLinearMap.smul_apply,nil,applyU,neg_smul]

end ThermalCrystals.Ground
