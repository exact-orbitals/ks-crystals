import ThermalCrystals.Ground.OneHoleJetLiftProductSecond
import ThermalCrystals.Ground.OneHoleJetLiftLowerWord
import ThermalCrystals.Ground.OneHoleJetTailSetup

/-! # Physical kinetic trace of the signed weighted increment

Move one field power to the physical chart before taking tag derivatives.
The remaining symbol is the half-width gate times the increment divided
by the field amplitude, which is at least one. The spectator mask and
the reciprocal amplitude do not depend on the tag displacement.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private power_apply from ThermalCrystals.Ground.OneHoleJetLiftPower
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
attribute [local instance] InnerProductSpace.complexToReal

section Factor

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (r_obs : ℝ)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem reciprocal_action (z : Cell) (a : ℝ) (p q m : ℕ) (β : Rep n)
    (v : ColumnSpace S n) :
    let b := oneHoleSmoothRep z a n
    let L := gateCLM S n (b * E.oneHoleWeightRep η hη c r_obs (-1) 0)
    let J := oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) q) (m+3)
    let K := oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p q) (m+4)
    L (columnMult S β (J v)) = K (columnMult S β v) := by
  intro b L J K
  let W := E.oneHoleWeightRep η hη c r_obs p q
  let T := E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) q
  let U := E.oneHoleWeightRep η hη c r_obs (-1) 0
  have eq : (b * U) * (β * (oneHoleLiftPower b T (m+3) * b)) =
      oneHoleLiftPower b W (m+4) * (b * β) := by
    apply ContinuousMap.ext
    intro y
    let F := E.oneHoleFieldFn η c r_obs (fun i => (y i).1)
    have pos : 0 < F := zero_lt_one.trans_le (E.one_le_oneHoleFieldFn η c r_obs _)
    have inv : U y = F⁻¹ := by
      dsimp only [U,F]
      rw [E.oneHoleWeightRep_apply,Real.rpow_neg pos.le,Real.rpow_one,Real.rpow_zero,mul_one]
    have succ : T y = W y * F := by
      dsimp only [T,W,F]
      rw [E.oneHoleWeightRep_apply,E.oneHoleWeightRep_apply,Real.rpow_natCast,
        Real.rpow_natCast,Real.rpow_natCast,pow_succ]
      ring
    change (b y * U y) * (β y * (oneHoleLiftPower b T (m+3) y * b y)) =
      oneHoleLiftPower b W (m+4) y * (b y * β y)
    rw [power_apply,power_apply,inv,succ,pow_succ (b y) (m+3)]
    field_simp
    <;> ring
  change gateCLM S n (b*U) (columnMult S β
    (gateCLM S n (oneHoleLiftPower b T (m+3)) (oneHoleSmoothMask S n z a v))) =
      gateCLM S n (oneHoleLiftPower b W (m+4)) (oneHoleSmoothMask S n z a (columnMult S β v))
  simp only [gateCLM_apply,oneHoleSmoothMask_eq_columnMult,← columnMult_gate_mul]
  exact congrArg (fun f => columnMult S f v) eq

private theorem reciprocal_bound (z : Cell) (a : ℝ) (β : Rep n) {C : ℝ} (hC : 0 ≤ C)
    (pay : ∀ y, oneHoleSmoothRep z a n y ≠ 0 →
      |β y| ≤ C * E.oneHoleFieldFn η c r_obs (fun i => (y i).1))
    (v : ColumnSpace S n) :
    let b := oneHoleSmoothRep z a n
    let L := gateCLM S n (b * E.oneHoleWeightRep η hη c r_obs (-1) 0)
    ‖L (columnMult S β v)‖ ≤ C * ‖v‖ := by
  intro b L
  let U := E.oneHoleWeightRep η hη c r_obs (-1) 0
  have cap (y : SectorConfig n) : |((b*U)*β) y| ≤ C := by
    change |b y * U y * β y| ≤ C
    by_cases hy : b y = 0
    · rw [hy,zero_mul,zero_mul,abs_zero]
      exact hC
    let F := E.oneHoleFieldFn η c r_obs (fun i => (y i).1)
    have pos : 0 < F := zero_lt_one.trans_le (E.one_le_oneHoleFieldFn η c r_obs _)
    have inv : U y = F⁻¹ := by
      dsimp only [U,F]
      rw [E.oneHoleWeightRep_apply,Real.rpow_neg pos.le,Real.rpow_one,Real.rpow_zero,mul_one]
    rw [mul_assoc,inv,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pos)]
    refine (mul_le_of_le_one_left (by positivity) (abs_oneHoleSmoothRep_le z a n y)).trans ?_
    rw [inv_mul_le_iff₀ pos,mul_comm F]
    exact pay y hy
  change ‖gateCLM S n (b*U) (columnMult S β v)‖ ≤ _
  rw [gateCLM_apply,← columnMult_gate_mul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [columnMult_ae ((b*U)*β) v] with y e
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (cap _) (norm_nonneg _)

-- Fix the physical column and its three multiplier estimates before
-- choosing the outer radius and the volume threshold.
private theorem kinetic_cell (z : Cell) (a : ℝ) (p q m : ℕ)
    (raw : Phys → ColumnSpace S n) {s r R C D T : ℝ}
    (rs : r ≤ s) (hC : 0 ≤ C)
    (φ : Cutoff 3) (sub : tsupport (⇑φ) ⊆ ball 0 R)
    (one : ∀ x ∈ ball (0 : Phys) r, φ x = 1) (cap : OneHoleCutBudget φ D)
    (word : ∀ y : SectorConfig n, oneHoleSmoothRep z a n y ≠ 0 → ∀ x : Phys, ‖x‖ < R →
      ∀ w : List (Fin 3), w.length ≤ 4 →
        |E.oneHoleLowerWord η hη c w x y| ≤ C * E.oneHoleFieldFn η c r_obs (fun j => (y j).1))
    (v : Column 3 (ColumnSpace S n)) (paid : OneHolePhysicalTwo v T)
    (read : ∀ᵐ x ∂volume, x ∈ ball 0 s → v x = oneHoleLiftGateMap S z a
      (E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) q) (m+3) (raw x)) :
    let K := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p q) (m+4)).restrictScalars ℝ
    ∃ (u k : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
      HasHilbertWeakGradientN u (fun i => du i) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 r → u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (raw x))) ∧
      OneHoleKineticTrace r du k ∧
      (∫⁻ x in ball (0 : Phys) r, ‖k x‖ₑ^2) ≤ ENNReal.ofReal ((1/2 * (3*(9*(D*C*T))))^2) := by
  intro K
  let L := (gateCLM S n (oneHoleSmoothRep z a n *
    E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let f := E.oneHoleIncrementRep η hη c
  let df := fun i => E.oneHoleLowerWord η hη c [i]
  let dd := fun i j => E.oneHoleLowerWord η hη c [j, i]
  have price (β : Rep n) (cost : ∀ y, oneHoleSmoothRep z a n y ≠ 0 →
      |β y| ≤ C * E.oneHoleFieldFn η c r_obs (fun i => (y i).1)) (y : ColumnSpace S n) :
      ‖L (columnMult S β y)‖ ≤ C * ‖y‖ :=
    reciprocal_bound E η hη c r_obs z a β hC cost y
  have pv (x : Phys) (hx : x ∈ ball 0 R) := price (f x) (fun y hy =>
    word y hy x (mem_ball_zero_iff.mp hx) [] (by simp))
  have pd (i : Fin 3) (x : Phys) (hx : x ∈ ball 0 R) := price (df i x) (fun y hy =>
    word y hy x (mem_ball_zero_iff.mp hx) [i] (by simp))
  have ps (i j : Fin 3) (x : Phys) (hx : x ∈ ball 0 R) := price (dd i j x) (fun y hy =>
    word y hy x (mem_ball_zero_iff.mp hx) [j, i] (by simp))
  refine Exists.elim (oneHole_cut_product_kinetic L φ f df dd
    (E.continuous_oneHoleIncrementRep η hη c)
    (fun i => E.oneHoleLowerWord_continuous η hη c [i])
    (fun i j => E.oneHoleLowerWord_continuous η hη c [j, i])
    (fun i => E.oneHoleIncrementRep_line η hη c i)
    (fun i j => E.oneHoleLowerWord_line η hη c [i] j)
    hC sub one cap pv pd ps v paid) (fun u byTrace => ?_)
  refine Exists.elim byTrace (fun k byGrad => ?_)
  refine Exists.elim byGrad (fun du trace => ?_)
  refine ⟨u,k,du,trace.1,?_,trace.2.2⟩
  filter_upwards [trace.2.1,read] with x eq h hx
  rw [eq hx,h (ball_subset_ball rs hx)]
  exact congrArg Neg.neg (reciprocal_action E η hη c r_obs z a p q m (f x) (raw x))

end Factor

/-- The trace is paid before any harmonic projection. The constants are
independent of the cell, the degree, the shift and the choice of mode. -/
theorem oneHole_signed_increment_kinetic {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ p q m : ℕ,
      ∃ (V : ℝ) (L : ℕ), 0 ≤ V ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+4)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ (u k : Column 3 (ColumnSpace S n)) (du : Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN u (fun i => du i) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 r →
            u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x)))) ∧
          OneHoleKineticTrace r du k ∧
          (∫⁻ x in ball (0 : Phys) r, ‖k x‖ₑ^2) ≤ ENNReal.ofReal V := by
  refine Exists.elim (oneHole_tag_second_budget M c hc hδ η hη hr hfit hclear) (fun s tag => ?_)
  obtain ⟨C,L₀,hC,word⟩ := oneHole_lower_four_half M c hc hδ η hη hr hfit hclear
  let R := r_obs / 4
  let r := min s (R/2)
  have hR : 0 < R := by unfold R; positivity
  let core : ContDiffBump (0 : Phys) := ⟨R/2,3*R/4,half_pos hR,by linarith only [hR]⟩
  let φ : Cutoff 3 := ⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩
  have sub : tsupport (⇑φ) ⊆ ball 0 R := by
    change tsupport (⇑core) ⊆ ball (0 : Phys) R
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change 3*R/4 < R; linarith only [hR])
  have one (x : Phys) (hx : x ∈ ball 0 r) : φ x = 1 :=
    (core.eventuallyEq_one_of_mem_ball (ball_subset_ball (min_le_right _ _) hx)).eq_of_nhds
  obtain ⟨D,cap⟩ := cut_budget_two φ
  refine ⟨r,lt_min tag.1 (half_pos hR),(min_le_left _ _).trans tag.2.1,
    (min_le_left _ _).trans tag.2.2.1,?_⟩
  intro p q m
  refine Exists.elim (tag.2.2.2 (p+1) q m) (fun T tagT => ?_)
  refine Exists.elim tagT (fun L₃ row => ?_)
  refine ⟨(1/2 * (3*(9*(D*C*T))))^2,max L₀ L₃,sq_nonneg _,?_⟩
  intro l hl hL E S n z W K b
  obtain ⟨h₀,h₃⟩ := max_le_iff.mp hL
  refine Exists.elim (row.2 l hl h₃ E) (fun v proof => ?_)
  exact kinetic_cell E η hη c r_obs z (δ / 2 / (l : ℝ)) p q m (fun x => b (E.chartColumn c x))
    (s := s) (r := r) (R := R) (C := C) (D := D) (T := T)
    (min_le_left _ _) hC φ sub one cap (word l hl h₀ E) v proof.1 proof.2

end ThermalCrystals.Ground
