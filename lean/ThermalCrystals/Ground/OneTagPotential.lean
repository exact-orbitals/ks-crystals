module

public import ThermalCrystals.Ground.OneHoleJetLiftForm
public import ThermalCrystals.Ground.OneHoleJetIncrementBound
public import ThermalCrystals.Ground.CoordinateFamily
public import ThermalCrystals.Ground.ExteriorMultiplier
public import ThermalCrystals.Ground.OneTagMasks

/-! Outside the hole the displacement increment of the one-tag potential is smooth and its
derivatives are bounded by the spectator field amplitude uniformly in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier SpectatorSymbol
open LiftRegularity

/-- The configurations outside the hole of width `δ / l`. -/
abbrev OneHoleExterior {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c : Phys) (δ : ℝ) :
    Set (SectorConfig (spectators M l)) :=
  twoHoleExteriorSet (spectators M l) (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) c) (δ / l)

/-- **The increment of the potential as a smooth function on the exterior.** -/
theorem exists_oneTag_increment {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (η : NeutralSmear) {ρ r_obs : ℝ}
    (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs) (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ)
    (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ L₀ : ℕ, ∀ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (_ : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
      ∃ F : Phys → C(OneHoleExterior M l hl c δ, ℝ), ContDiffOn ℝ ∞ F (ball 0 (r_obs / 8)) ∧
        (∀ x ∈ ball (0 : Phys) (r_obs / 8), ∀ q, F x q = E.oneHoleIncrementRep η hη c x q.val) ∧
        ∀ d ≤ N, ∀ x ∈ ball (0 : Phys) (r_obs / 8), ∀ q : OneHoleExterior M l hl c δ,
          oneHoleSmoothRep (reducePosition (Λ.supercell l hl) c) (δ / l) (spectators M l) q.val ≠ 0 →
          ∀ v : Fin d → Phys, |iteratedFDeriv ℝ d F x v q| ≤
            C * E.oneHoleFieldFn η c r_obs (fun i => (q.val i).1) * ∏ i, ‖v i‖ := by
  have hρ := hη.radius_pos
  have T : 0 ≤ ‖toCoordCLM Λ‖ := norm_nonneg _
  obtain ⟨L₁, inj⟩ := exists_supercell_injectivity_gt Λ (r_obs / 2)
  obtain ⟨L₂, clear⟩ := oneHole_lift_clear_increment_of_fit M c hc (δ := δ) η hη hr
    (hfit.trans (by linarith)) hclear
  obtain ⟨L₃, K₀, hK₀, value⟩ := oneHoleIncrementRep_le M c hδ hc.separated η hη hr hfit hclear
  obtain ⟨L₄, jets⟩ := oneHoleJet_increment_jets M c hδ hc.separated η hη hr hfit hclear
  choose K hK bound using jets
  refine ⟨max (max L₁ L₂) (max L₃ L₄), fun N => ⟨K₀ * r_obs + ∑ d ∈ Finset.range N, K d, ?_, ?_⟩⟩
  · exact add_nonneg (mul_nonneg hK₀ hr.le) (Finset.sum_nonneg fun d _ => hK d)
  intro l hl hL E g
  have hL₁ : L₁ ≤ l := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL₂ : L₂ ≤ l := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL₃ : L₃ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL₄ : L₄ ≤ l := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  let S := Λ.supercell l hl
  have fit : ‖toCoordCLM Λ‖ * (r_obs / 2 + r_obs / 2) < 2 * δ := by nlinarith
  obtain ⟨F, smooth, eval⟩ := oneTag_model M l hl E.cell.green_eq g (n := spectators M l)
    (reducePosition S c) (reducePosition S c) (reducePosition S c) (δ / l) (half_pos hr) (inj l hl hL₁).le
    (fun x hx q i => by
      have ex : dist (c + x) c ≤ r_obs / 2 := by simpa [dist_eq_norm] using hx.le
      have h := oneHoleSupport_excludes_orbital (p := (0, 0, q.val)) hl ex fit
        (fun i => (q.property i).1) i
      rw [greenProjection_add] at h
      exact h)
    (fun x hx j t h => by
      have hx' := twoHole_nuclear_clearance M l hl (c := c) (x := x) (r := r_obs / 2)
        hc.separated (by linarith) j t h
      rw [greenProjection_add] at hx'
      exact hx'.ne_zero (half_pos hr))
  have e : r_obs / 2 / 4 = r_obs / 8 := by ring
  rw [e] at smooth eval
  have residual (x : Phys) (hx : x ∈ ball (0 : Phys) (r_obs / 8))
      (q : OneHoleExterior M l hl c δ) : F x q = E.oneHoleIncrementRep η hη c x q.val := by
    rw [eval x (mem_ball_zero_iff.mp hx), ← oneHoleResidualIncrement_eq_oneTag]
    exact clear l hl hL₂ E g x (by linarith [mem_ball_zero_iff.mp hx]) (0, 0, q.val)
      fun i => (q.property i).1
  refine ⟨F, smooth, residual, fun d hd x hx q hq v => ?_⟩
  have hx' := mem_ball_zero_iff.mp hx
  have amplitude : 0 ≤ E.oneHoleFieldFn η c r_obs (fun i => (q.val i).1) :=
    zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
  have P : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  have sum : 0 ≤ ∑ d ∈ Finset.range N, K d := Finset.sum_nonneg fun d _ => hK d
  cases d with
  | zero =>
    rw [iteratedFDeriv_zero_apply, residual x hx, Fin.prod_univ_zero, mul_one]
    refine (value l hl hL₃ E g q.val hq x (by linarith)).trans
      (mul_le_mul_of_nonneg_right ?_ amplitude)
    have := mul_le_mul_of_nonneg_left (by linarith : ‖x‖ ≤ r_obs) hK₀
    linarith
  | succ d =>
    let ev : C(OneHoleExterior M l hl c δ, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
    have at_x : ContDiffAt ℝ (d + 1 : ℕ) F x :=
      (smooth.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    have near : (fun x => twoHoleOneTagIncrement M l hl g (reducePosition S c) x q.val) =ᶠ[𝓝 x]
        ev ∘ F := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (eval y (mem_ball_zero_iff.mp hy) q).symm
    have read : iteratedFDeriv ℝ (d + 1) F x v q = iteratedFDeriv ℝ (d + 1)
        (fun x => twoHoleOneTagIncrement M l hl g (reducePosition S c) x q.val) x v := by
      rw [(near.iteratedFDeriv ℝ (d + 1)).eq_of_nhds,
        ev.iteratedFDeriv_comp_left at_x le_rfl]
      rfl
    rw [read, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_of_opNorm_le
      (bound d l hl hL₄ E g q.val hq x (by linarith)) v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ amplitude) P)
    have one := Finset.single_le_sum (f := K) (fun d _ => hK d) (Finset.mem_range.mpr hd)
    have := mul_nonneg hK₀ hr.le
    linarith

section Extension

variable {S : Lattice} {n : ℕ} {s : Set (SectorConfig n)} [CompactSpace s] {J : Rep n}

/-- Multiplication of a column by `J` and by a function on the exterior. -/
def exteriorSymbolMult (S : Lattice) (hJ : ∀ q ∉ s, J q = 0) :
    C(s, ℝ) →L[ℝ] ColumnSpace S n →L[ℝ] ColumnSpace S n :=
  (symbolColumnMultL S).comp (zeroExtension hJ)

theorem exteriorSymbolMult_apply (hJ : ∀ q ∉ s, J q = 0) (F : C(s, ℝ)) :
    exteriorSymbolMult S hJ F = symbolColumnMult S (zeroExtension hJ F) := rfl

theorem norm_exteriorSymbolMult_le (hJ : ∀ q ∉ s, J q = 0) (F : C(s, ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ q : s, |J q.val * F q| ≤ B) : ‖exteriorSymbolMult S hJ F‖ ≤ B := by
  refine norm_symbolColumnMult_le (g := zeroExtension hJ F) hB fun q => ?_
  by_cases h : q ∈ s
  · rw [zeroExtension_of_mem hJ F h]
    exact bound ⟨q, h⟩
  · rwa [zeroExtension_of_notMem hJ F h, abs_zero]

/-- Products of symbols that agree on the exterior give the same operators. -/
theorem symbolColumnMult_exteriorSymbolMult {g g' J' : Rep n} (hJ : ∀ q ∉ s, J q = 0) (hJ' : ∀ q ∉ s, J' q = 0)
    (eq : ∀ q ∈ s, g q * J q = J' q * g' q) (F : C(s, ℝ)) (v : ColumnSpace S n) :
    symbolColumnMult S g (exteriorSymbolMult S hJ F v) = exteriorSymbolMult S hJ' F (symbolColumnMult S g' v) := by
  rw [exteriorSymbolMult_apply, exteriorSymbolMult_apply, ← symbolColumnMult_mul, ← symbolColumnMult_mul]
  have same : g * zeroExtension hJ F = zeroExtension hJ' F * g' := by
    ext q
    by_cases h : q ∈ s
    · rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, zeroExtension_of_mem hJ F h,
        zeroExtension_of_mem hJ' F h, ← mul_assoc, eq q h]
      ring
    · rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, zeroExtension_of_notMem hJ F h,
        zeroExtension_of_notMem hJ' F h, mul_zero, zero_mul]
  rw [same]

end Extension

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l
variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (r_obs : ℝ)

theorem oneTagMask_eq_zero {δ w : ℝ} (hδ : 0 < δ) (h : δ / l ≤ w) :
    ∀ q ∉ OneHoleExterior M l hl c δ, oneHoleSmoothRep (reducePosition S c) w n q = 0 := by
  intro q hq
  by_contra nonzero
  have hw : 0 < w := (div_pos hδ (Nat.cast_pos.mpr hl)).trans_le h
  have mem := mem_oneHoleSupport_of_smoothRep_ne_zero hw nonzero
  have far (i : Fin n) : 2 * (δ / l) ≤ dist (reducePosition S c) (q i).1 :=
    (mul_le_mul_of_nonneg_left h zero_le_two).trans (mem i)
  exact hq fun i => ⟨far i, far i⟩

theorem oneTagWeightedMask_eq_zero {δ w : ℝ} (hδ : 0 < δ) (h : δ / l ≤ w) (m : ℝ) :
    ∀ q ∉ OneHoleExterior M l hl c δ, E.oneTagWeightedMask η hη c r_obs w m q = 0 := fun q hq => by
  rw [oneTagWeightedMask_apply, oneTagMask_eq_zero c hδ h q hq, zero_mul]

/-- The ratio of successive weighted masks bounds the spectator field amplitude. -/
theorem abs_oneTagWeightedMask_mul_field_le (w : ℝ) (q : SectorConfig n) :
    |E.oneTagWeightedMask η hη c r_obs w (-1) q| * E.oneHoleFieldFn η c r_obs (fun i => (q i).1) ≤ 1 := by
  set A := E.oneHoleFieldFn η c r_obs fun i => (q i).1
  set B := oneHoleCountFn M l hl c fun i => (q i).1
  have hA : 1 ≤ A := E.one_le_oneHoleFieldFn η c r_obs _
  have hB : 1 ≤ B := one_le_oneHoleCountFn (hl := hl) c _
  have A0 : 0 < A := zero_lt_one.trans_le hA
  have B0 : 0 < B := zero_lt_one.trans_le hB
  have J0 : 0 ≤ oneHoleSmoothRep (reducePosition S c) w n q :=
    oneHoleSmoothSymbol_nonneg _ w n (0, 0, q)
  have J1 := oneHoleSmoothRep_le_one (reducePosition S c) w n q
  have value : E.oneTagWeightedMask η hη c r_obs w (-1) q =
      oneHoleSmoothRep (reducePosition S c) w n q * (A⁻¹ * B⁻¹) := by
    rw [oneTagWeightedMask_apply, oneHoleWeightRep_apply, Real.rpow_neg_one, Real.rpow_neg_one]
  rw [value, abs_of_nonneg (by positivity)]
  have e : oneHoleSmoothRep (reducePosition S c) w n q * (A⁻¹ * B⁻¹) * A =
      oneHoleSmoothRep (reducePosition S c) w n q * B⁻¹ := by field_simp
  rw [e]
  exact (mul_le_mul J1 (inv_le_one_of_one_le₀ hB) (inv_nonneg.mpr B0.le) zero_le_one).trans_eq
    (one_mul 1)

/-- The bounds of the potential on the exterior, with the field amplitude. -/
structure OneTagJets {δ : ℝ} (a C : ℝ) (N : ℕ) (F : Phys → C(OneHoleExterior M l hl c δ, ℝ)) :
    Prop where
  smooth : ContDiffOn ℝ ∞ F (ball 0 a)
  bound : ∀ d ≤ N, ∀ x ∈ ball (0 : Phys) a, ∀ q : OneHoleExterior M l hl c δ,
    oneHoleSmoothRep (reducePosition S c) (δ / l) n q.val ≠ 0 → ∀ v : Fin d → Phys,
      |iteratedFDeriv ℝ d F x v q| ≤
        C * E.oneHoleFieldFn η c r_obs (fun i => (q.val i).1) * ∏ i, ‖v i‖

private theorem norm_coordinate_le (i : Fin 6) : ‖tagX (EuclideanSpace.single i (1:ℝ))‖ ≤ 1 := by
  set z : Euclid 6 := EuclideanSpace.single i (1:ℝ) with hz
  have unit : ∑ k : Fin (3 + 3), z k ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq z
    rw [hz, PiLp.norm_single, norm_one, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  rw [Fin.sum_univ_add] at unit
  exact (norm_tagX z).trans_le (Real.sqrt_le_one.mpr
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq unit))

section Jets

variable {η c r_obs}
variable {δ a C r : ℝ} {N : ℕ} {F : Phys → C(OneHoleExterior M l hl c δ, ℝ)}

/-- The masked potentials of the steps are smooth families with one bound. -/
theorem OneTagJets.family (jets : E.OneTagJets η c r_obs a C N F) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hr : r ≤ a) {w : ℝ} (h : 2 * (δ / l) ≤ w) :
    SmoothFamily (tagBall r r) N C fun b z =>
      (-exteriorSymbolMult S (E.oneTagWeightedMask_eq_zero η hη c r_obs hδ
        ((le_mul_of_one_le_left (by positivity) one_le_two).trans h) (-1)))
        (wordDerivative (fun i => tagX (EuclideanSpace.single i (1:ℝ))) F b.toList (tagX z)) := by
  have hl' : (0:ℝ) < δ / l := div_pos hδ (Nat.cast_pos.mpr hl)
  have sub (z : Euclid 6) (hz : z ∈ tagBall r r) : tagX z ∈ ball (0 : Phys) a :=
    mem_ball_zero_iff.mpr (hz.1.trans_le hr)
  refine SmoothFamily.of_contDiffOn (tagX : Euclid 6 →L[ℝ] Phys) _ isOpen_ball jets.smooth
    sub fun b hb z hz => ?_
  rw [_root_.neg_apply, norm_neg]
  refine norm_exteriorSymbolMult_le _ _ hC fun q => ?_
  by_cases nonzero : oneHoleSmoothRep (reducePosition S c) (δ / l) n q.val = 0
  · have off : oneHoleSmoothRep (reducePosition S c) w n q.val = 0 := by
      have plateau := oneHoleSmoothRep_mul_of_scale (reducePosition S c) hl' h n q.val
      rw [← plateau, nonzero, zero_mul]
    rw [oneTagWeightedMask_apply, off, zero_mul, zero_mul, abs_zero]
    exact hC
  have bound := jets.bound b.length hb _ (sub z hz) q nonzero
    fun k => tagX (EuclideanSpace.single (b.get k) (1:ℝ))
  have unit : ∏ k, ‖tagX (EuclideanSpace.single (b.get k) (1:ℝ))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => norm_coordinate_le _
  have weight := E.abs_oneTagWeightedMask_mul_field_le η hη c r_obs w q.val
  have A : 0 ≤ E.oneHoleFieldFn η c r_obs fun i => (q.val i).1 :=
    zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
  rw [abs_mul]
  calc _ ≤ |E.oneTagWeightedMask η hη c r_obs w (-1) q.val| *
        (C * E.oneHoleFieldFn η c r_obs (fun i => (q.val i).1) * 1) :=
        mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left unit (mul_nonneg hC A)))
          (abs_nonneg _)
    _ = C * (|E.oneTagWeightedMask η hη c r_obs w (-1) q.val| *
        E.oneHoleFieldFn η c r_obs (fun i => (q.val i).1)) := by ring
    _ ≤ C := mul_le_of_le_one_right hC weight

include hη in
/-- At one cell size the potential before the masks is bounded. -/
theorem OneTagJets.exists_bound (jets : E.OneTagJets η c r_obs a C N F) (hC : 0 ≤ C)
    (hδ : 0 < δ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ ball (0 : Phys) a,
      ‖(-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c hδ le_rfl) (F x) :
        ColumnSpace S n →L[ℝ] ColumnSpace S n)‖ ≤ B := by
  set W := E.oneHoleWeightRep η hη c r_obs 1 0
  have hB : 0 ≤ C * ‖W‖ := mul_nonneg hC (norm_nonneg _)
  refine ⟨C * ‖W‖, hB, fun x hx => ?_⟩
  rw [norm_neg]
  refine norm_exteriorSymbolMult_le _ _ hB fun q => ?_
  by_cases nonzero : oneHoleSmoothRep (reducePosition S c) (δ / l) n q.val = 0
  · rwa [nonzero, zero_mul, abs_zero]
  have weight : E.oneHoleFieldFn η c r_obs (fun i => (q.val i).1) = W q.val := by
    rw [oneHoleWeightRep_apply, Real.rpow_one, Real.rpow_zero, mul_one]
  have bound := jets.bound 0 (Nat.zero_le _) x hx q nonzero Fin.elim0
  rw [iteratedFDeriv_zero_apply, Fin.prod_univ_zero, mul_one, weight] at bound
  have J0 : 0 ≤ oneHoleSmoothRep (reducePosition S c) (δ / l) n q.val :=
    oneHoleSmoothSymbol_nonneg _ _ n (0, 0, q.val)
  rw [abs_mul, abs_of_nonneg J0]
  refine (mul_le_of_le_one_left (abs_nonneg _) (oneHoleSmoothRep_le_one _ _ n _)).trans
    (bound.trans ?_)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (W.norm_coe_le_norm q.val)) hC

theorem OneTagJets.continuousOn (jets : E.OneTagJets η c r_obs a C N F) (hδ : 0 < δ) (hr : r ≤ a) :
    ContinuousOn (fun z : Euclid 6 =>
      (-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c hδ le_rfl)) (F (tagX z))) (tagBall r r) :=
  (ContinuousLinearMap.continuous _).comp_continuousOn (jets.smooth.continuousOn.comp
    tagX.continuous.continuousOn fun _ hz => mem_ball_zero_iff.mpr (hz.1.trans_le hr))

/-- A weighted mask passes through the potential, which takes one factor and leaves the
successor. -/
theorem oneTagWeightedMask_potential (hδ : 0 < δ) {w w' : ℝ} (h : δ / l ≤ w) (h' : 2 * w ≤ w') (m : ℝ)
    (le : δ / l ≤ w') (G : C(OneHoleExterior M l hl c δ, ℝ)) (f : ColumnSpace S n) :
    symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' m)
        ((-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c hδ le_rfl) G) f) =
      (-exteriorSymbolMult S (E.oneTagWeightedMask_eq_zero η hη c r_obs hδ le (-1))) G
        (symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w (m + 1)) f) := by
  have hl' : (0:ℝ) < δ / l := div_pos hδ (Nat.cast_pos.mpr hl)
  have key := symbolColumnMult_exteriorSymbolMult (oneTagMask_eq_zero (M := M) (hl := hl) c hδ le_rfl)
    (E.oneTagWeightedMask_eq_zero η hη c r_obs hδ le (-1)) (g := E.oneTagWeightedMask η hη c r_obs w' m)
    (g' := E.oneTagWeightedMask η hη c r_obs w (m + 1)) (fun q _ => ?_) G f
  · rw [_root_.neg_apply, _root_.neg_apply, map_neg, key]
    rfl
  · rw [← E.oneTagWeightedMask_zero η hη c r_obs, ← ContinuousMap.mul_apply, ← ContinuousMap.mul_apply,
      E.oneTagWeightedMask_mul η hη c r_obs hl' (by linarith),
      E.oneTagWeightedMask_mul η hη c r_obs (hl'.trans_le h) h', add_zero, neg_add_cancel_comm_assoc]

end Jets

end GroundCell

end ThermalCrystals.Ground
