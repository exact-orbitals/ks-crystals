module

public import ThermalCrystals.Ground.TagIncrementSystem

/-! # The increment of the potential on the exterior of the holes

Multiplication by a continuous function on the exterior of the holes, extended by zero, is a bounded
operator on the columns that depends continuously on the function (`continuous_sharpMult`). Behind a
mask it agrees with the multiplication by a smoothed symbol (`symbolMult_sharp`). The increment
`B(x, y) = A(x, y) - A(0, y)` of the potential is of this form (`twoHoleBMultiplier_eq_sharp`). -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity

section Sharp

variable (X : Lattice) {n : ℕ} {s : Set (SectorConfig n)} [CompactSpace s]

open Classical in
/-- A function on the exterior `s`, extended by zero. -/
def sharpSymbol (G : C(s, ℝ)) (p : TwoColumnIndex n) : ℝ :=
  if h : p.2.2.2 ∈ s then G ⟨p.2.2.2, h⟩ else 0

omit [CompactSpace s] in
theorem measurable_sharpSymbol (hs : MeasurableSet s) (G : C(s, ℝ)) :
    Measurable (sharpSymbol G) := by
  classical
  have ms : MeasurableSet {p : TwoColumnIndex n | p.2.2.2 ∈ s} :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) hs
  refine Measurable.dite (s := {p : TwoColumnIndex n | p.2.2.2 ∈ s})
    (f := fun p => G ⟨p.1.2.2.2, p.2⟩) (g := fun _ => 0) ?_ measurable_const ms
  exact G.continuous.measurable.comp (Measurable.subtype_mk
    ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_subtype_coe))

theorem abs_sharpSymbol_le (G : C(s, ℝ)) (p : TwoColumnIndex n) : |sharpSymbol G p| ≤ ‖G‖ := by
  rw [sharpSymbol]
  split_ifs with h
  · exact G.norm_coe_le_norm _
  · rw [abs_zero]
    exact norm_nonneg G

/-- Multiplication of the columns by a function on the exterior `s`. -/
def sharpMult (G : C(s, ℝ)) : ColumnSpace' X n →L[ℂ] ColumnSpace' X n :=
  spectatorMul' X n (sharpSymbol G)

variable {X}

theorem sharpMult_ae (hs : MeasurableSet s) (G : C(s, ℝ)) (v : ColumnSpace' X n) :
    ⇑(sharpMult X G v) =ᵐ[twoTagColumnMeasure X n] fun p => (sharpSymbol G p : ℂ) * v p :=
  spectatorMul'_coe (measurable_sharpSymbol hs G) (abs_sharpSymbol_le G) v

theorem sharpMult_sub (hs : MeasurableSet s) (G G' : C(s, ℝ)) :
    sharpMult X G - sharpMult X G' = sharpMult X (G - G') := by
  ext1 v
  refine Lp.ext ?_
  filter_upwards [sharpMult_ae hs G v, sharpMult_ae hs G' v, sharpMult_ae hs (G - G') v,
    Lp.coeFn_sub (sharpMult X G v) (sharpMult X G' v)] with p h₁ h₂ h₃ h₄
  refine h₄.trans (Eq.trans ?_ h₃.symm)
  rw [Pi.sub_apply, h₁, h₂, ← sub_mul, ← Complex.ofReal_sub]
  refine congrArg (fun t : ℝ => (t : ℂ) * v p) ?_
  rw [sharpSymbol, sharpSymbol, sharpSymbol]
  split_ifs
  · rfl
  · exact sub_zero 0

theorem continuous_sharpMult (hs : MeasurableSet s) :
    Continuous (sharpMult X : C(s, ℝ) → ColumnSpace' X n →L[ℂ] ColumnSpace' X n) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun G G' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, sharpMult_sub hs, NNReal.coe_one, one_mul]
  exact norm_spectatorMul'_le (measurable_sharpSymbol hs _) (norm_nonneg _) (abs_sharpSymbol_le _)

/-- Behind a mask `g` the smoothed symbol and the sharp one agree. -/
theorem symbolMult_sharp (hs : MeasurableSet s) {g J J' : Rep n} (hJ : ∀ q ∉ s, J q = 0)
    (hg : ∀ q ∉ s, g q = 0) (eq : ∀ q ∈ s, g q * J q * J' q = g q) (G : C(s, ℝ))
    (v : ColumnSpace' X n) :
    symbolMult X g (exteriorMult X hJ G (symbolMult X J' v)) = symbolMult X g (sharpMult X G v) := by
  rw [exteriorMult_apply, ← symbolMult_mul, ← symbolMult_mul]
  refine Lp.ext ?_
  filter_upwards [symbolMult_ae (g * zeroExtension hJ G * J') v, symbolMult_ae g (sharpMult X G v),
    sharpMult_ae hs G v] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← mul_assoc, ← Complex.ofReal_mul]
  refine congrArg (fun t : ℝ => (t : ℂ) * v p) ?_
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, sharpSymbol]
  split_ifs with h
  · rw [zeroExtension_of_mem hJ G h]
    linear_combination (G ⟨p.2.2.2, h⟩) * eq _ h
  · rw [hg _ h, zero_mul, zero_mul, zero_mul]

end Sharp

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs δ : ℝ)
  {a C : ℝ} {K last : ℕ} {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {F : Phys × Phys → C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ)}

/-- The increment of the potential from the axis, as a multiplication on the exterior. -/
theorem twoHoleBMultiplier_eq_sharp (hn : 2 ≤ M.q * l ^ 3)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F) {x y : Phys}
    (hz : (x, y) ∈ ball (0 : Phys × Phys) a) :
    Γ.twoHoleBMultiplier hn gr c R ((8 * δ) / (2:ℝ) ^ last) x y =
      sharpMult S (F (x, y) - F (0, y)) := by
  have hz' : ((0 : Phys), y) ∈ ball (0 : Phys × Phys) a := by
    rw [mem_ball_zero_iff] at hz ⊢
    exact (max_le ((norm_zero (E := Phys)).le.trans (norm_nonneg _))
      (norm_snd_le (x, y))).trans_lt hz
  refine congrArg (spectatorMul' S nₛ) (funext fun p => ?_)
  rw [sharpSymbol]
  split_ifs with h
  · refine (indicator_of_mem (s := twoHoleSupport _ _ _ _) h _).trans ?_
    rw [ContinuousMap.sub_apply, jets.value _ hz, jets.value _ hz']
    rfl
  · exact indicator_of_notMem (s := twoHoleSupport _ _ _ _) h _

theorem continuousOn_twoTagBMultiplier (hn : 2 ≤ M.q * l ^ 3)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F) (y : Phys) :
    ContinuousOn (fun x => Γ.twoHoleBMultiplier hn gr c R ((8 * δ) / (2:ℝ) ^ last) x y)
      {x | (x, y) ∈ ball (0 : Phys × Phys) a} := by
  have hs := (isClosed_twoHoleExteriorSet nₛ (reducePosition S c) (reducePosition S R)
    (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ))).measurableSet
  have cont : ContinuousOn (fun x => F (x, y) - F (0, y)) {x | (x, y) ∈ ball (0 : Phys × Phys) a} :=
    ContinuousOn.sub (jets.smooth.continuousOn.comp (f := fun x : Phys => (x, y)) (by fun_prop)
      fun x hx => hx) continuousOn_const
  exact ((continuous_sharpMult hs).comp_continuousOn cont).congr fun x hx =>
    Γ.twoHoleBMultiplier_eq_sharp η c R r_obs δ hn jets hx

/-- **The masked increment.** Behind the mask `J_i 𝔐^p 𝔖^q` the regular potential of the two-tag
system, without its value on the axis, acts as minus the increment `B(x, y)`. -/
theorem tagWeightedMask_increment (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F) (p q : ℝ)
    {i m : ℕ} (him : i + 1 ≤ m) (hm : m ≤ last) (hi : i + 1 ≤ last) {x y : Phys}
    (hz : (x, y) ∈ ball (0 : Phys × Phys) a) (v : ColumnSpace' S nₛ) :
    let J := symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ last))
    let P := fun z => -exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) (F z)
    symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i) (P (x, y) (J v) - P (0, y) (J v)) =
      -symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)
        (Γ.twoHoleBMultiplier hn gr c R ((8 * δ) / (2:ℝ) ^ last) x y v) := by
  intro J P
  have hs := (isClosed_twoHoleExteriorSet nₛ (reducePosition S c) (reducePosition S R)
    (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ))).measurableSet
  have mask {m : ℕ} (h : i + 1 ≤ m) (x : SectorConfig nₛ) :
      Γ.tagWeightedMask η hη c R r_obs δ p q i x *
        twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m) x =
      Γ.tagWeightedMask η hη c R r_obs δ p q i x :=
    (mul_comm _ _).trans (Γ.maskRep_mul_weightedMask η hη c R _ _ r_obs p q δ hδ h x)
  have key := symbolMult_sharp (X := Λ.supercell l hl) hs (g := Γ.tagWeightedMask η hη c R r_obs δ p q i)
    (J' := twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ last))
    (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm)
    (Γ.tagWeightedMask_eq_zero η hη c R r_obs δ hδ p q (by omega))
    (fun x _ => by rw [mask him, mask hi]) (F (x, y) - F (0, y)) v
  rw [Γ.twoHoleBMultiplier_eq_sharp η c R r_obs δ hn jets hz]
  refine Eq.trans ?_ (congrArg Neg.neg key)
  rw [← map_neg]
  refine congrArg _ ?_
  simp only [P, _root_.neg_apply, map_sub, sub_apply]
  abel

end GroundCell

end ThermalCrystals.Ground
