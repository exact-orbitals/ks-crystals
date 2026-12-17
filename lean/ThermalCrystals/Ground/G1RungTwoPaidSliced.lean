import ThermalCrystals.Ground.G1RungTwoPairedWindow
import ThermalCrystals.Ground.TaggedCurry

/-! # The same new envelope pays the sliced data and the producer guard -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- All log orders through k+1, including the empty receiver word and
each of the nine ordered second derivatives. -/
abbrev G1WindowIndex (k : ℕ) := Fin (k+2) × (Σ d : Fin 3, Fin d.val → Fin 3)

def g1WindowWord {k : ℕ} (i : G1WindowIndex k) : List (Fin 3) := List.ofFn i.2.2

def g1WindowSlotMass {k : ℕ} (C : ℝ) (A B : ℕ → List (Fin 3) → ℝ)
    (i : G1WindowIndex k) : ℝ :=
  C * (2 * ((A i.1.val (g1WindowWord i))^2 + (B i.1.val (g1WindowWord i))^2))

private theorem g1_index_exists {k j : ℕ} (hj : j ≤ k+1)
    (v : List (Fin 3)) (hv : v.length ≤ 2) :
    ∃ i : G1WindowIndex k, i.1.val = j ∧ g1WindowWord i = v :=
  ⟨(⟨j,Nat.lt_succ_of_le hj⟩,⟨⟨v.length,Nat.lt_succ_of_le hv⟩,v.get⟩),rfl,List.ofFn_get v⟩

private theorem g1_window_mem {K : Type} [NormedAddCommGroup K]
    {u : ℝ → K} {I : Set ℝ} (hu : StronglyMeasurable u) {D : ℝ}
    (h : (∫⁻ x in I, ‖u x‖ₑ^2) ≤ ENNReal.ofReal (D^2)) :
    MemLp u 2 (volume.restrict I) ∧ (∫ x in I, ‖u x‖^2) ≤ D^2 := by
  have hu' : AEStronglyMeasurable u (volume.restrict I) := hu.aestronglyMeasurable
  refine ⟨(memLp_two_iff_lintegral hu').mpr
    (h.trans_lt ENNReal.ofReal_lt_top),?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
    (hu'.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (sq_nonneg _))

/-- The same exceptional set covers every slot and every positive
radius through the outer window. -/
def G1CommonWindowControl {K : Type} [NormedAddCommGroup K]
    (k : ℕ) (ε R : ℝ) (U : ℕ → List (Fin 3) → ℝ → Phys → K) (E : Phys → ℝ) : Prop :=
  Measurable E ∧ (∀ y, 0 ≤ E y) ∧ Integrable (fun y => E y ^ 2) ∧
  ∀ᵐ y : Phys, ∀ v : List (Fin 3), v.length ≤ 2 → ∀ j ≤ k+1, ∀ t : ℝ, 0 < t → t ≤ 2*R →
    let I := Icc (Real.log t - Real.log 2) (Real.log t)
    MemLp (fun x => U j v x y) 2 (volume.restrict I) ∧
      (∫ x in I, ‖U j v x y‖ ^ 2) ≤ (E y * t^(-ε))^2

/-- Quantitative G1 on the same cut tower. No envelope or per-receiver
window domination is assumed. The square root in the conclusion is the
M₀ used in the unit-weight producer, fixed before the choice of cell. -/
theorem g1_rungTwo_paid_sliced (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R ε₀ ε : ℝ), 0 < R → ε₀ < ε → 0 ≤ ε →
    ∀ (A B : ℕ → List (Fin 3) → ℝ),
    let M₀ := Real.sqrt (g1CommonWindowSq (Real.log (2*R)) ε₀ ε
      (∑ i : G1WindowIndex k, g1WindowSlotMass C A B i))
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      (U : ℕ → List (Fin 3) → ℝ → Phys → K),
    (∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
      StronglyMeasurable (fun z : ℝ × Phys => U j v z.1 z.2)) →
    (∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 → ∀ t : ℝ, 0 < t → t ≤ 2*R →
      G1PairedShell k t ε₀ (A j v) (B j v) (U j v)) →
    ∃ E : Phys → ℝ, (∫ y, E y ^ 2) ≤ M₀^2 ∧ G1CommonWindowControl k ε R U E ∧
    ((∀ v : List (Fin 3), v.length ≤ 2 → ∀ᵐ y ∂(volume : Measure Phys),
      ∀ j < k+1, HasLogShellDerivativeOn (Iio (Real.log (2*R)))
        (fun x => U j v x y) (fun x => U (j+1) v x y)) →
    (∀ j ≤ k+1, ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)).restrict (ball 0 R),
      IsHilbertSobolevJet 2 (fun v y => U j v (Real.log ‖x‖) y)) →
     G1RungTwoSlicedData k ε R U E) := by
  obtain ⟨C,hC,transfer⟩ := g1_paired_window_transfer k
  refine ⟨C,hC,?_⟩
  intro R ε₀ ε hR hgap hε A B M₀ K _ _ U joint paid
  let L := Real.log (2*R)
  let cost : G1WindowIndex k → ℝ := g1WindowSlotMass C A B
  let f := fun (i : G1WindowIndex k) (z : ℝ × Phys) => ‖U i.1.val (g1WindowWord i) z.1 z.2‖ₑ^2
  have hc (i : G1WindowIndex k) : 0 ≤ cost i := by
    unfold cost g1WindowSlotMass
    positivity
  have hj (i : G1WindowIndex k) : i.1.val ≤ k+1 := Nat.le_of_lt_succ i.1.isLt
  have hv (i : G1WindowIndex k) : (g1WindowWord i).length ≤ 2 := by
    simpa only [g1WindowWord,List.length_ofFn] using Nat.le_of_lt_succ i.2.1.isLt
  have hm (i : G1WindowIndex k) : Measurable (f i) :=
    (joint _ (hj i) _ (hv i)).eNorm.pow_const 2
  have slot (n : ℕ) (i : G1WindowIndex k) :
      (∫⁻ y, ∫⁻ x in g1HalfWindow L n, f i (x,y)) ≤
        ENNReal.ofReal (cost i * Real.exp (-2 * ε₀ * g1HalfWindowTop L n)) := by
    let t := Real.exp (g1HalfWindowTop L n)
    have ht : 0 < t := Real.exp_pos _
    have htR : t ≤ 2*R := by
      apply (Real.le_log_iff_exp_le (by positivity : 0 < 2*R)).mp
      exact sub_le_self L (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two))
    have h := transfer (U i.1.val (g1WindowWord i)) (joint _ (hj i) _ (hv i)) t ε₀
      (A i.1.val (g1WindowWord i)) (B i.1.val (g1WindowWord i))
      ht (paid _ (hj i) _ (hv i) t ht htR)
    have he : g1HalfWindowTop L (n+1) = g1HalfWindowTop L n - Real.log 2 := by
      unfold g1HalfWindowTop
      push_cast
      ring
    rw [show Real.log t = g1HalfWindowTop L n from Real.log_exp _] at h
    rw [g1HalfWindow,he]
    exact h
  obtain ⟨E,hEm,hE,hEi,hEs,hwin⟩ :=
    g1_common_window_of_slot_mass L ε₀ ε hgap hε cost hc f hm slot
  have htotal : 0 ≤ ∑ i, cost i := Finset.sum_nonneg fun i _ => hc i
  have control : G1CommonWindowControl k ε R U E := by
    refine ⟨hEm,hE,hEi,?_⟩
    filter_upwards [hwin] with y hy'
    intro v hv' j hj' t ht htR I
    obtain ⟨i,hi,hi'⟩ := g1_index_exists hj' v hv'
    have hw := hy' i (Real.log t) (Real.log_le_log ht htR)
    simp only [f,hi,hi'] at hw
    have he : Real.exp (-ε * Real.log t) = t^(-ε) := by
      rw [Real.rpow_def_of_pos ht,mul_comm]
    rw [he] at hw
    have hslice : StronglyMeasurable (fun x => U j v x y) :=
      (joint j hj' v hv').comp_measurable (measurable_id.prodMk measurable_const)
    exact g1_window_mem hslice hw
  refine ⟨E,hEs.trans_eq (Real.sq_sqrt (g1CommonWindowSq_nonneg hgap htotal)).symm,control,?_⟩
  intro radial receiver
  refine ⟨hEi,joint,?_,receiver⟩
  intro v hv'
  filter_upwards [radial v hv',control.2.2.2] with y hy hy'
  exact ⟨hE y,hy,hy' v hv'⟩

end ThermalCrystals.Ground
