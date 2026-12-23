module

public import ThermalCrystals.Ground.HilbertHardyWeak

/-! # Derivative energies of compactly supported smooth functions

`wordEnergy j V` is the sum of `∫ ‖∂ʷV‖²` over all words `w` of length `j`. For a compactly
supported smooth `V`, integration by parts gives `wordEnergy (2 m) V = ∫ ‖Δᵐ V‖²` and
`wordEnergy (2 m + 1) V = wordEnergy 1 (Δᵐ V)`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.RadialLift

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The partial derivative along the `k`-th coordinate. -/
def partialD (k : Fin n) (V : EuclideanSpace ℝ (Fin n) → G) : EuclideanSpace ℝ (Fin n) → G :=
  fun x => fderiv ℝ V x (EuclideanSpace.single k (1:ℝ))

/-- The Cartesian Laplacian. -/
def lap (V : EuclideanSpace ℝ (Fin n) → G) : EuclideanSpace ℝ (Fin n) → G :=
  fun x => ∑ k, partialD k (partialD k V) x

/-- The sum of `∫ ‖∂ʷV‖²` over all words of length `j`. -/
def wordEnergy : ℕ → (EuclideanSpace ℝ (Fin n) → G) → ℝ
  | 0, V => ∫ x, ‖V x‖ ^ 2
  | j + 1, V => ∑ k, wordEnergy j (partialD k V)

/-- Smooth with compact support. -/
structure Test (V : EuclideanSpace ℝ (Fin n) → G) : Prop where
  smooth : ContDiff ℝ ∞ V
  compact : HasCompactSupport V

variable {V W : EuclideanSpace ℝ (Fin n) → G}

theorem contDiff_partialD (hV : ContDiff ℝ ∞ V) (k : Fin n) : ContDiff ℝ ∞ (partialD k V) :=
  (hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Test.partialD (hV : Test V) (k : Fin n) : Test (RadialLift.partialD k V) :=
  ⟨contDiff_partialD hV.smooth k, hV.compact.fderiv_apply ℝ _⟩

theorem test_sum {ι : Type*} (s : Finset ι) {F : ι → EuclideanSpace ℝ (Fin n) → G}
    (h : ∀ i ∈ s, Test (F i)) : Test (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | insert a s ha ih =>
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert ha]
    exact ⟨h0.smooth.add hs.smooth, h0.compact.add hs.compact⟩

theorem Test.lap (hV : Test V) : Test (RadialLift.lap V) :=
  test_sum _ fun k _ => (hV.partialD k).partialD k

theorem Test.sub (hV : Test V) (hW : Test W) : Test (fun x => V x - W x) :=
  ⟨hV.smooth.sub hW.smooth,
    hV.compact.comp₂_left hW.compact (m := fun a b : G => a - b) (sub_zero 0)⟩

theorem Test.memLp (hV : Test V) : MemLp V 2 volume :=
  hV.smooth.continuous.memLp_of_hasCompactSupport hV.compact

theorem Test.integrable_inner (hV : Test V) (hW : Test W) :
    Integrable (fun x => ⟪V x, W x⟫_ℝ) volume := by
  refine (hV.smooth.continuous.inner hW.smooth.continuous).integrable_of_hasCompactSupport ?_
  refine hV.compact.mono fun x hx => ?_
  intro h
  exact hx (by simp [h])

theorem Test.integrable_sq (hV : Test V) : Integrable (fun x => ‖V x‖ ^ 2) volume :=
  hV.memLp.integrable_norm_pow (by norm_num)

theorem partialD_comm (hV : ContDiff ℝ ∞ V) (k l : Fin n) :
    partialD k (partialD l V) = partialD l (partialD k V) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ V) x :=
    ((hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h (a b : Fin n) : partialD a (partialD b V) x = fderiv ℝ (fderiv ℝ V) x
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ V y (EuclideanSpace.single b 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hV.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem partialD_sum {ι : Type*} (s : Finset ι) {F : ι → EuclideanSpace ℝ (Fin n) → G}
    (h : ∀ i ∈ s, ContDiff ℝ ∞ (F i)) (k : Fin n) :
    partialD k (fun x => ∑ i ∈ s, F i x) = fun x => ∑ i ∈ s, partialD k (F i) x := by
  funext x
  simp only [partialD]
  rw [fderiv_fun_sum fun i hi => (h i hi).differentiable (by simp) x]
  simp

theorem partialD_lap (hV : ContDiff ℝ ∞ V) (k : Fin n) :
    partialD k (lap V) = lap (partialD k V) := by
  unfold lap
  rw [partialD_sum _ fun i _ => contDiff_partialD (contDiff_partialD hV i) i]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialD_comm (contDiff_partialD hV i) k i, partialD_comm hV k i]

theorem partialD_iterate_lap (hV : Test V) (k : Fin n) (m : ℕ) :
    partialD k (lap^[m] V) = lap^[m] (partialD k V) := by
  induction m generalizing V with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih hV.lap, partialD_lap hV.smooth]

theorem Test.iterate_lap (hV : Test V) (m : ℕ) : Test (RadialLift.lap^[m] V) := by
  induction m generalizing V with
  | zero => exact hV
  | succ m ih => exact ih hV.lap

/-- Integration by parts. -/
theorem integral_inner_partialD (hV : Test V) (hW : Test W) (k : Fin n) :
    ∫ x, ⟪V x, partialD k W x⟫_ℝ = -∫ x, ⟪partialD k V x, W x⟫_ℝ := by
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ)
    (v := EuclideanSpace.single k (1:ℝ)) ((hV.partialD k).integrable_inner hW)
    (hV.integrable_inner (hW.partialD k)) (hV.integrable_inner hW)
    (fun x _ => hV.smooth.differentiable (by simp) x) (fun x _ =>
        hW.smooth.differentiable (by simp) x)

/-- The Laplacian is symmetric. -/
theorem integral_inner_lap (hV : Test V) (hW : Test W) :
    ∫ x, ⟪V x, lap W x⟫_ℝ = ∫ x, ⟪lap V x, W x⟫_ℝ := by
  have h (k : Fin n) : ∫ x, ⟪V x, partialD k (partialD k W) x⟫_ℝ =
      ∫ x, ⟪partialD k (partialD k V) x, W x⟫_ℝ := by
    rw [integral_inner_partialD hV (hW.partialD k), integral_inner_partialD (hV.partialD k) hW,
      neg_neg]
  simp only [lap, inner_sum, sum_inner]
  rw [integral_finsetSum _ fun k _ => hV.integrable_inner ((hW.partialD k).partialD k),
    integral_finsetSum _ fun k _ => ((hV.partialD k).partialD k).integrable_inner hW]
  exact Finset.sum_congr rfl fun k _ => h k

theorem integral_sq_lap (hV : Test V) :
    ∫ x, ‖lap V x‖ ^ 2 = ∑ k, ∑ l, ∫ x, ‖partialD k (partialD l V) x‖ ^ 2 := by
  have h (k l : Fin n) : ∫ x, ‖partialD k (partialD l V) x‖ ^ 2 =
      ∫ x, ⟪partialD k (partialD k V) x, partialD l (partialD l V) x⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq]
    have e : partialD k (partialD k (partialD l V)) = partialD l (partialD k (partialD k V)) := by
      rw [partialD_comm hV.smooth k l, partialD_comm (contDiff_partialD hV.smooth k) k l]
    have a := integral_inner_partialD (hV.partialD l) ((hV.partialD l).partialD k) k
    have b := integral_inner_partialD (hV.partialD l) ((hV.partialD k).partialD k) l
    rw [e] at a
    calc ∫ x, ⟪partialD k (partialD l V) x, partialD k (partialD l V) x⟫_ℝ
        = -∫ x, ⟪partialD l V x, partialD l (partialD k (partialD k V)) x⟫_ℝ := by
          rw [a, neg_neg]
      _ = ∫ x, ⟪partialD l (partialD l V) x, partialD k (partialD k V) x⟫_ℝ := by
          rw [b, neg_neg]
      _ = _ := integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  calc ∫ x, ‖lap V x‖ ^ 2
      = ∫ x, ∑ k, ∑ l, ⟪partialD k (partialD k V) x, partialD l (partialD l V) x⟫_ℝ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [← real_inner_self_eq_norm_sq, lap, sum_inner]
        simp only [inner_sum]
    _ = ∑ k, ∑ l, ∫ x, ⟪partialD k (partialD k V) x, partialD l (partialD l V) x⟫_ℝ := by
        have i (k l : Fin n) := ((hV.partialD k).partialD k).integrable_inner
          ((hV.partialD l).partialD l)
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i k l]
        exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => i k l
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => (h k l).symm

theorem wordEnergy_two_mul (hV : Test V) (m : ℕ) :
    wordEnergy (2 * m) V = ∫ x, ‖lap^[m] V x‖ ^ 2 := by
  induction m generalizing V with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Function.iterate_succ_apply']
    rw [integral_sq_lap (hV.iterate_lap m), Finset.sum_comm]
    simp only [wordEnergy]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ih ((hV.partialD k).partialD l), partialD_iterate_lap hV k,
      partialD_iterate_lap (hV.partialD k) l]

theorem wordEnergy_two_mul_add_one (hV : Test V) (m : ℕ) :
    wordEnergy (2 * m + 1) V = wordEnergy 1 (lap^[m] V) := by
  change ∑ k, wordEnergy (2 * m) (partialD k V) = ∑ k, ∫ x, ‖partialD k (lap^[m] V) x‖ ^ 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wordEnergy_two_mul (hV.partialD k), partialD_iterate_lap hV]

theorem integral_sq_lap_le (hV : Test V) : ∫ x, ‖lap V x‖ ^ 2 ≤ n * wordEnergy 2 V := by
  have i (k : Fin n) := ((hV.partialD k).partialD k).integrable_sq
  calc ∫ x, ‖lap V x‖ ^ 2 ≤ ∫ x, (n:ℝ) * ∑ k, ‖partialD k (partialD k V) x‖ ^ 2 := by
        refine integral_mono hV.lap.integrable_sq
          ((integrable_finsetSum _ fun k _ => i k).const_mul _) fun x => ?_
        have h1 : ‖lap V x‖ ≤ ∑ k, ‖partialD k (partialD k V) x‖ := norm_sum_le _ _
        have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun k => ‖partialD k (partialD k V) x‖)
        rw [Finset.card_univ, Fintype.card_fin] at h2
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    _ = n * ∑ k, ∫ x, ‖partialD k (partialD k V) x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => i k]
    _ ≤ n * wordEnergy 2 V := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
        simp only [wordEnergy]
        exact Finset.single_le_sum
          (f := fun l => ∫ x, ‖partialD l (partialD k V) x‖ ^ 2)
          (fun l _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)

theorem integral_sq_iterate_lap_le (hV : Test V) (m : ℕ) :
    ∫ x, ‖lap^[m] V x‖ ^ 2 ≤ (n:ℝ) ^ m * wordEnergy (2 * m) V := by
  induction m generalizing V with
  | zero => simp [wordEnergy]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine (integral_sq_lap_le (hV.iterate_lap m)).trans ?_
    rw [pow_succ', mul_assoc, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [wordEnergy, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    rw [partialD_iterate_lap hV k, partialD_iterate_lap (hV.partialD k) l]
    exact ih ((hV.partialD k).partialD l)

end ThermalCrystals.Ground.RadialLift
