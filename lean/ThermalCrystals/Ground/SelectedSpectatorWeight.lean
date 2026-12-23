module

public import ThermalCrystals.Ground.ShellGeometry
public import ThermalCrystals.Ground.EquationAwayFromHole

/-! # The weight of one selected spectator

The weight of spectator `i` is a cutoff of its position times the square root of one plus
the smooth count of the other spectators. It is smooth, its square and the squares of its
derivatives are bounded by local counts, and it is invariant under permutations of the
other spectators.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier ForceBalance RadialCountCutoff LocalEnergy

variable {S : Lattice} {n : ℕ}

/-- The square root of a multiplier. -/
def sqrtRep (g : Rep n) : Rep n := ⟨fun q => √(g q), by fun_prop⟩

/-- The derivatives of the square root of a positive multiplier. -/
def sqrtJet {g : Rep n} (D : Derivatives S g) (hg : ∀ q, 0 < g q) :
    Derivatives S (sqrtRep g) :=
  have pos (q) : 2 * √(g q) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.2 (hg q))).ne'
  let r (j : Fin n) (a : Fin 3) : Rep n :=
    ⟨fun q => D.d j a q / (2 * √(g q)), (D.d j a).continuous.div (by fun_prop) pos⟩
  { d := r
    dd := fun j a => ⟨fun q => (D.dd j a q * (2 * √(g q)) - D.d j a q * (2 * r j a q)) /
        (2 * √(g q)) ^ 2,
      (((D.dd j a).continuous.mul (by fun_prop)).sub
        ((D.d j a).continuous.mul (continuous_const.mul (r j a).continuous))).div (by fun_prop)
          fun q => pow_ne_zero 2 (pos q)⟩
    first := fun j a q t => (D.first j a q t).sqrt (hg _).ne'
    second := fun j a q t => (D.second j a q t).div
      (((D.first j a q t).sqrt (hg _).ne').const_mul 2) (pos _) }

/-- One plus the smooth count of the spectators other than `i`. -/
def otherCount (f : C(Cell, ℝ)) (i : Fin n) : Rep n :=
  1 + ∑ j ∈ Finset.univ.erase i, tagCut j f

theorem otherCount_apply (f : C(Cell, ℝ)) (i : Fin n) (q : SectorConfig n) :
    otherCount f i q = 1 + ∑ j ∈ Finset.univ.erase i, f (q j).1 := by
  simp [otherCount, tagCut, ContinuousMap.sum_apply]

/-- The derivatives of the count of the other spectators. -/
def otherCountJet (P : WeightedDerivatives.Profile S) (i : Fin n) :
    Derivatives S (otherCount P.val i) where
  d t a := ∑ j ∈ Finset.univ.erase i, (tagCutJet j P).d t a
  dd t a := ∑ j ∈ Finset.univ.erase i, (tagCutJet j P).dd t a
  first t a q s := by
    have h := HasDerivAt.fun_sum (u := Finset.univ.erase i)
      fun j _ => (tagCutJet j P).first t a q s
    simpa [otherCount, ContinuousMap.sum_apply] using h.const_add 1
  second t a q s := by
    have h := HasDerivAt.fun_sum (u := Finset.univ.erase i)
      fun j _ => (tagCutJet j P).second t a q s
    simpa [ContinuousMap.sum_apply] using h

/-- The profile takes values in the unit interval and its squared gradient is at most a
multiple of its value. -/
structure ProfileBound (P : WeightedDerivatives.Profile S) (A : ℝ) : Prop where
  nonneg : ∀ θ, 0 ≤ P.val θ
  le_one : ∀ θ, P.val θ ≤ 1
  grad : ∀ θ, ∑ a, (P.d a θ) ^ 2 ≤ A * P.val θ

variable {P : WeightedDerivatives.Profile S} {A : ℝ}

theorem ProfileBound.otherCount_ge_one (hP : ProfileBound P A) (i : Fin n)
    (q : SectorConfig n) : 1 ≤ otherCount P.val i q := by
  rw [otherCount_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hP.nonneg _)

/-- The weight of spectator `i`. -/
def selectedWeight (P : WeightedDerivatives.Profile S) (i : Fin n) : Rep n :=
  tagCut i P.val * sqrtRep (otherCount P.val i)

/-- The derivatives of the weight of spectator `i`. -/
def selectedWeightJet (hP : ProfileBound P A) (i : Fin n) :
    Derivatives S (selectedWeight P i) :=
  productJet (tagCutJet i P)
    (sqrtJet (otherCountJet P i) fun q => one_pos.trans_le (hP.otherCount_ge_one i q))

theorem selectedWeight_apply (i : Fin n) (q : SectorConfig n) :
    selectedWeight P i q = P.val (q i).1 * √(otherCount P.val i q) := rfl

/-- The weight does not change under permutations of the other spectators. -/
theorem selectedWeight_perm (i : Fin n) (τ : Equiv.Perm (Fin n)) (hτ : τ i = i)
    (q : SectorConfig n) : selectedWeight P i (q ∘ τ) = selectedWeight P i q := by
  have e : ∑ j ∈ Finset.univ.erase i, P.val (q (τ j)).1 =
      ∑ j ∈ Finset.univ.erase i, P.val (q j).1 :=
    Finset.sum_equiv τ (fun j => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact not_congr ⟨fun h => h ▸ hτ, fun h => τ.injective (h.trans hτ.symm)⟩) fun _ _ => rfl
  simp only [selectedWeight_apply, otherCount_apply, Function.comp_apply, hτ, e]

theorem selectedWeightJet_self (hP : ProfileBound P A) (i : Fin n) (a : Fin 3)
    (q : SectorConfig n) : (selectedWeightJet hP i).d i a q =
      P.d a (q i).1 * √(otherCount P.val i q) := by
  have zero : (otherCountJet P i).d i a q = 0 := by
    simp only [otherCountJet, ContinuousMap.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [tagCutJet, Finset.ne_of_mem_erase hj]
  change (tagCutJet i P).d i a q * _ + _ * ((otherCountJet P i).d i a q / _) = _
  rw [zero, zero_div, mul_zero, add_zero]
  simp [tagCutJet, tagCut, sqrtRep]

theorem selectedWeightJet_other (hP : ProfileBound P A) {i j : Fin n} (h : j ≠ i) (a : Fin 3)
    (q : SectorConfig n) : (selectedWeightJet hP i).d j a q =
      P.val (q i).1 * (P.d a (q j).1 / (2 * √(otherCount P.val i q))) := by
  have one : (otherCountJet P i).d j a q = P.d a (q j).1 := by
    simp only [otherCountJet, ContinuousMap.sum_apply]
    rw [Finset.sum_eq_single_of_mem j (by simp [h])]
    · simp [tagCutJet, tagCut]
    · intro k _ hk
      simp [tagCutJet, hk]
  change (tagCutJet i P).d j a q * _ + _ * ((otherCountJet P i).d j a q / _) = _
  rw [one]
  simp [tagCutJet, tagCut, sqrtRep, h.symm]

theorem otherCount_le (hP : ProfileBound P A) (i : Fin n) (q : SectorConfig n) :
    otherCount P.val i q ≤ 1 + ∑ j, P.val (q j).1 := by
  rw [otherCount_apply]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun j _ _ => hP.nonneg _)

theorem selectedWeight_sq_le (hP : ProfileBound P A) (i : Fin n) (q : SectorConfig n) :
    selectedWeight P i q ^ 2 ≤ P.val (q i).1 * (1 + ∑ j, P.val (q j).1) := by
  have h := hP.otherCount_ge_one i q
  rw [selectedWeight_apply, mul_pow, Real.sq_sqrt (by linarith), pow_two]
  exact mul_le_mul (mul_le_of_le_one_left (hP.nonneg _) (hP.le_one _)) (otherCount_le hP i q)
    (by linarith) (hP.nonneg _)

/-- The squared weights add up to at most the square of one plus the count. -/
theorem sum_selectedWeight_sq_le (hP : ProfileBound P A) (q : SectorConfig n) :
    ∑ i, selectedWeight P i q ^ 2 ≤ (1 + ∑ j, P.val (q j).1) ^ 2 := by
  have h0 : 0 ≤ ∑ j, P.val (q j).1 := Finset.sum_nonneg fun j _ => hP.nonneg _
  refine (Finset.sum_le_sum fun i _ => selectedWeight_sq_le hP i q).trans ?_
  rw [← Finset.sum_mul, pow_two]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

/-- The squared derivatives of the weights add up to at most a multiple of the same bound. -/
theorem sum_selectedWeightJet_sq_le (hP : ProfileBound P A) (hA : 0 ≤ A) (q : SectorConfig n) :
    ∑ i, ∑ j, ∑ a, (selectedWeightJet hP i).d j a q ^ 2 ≤
      2 * A * (1 + ∑ j, P.val (q j).1) ^ 2 := by
  let T := ∑ j, P.val (q j).1
  have h0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hP.nonneg _
  have each (i : Fin n) : ∑ j, ∑ a, (selectedWeightJet hP i).d j a q ^ 2 ≤
      2 * A * (P.val (q i).1 * (1 + T)) := by
    have h1 := hP.otherCount_ge_one i q
    have hs := otherCount_le hP i q
    have p0 := hP.nonneg (q i).1
    have p1 := hP.le_one (q i).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have own : ∑ a, (selectedWeightJet hP i).d i a q ^ 2 ≤ A * (P.val (q i).1 * (1 + T)) := by
      simp only [selectedWeightJet_self, mul_pow, Real.sq_sqrt (by linarith :
        0 ≤ otherCount P.val i q), ← Finset.sum_mul]
      calc _ ≤ A * P.val (q i).1 * (1 + T) := mul_le_mul (hP.grad _) hs (by linarith)
            (mul_nonneg hA p0)
        _ = _ := by ring
    have others : ∑ j ∈ Finset.univ.erase i, ∑ a, (selectedWeightJet hP i).d j a q ^ 2 ≤
        A * (P.val (q i).1 * (1 + T)) := by
      have term (j) (hj : j ∈ Finset.univ.erase i) :
          ∑ a, (selectedWeightJet hP i).d j a q ^ 2 ≤ A * P.val (q i).1 * P.val (q j).1 := by
        simp only [selectedWeightJet_other hP (Finset.ne_of_mem_erase hj), mul_pow, div_pow,
          Real.sq_sqrt (by linarith : 0 ≤ otherCount P.val i q), ← Finset.mul_sum,
          ← Finset.sum_div]
        have g := hP.grad (q j).1
        have g0 : 0 ≤ A * P.val (q j).1 := mul_nonneg hA (hP.nonneg _)
        calc P.val (q i).1 ^ 2 * ((∑ a, P.d a (q j).1 ^ 2) / (2 ^ 2 * otherCount P.val i q))
            ≤ P.val (q i).1 * (A * P.val (q j).1) := by
              refine mul_le_mul (by nlinarith) ((div_le_self (Finset.sum_nonneg fun _ _ =>
                sq_nonneg _) (by linarith)).trans g) (div_nonneg (Finset.sum_nonneg fun _ _ =>
                sq_nonneg _) (by linarith)) p0
          _ = _ := by ring
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, A * P.val (q i).1 * P.val (q j).1 :=
            Finset.sum_le_sum term
        _ ≤ ∑ j, A * P.val (q i).1 * P.val (q j).1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ =>
              mul_nonneg (mul_nonneg hA p0) (hP.nonneg _)
        _ = A * (P.val (q i).1 * T) := by rw [← Finset.mul_sum, mul_assoc]
        _ ≤ _ := by gcongr; linarith
    linarith
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    (by positivity)

/-- Where the profile is one its derivative vanishes. -/
theorem ProfileBound.d_eq_zero (hP : ProfileBound P A) {θ : Cell} (h : P.val θ = 1)
    (a : Fin 3) : P.d a θ = 0 := by
  have d := P.deriv a θ 0
  have e : toCell (toCoord S ((0 : ℝ) • (EuclideanSpace.single a 1 : Phys))) + θ = θ := by
    rw [zero_smul]
    simp only [toCoord, WithLp.ofLp_zero, Matrix.mulVec_zero]
    exact zero_add θ
  rw [e] at d
  refine IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => ?_) d
  rw [e, h]
  exact hP.le_one _

/-- The smooth count of a ball satisfies the bounds with one constant. -/
theorem profileBound_count :
    ∃ A ≥ (0 : ℝ), ∀ (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a),
      2 * a < greenInjectivityRadius S →
        ProfileBound (countProfile_cartesian S y ha) (A / a ^ 2) := by
  obtain ⟨A, hA, H⟩ := ShellExcision.count_bounds
  refine ⟨A, hA, fun S y a ha fit =>
    ⟨fun θ => (countProfile_le_window S y ha fit θ).1.1,
      fun θ => (countProfile_le_window S y ha fit θ).1.2, fun θ => ?_⟩⟩
  have h := (H S y ha fit (fun _ : Fin 1 => ((θ, 0) : Cell × Fin 2))).2.2.2
  simpa [profileCount_value] using h

end ThermalCrystals.Ground.FieldWeightedJets
