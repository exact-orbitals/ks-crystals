import ThermalCrystals.Ground.HilbertSobolevJet

/-! # Geometric L² assembly on punctured Euclidean shells -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground

/-- Physical outer radius of the m-th dyadic shell. -/
def dyadicShellRadius (R : ℝ) (m : ℕ) : ℝ := R * (1/2 : ℝ)^m

/-- The closed annulus between successive radii, including its harmless boundary spheres. -/
def dyadicShell (n : ℕ) (R : ℝ) (m : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | dyadicShellRadius R (m+1) ≤ ‖x‖ ∧ ‖x‖ ≤ dyadicShellRadius R m}

theorem dyadicShellRadius_pos {R : ℝ} (hR : 0 < R) (m : ℕ) : 0 < dyadicShellRadius R m :=
  mul_pos hR (pow_pos (by norm_num) _)

theorem dyadicShellRadius_succ (R : ℝ) (m : ℕ) :
    dyadicShellRadius R (m+1) = dyadicShellRadius R m/2 := by
  unfold dyadicShellRadius
  rw [pow_succ]; ring

theorem dyadicShellRadius_tendsto (R : ℝ) : Tendsto (dyadicShellRadius R) atTop (𝓝 0) := by
  change Tendsto (fun m : ℕ => R*(1/2 : ℝ)^m) atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul R

theorem dyadicShellRadius_rpow_summable {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    Summable (fun m => (dyadicShellRadius R m)^a) := by
  have hq : (1/2:ℝ)^a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hs := (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) a) hq).mul_left (R^a)
  apply hs.congr
  intro m
  rw [dyadicShellRadius,Real.mul_rpow hR.le (pow_nonneg (by norm_num) _)]
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)),
    ← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)), mul_comm (m:ℝ)]

theorem measurableSet_dyadicShell (n : ℕ) (R : ℝ) (m : ℕ) : MeasurableSet (dyadicShell n R m) :=
  (isClosed_le continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

/-- Every nonzero point of the closed ball lies in an actual annulus. -/
theorem mem_iUnion_dyadicShell {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hR : ‖x‖ ≤ R) : x ∈ ⋃ m, dyadicShell n R m := by
  have low : ∃ m, dyadicShellRadius R m < ‖x‖ :=
    ((dyadicShellRadius_tendsto R).eventually_lt_const (norm_pos_iff.mpr hx)).exists
  let k := Nat.find low
  have hk : dyadicShellRadius R k < ‖x‖ := Nat.find_spec low
  have hk0 : k ≠ 0 := by
    rintro h
    rw [h] at hk
    exact (not_lt_of_ge hR) (by simpa only [dyadicShellRadius,pow_zero,mul_one] using hk)
  have hkp : k-1+1 = k := by omega
  apply mem_iUnion.2 ⟨k-1,?_⟩
  exact ⟨hkp ▸ hk.le,le_of_not_gt (Nat.find_min low (show k-1 < k by omega))⟩

/-- Quantitative assembly of an arbitrary squared density, using the geometric shell rate.
No disjointness of the closed-shell boundaries is needed. -/
theorem dyadic_lintegral_bound {n : ℕ} (hn : 0 < n) {R a C : ℝ} (hR : 0 < R)
    (ha : 0 < a) (hC : 0 ≤ C) (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (shell : ∀ m, ∫⁻ x in dyadicShell n R m, f x ≤ ENNReal.ofReal (C*(dyadicShellRadius R m)^a)) :
    ∫⁻ x in closedBall (0:EuclideanSpace ℝ (Fin n)) R, f x ≤
      ENNReal.ofReal (∑' m, C*(dyadicShellRadius R m)^a) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let D := ⋃ m, dyadicShell n R m
  have sub : closedBall (0:EuclideanSpace ℝ (Fin n)) R ⊆ D ∪ {0} := fun x hx => by
    by_cases hz : x = 0
    · exact Or.inr hz
    · exact Or.inl (mem_iUnion_dyadicShell hz (mem_closedBall_zero_iff.mp hx))
  calc
    _ ≤ ∫⁻ x in D ∪ {0}, f x := lintegral_mono_set sub
    _ ≤ (∫⁻ x in D, f x) + ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin n))), f x := lintegral_union_le _ _ _
    _ = ∫⁻ x in D, f x := by simp
    _ ≤ ∑' m, ∫⁻ x in dyadicShell n R m, f x := lintegral_iUnion_le _ _
    _ ≤ ∑' m, ENNReal.ofReal (C*(dyadicShellRadius R m)^a) := tsum_le_tsum shell
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hC (Real.rpow_nonneg (dyadicShellRadius_pos hR m).le a))
      ((dyadicShellRadius_rpow_summable hR ha).mul_left C)).symm

end ThermalCrystals.Ground
