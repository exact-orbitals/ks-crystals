import ThermalCrystals.Ground.TransportObjects
import ThermalCrystals.Ground.GroundFieldBudget
import ThermalCrystals.GibbsLocalKinetic

/-!
# Local budgets on a ground cell: covers

Geometry shared by the four local budgets (P1) of a ground cell.

* `LocalBudget.budgetGrid`, `LocalBudget.closedBall_subset_grid`: a closed ball of radius `R` is
  covered by the closed balls of radius `2h` about the `(2⌈R/h⌉ + 1)³` points of a cubic grid of
  spacing `h`.
* `LocalBudget.radialCoreBall_subset_grid`: the same cover for the projected balls on the torus.
* `LocalBudget.mem_radialCoreBall_iff_sub`: a projected ball is the translate of the projected
  ball about the origin.
* `LocalBudget.primitive_window_overlap`: the `l³` primitive translates of a projected ball of
  fixed radius about any centre overlap a bounded number of times.
* `LocalBudget.taggedCount_iUnion_le`: the torus count is subadditive over finite unions.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace LocalBudget

/-- The grid point `h (j - m)`: integer coordinates `j - m` range over `[-m, m]`. -/
def budgetGrid (h : ℝ) (m : ℕ) (j : Fin 3 → Fin (2 * m + 1)) : Phys :=
  WithLp.toLp 2 fun i => h * (((j i : ℕ) : ℝ) - m)

/-- A closed ball of radius `R` is covered by the closed balls of radius `2h` about the grid
points of spacing `h` with integer coordinates in `[-⌈R/h⌉, ⌈R/h⌉]`. -/
theorem closedBall_subset_grid (c : Phys) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    closedBall c R ⊆ ⋃ j : Fin 3 → Fin (2 * ⌈R / h⌉₊ + 1),
      closedBall (c + budgetGrid h ⌈R / h⌉₊ j) (2 * h) := by
  intro w hw
  let m := ⌈R / h⌉₊
  let v : Phys := w - c
  have hv : ‖v‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hw
  have hmR : R / h ≤ (m : ℝ) := Nat.le_ceil _
  have coord (i : Fin 3) : |v i| ≤ R := by
    have h1 := PiLp.norm_apply_le v i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hv
  have scaled (i : Fin 3) : |v i / h| ≤ m := by
    rw [abs_div, abs_of_pos hh]
    exact (div_le_div_of_nonneg_right (coord i) hh.le).trans hmR
  have low (i : Fin 3) : 0 ≤ v i / h + m := by linarith [(abs_le.mp (scaled i)).1]
  have up (i : Fin 3) : v i / h + m < ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(abs_le.mp (scaled i)).2]
  let j : Fin 3 → Fin (2 * m + 1) := fun i =>
    ⟨⌊v i / h + m⌋₊, (Nat.floor_lt (low i)).mpr (up i)⟩
  refine mem_iUnion.mpr ⟨j, ?_⟩
  rw [mem_closedBall, dist_eq_norm,
    show w - (c + budgetGrid h m j) = v - budgetGrid h m j from sub_add_eq_sub_sub w c _,
    EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have each (i : Fin 3) : ‖(v - budgetGrid h m j) i‖ ^ 2 ≤ h ^ 2 := by
    have h1 := Nat.floor_le (low i)
    have h2 := Nat.lt_floor_add_one (v i / h + m)
    have hval : (v - budgetGrid h m j) i = h * (v i / h + m - (⌊v i / h + m⌋₊ : ℝ)) := by
      simp only [budgetGrid, j, PiLp.sub_apply]
      field_simp
      ring
    rw [hval, Real.norm_eq_abs, sq_abs, mul_pow]
    have unit : (v i / h + m - (⌊v i / h + m⌋₊ : ℝ)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg h]
  calc
    (∑ i, ‖(v - budgetGrid h m j) i‖ ^ 2) ≤ ∑ _i : Fin 3, h ^ 2 :=
      Finset.sum_le_sum fun i _ => each i
    _ = 3 * h ^ 2 := by simp
    _ ≤ (2 * h) ^ 2 := by nlinarith [sq_nonneg h]

/-- The number of grid points of the unit grid that cover a ball of radius `D ≥ 1`. -/
theorem grid_card_le {D : ℝ} (hD : 1 ≤ D) :
    (Fintype.card (Fin 3 → Fin (2 * ⌈D / 1⌉₊ + 1)) : ℝ) ≤ 125 * D ^ 3 := by
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ D / 1 by positivity)
  rw [div_one] at hceil
  have card : ((2 * ⌈D / 1⌉₊ + 1 : ℕ) : ℝ) ≤ 5 * D := by
    push_cast
    rw [div_one]
    linarith
  have cube := pow_le_pow_left₀ (Nat.cast_nonneg (2 * ⌈D / 1⌉₊ + 1)) card 3
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  nlinarith

/-- The projected ball of radius `R` is covered by the projected balls of radius `2h` about the
grid points. -/
theorem radialCoreBall_subset_grid (S : Lattice) (c : Phys) (R : ℝ) {h : ℝ} (hh : 0 < h) :
    radialCoreBall S c R ⊆ ⋃ j : Fin 3 → Fin (2 * ⌈R / h⌉₊ + 1),
      radialCoreBall S (c + budgetGrid h ⌈R / h⌉₊ j) (2 * h) := by
  unfold radialCoreBall
  rw [← image_iUnion]
  exact image_mono (closedBall_subset_grid c R hh)

theorem radialCoreBall_mono (S : Lattice) {c c' : Phys} {R R' : ℝ}
    (h : R + dist c c' ≤ R') : radialCoreBall S c R ⊆ radialCoreBall S c' R' :=
  image_mono (closedBall_subset_closedBall' h)

/-- A projected ball is the translate of the projected ball about the origin. -/
theorem mem_radialCoreBall_iff_sub (S : Lattice) (c : Phys) (R : ℝ) (θ : Cell) :
    θ ∈ radialCoreBall S c R ↔ θ - toCell (toCoord S c) ∈ radialCoreBall S 0 R := by
  have sub (u v : Phys) :
      toCell (toCoord S (u - v)) = toCell (toCoord S u) - toCell (toCoord S v) := by
    rw [show toCoord S (u - v) = toCoord S u - toCoord S v from Matrix.mulVec_sub _ _ _]
    rfl
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v - c, ?_, sub v c⟩
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hv
  · rintro ⟨u, hu, hθ⟩
    refine ⟨u + c, ?_, ?_⟩
    · simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hu
    · have h := sub (u + c) c
      rw [add_sub_cancel_right] at h
      change toCell (toCoord S u) = _ at hθ
      rw [h] at hθ
      exact sub_left_injective hθ

/-- **Bounded overlap of the primitive translates of a patch.** The `l³` primitive translates
of the projected ball of radius `R` about any centre cover each point of the supercell torus at
most `K` times, with `K` independent of the supercell size and of the centre. -/
theorem primitive_window_overlap {Λ : Lattice} (M : NeutralMotif Λ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (z : Phys) (θ : Cell),
      ∑ b : Fin 3 → Fin l, ((fun ϑ : Cell => ϑ + ClampedCopies.copyPoint l b) ⁻¹'
        radialCoreBall (Λ.supercell l hl) z R).indicator (fun _ => (1 : ℝ)) θ ≤ K := by
  obtain ⟨K, hK, patch⟩ := primitive_patch_sum M hR
  refine ⟨K, hK, fun l hl z θ => ?_⟩
  let S := Λ.supercell l hl
  let τ := toCell (toCoord S z)
  let pre (b : Fin 3 → Fin l) : Set Cell :=
    (fun ϑ : Cell => ϑ + ClampedCopies.copyPoint l b) ⁻¹' radialCoreBall S z R
  let a₀ : Cell → ℝ := (radialCoreBall S 0 R).indicator fun _ => 1
  have h := patch l hl a₀ 1 one_pos
    (fun ϑ => ⟨indicator_nonneg (fun _ _ => zero_le_one) ϑ,
      indicator_le_self' (fun _ _ => zero_le_one) ϑ⟩)
    (fun ϑ hϑ => indicator_of_notMem hϑ _) (θ - τ)
  have eq (b : Fin 3 → Fin l) : (pre b).indicator (fun _ => (1 : ℝ)) θ =
      a₀ (θ - τ + ClampedCopies.copyPoint l b) := by
    have iff : θ ∈ pre b ↔ θ - τ + ClampedCopies.copyPoint l b ∈ radialCoreBall S 0 R := by
      change θ + ClampedCopies.copyPoint l b ∈ radialCoreBall S z R ↔ _
      rw [mem_radialCoreBall_iff_sub,
        show θ + ClampedCopies.copyPoint l b - toCell (toCoord S z) =
          θ - τ + ClampedCopies.copyPoint l b by simp only [τ]; abel]
    by_cases hmem : θ ∈ pre b
    · exact (indicator_of_mem hmem fun _ => (1 : ℝ)).trans
        (indicator_of_mem (iff.mp hmem) fun _ => (1 : ℝ)).symm
    · exact (indicator_of_notMem hmem fun _ => (1 : ℝ)).trans
        (indicator_of_notMem (fun h' => hmem (iff.mpr h')) fun _ => (1 : ℝ)).symm
  change ∑ b, (pre b).indicator (fun _ => (1 : ℝ)) θ ≤ K
  simp_rw [eq]
  exact h.trans_eq (mul_one K)

/-- The indicator of a finite union is at most the sum of the indicators. -/
theorem indicator_iUnion_le_sum {α ι R : Type*} [Fintype ι] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] (U : ι → Set α) {b : R} (hb : 0 ≤ b) (x : α) :
    (⋃ j, U j).indicator (fun _ => b) x ≤ ∑ j, (U j).indicator (fun _ => b) x := by
  classical
  have pos (j : ι) : 0 ≤ (U j).indicator (fun _ => b) x := indicator_nonneg (fun _ _ => hb) x
  by_cases hx : x ∈ ⋃ j, U j
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rw [indicator_of_mem hx]
    calc
      b = (U j).indicator (fun _ => b) x := (indicator_of_mem hj fun _ => b).symm
      _ ≤ _ := Finset.single_le_sum (fun k _ => pos k) (Finset.mem_univ j)
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun j _ => pos j

/-- The expectation of a finite sum of nonnegative observables, each with expectation at most
`C`, is at most the number of terms times `C`. -/
theorem lintegral_ofReal_mul_sum_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) {a C : ℝ} (ha : 0 ≤ a) (f : ι → α → ℝ)
    (hf : ∀ j, Measurable (f j)) (h0 : ∀ j x, 0 ≤ f j x)
    (h : ∀ j, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (a * ∑ j, f j x) ∂μ ≤
      ENNReal.ofReal (a * ((Fintype.card ι : ℝ) * C)) := by
  calc
    (∫⁻ x, ENNReal.ofReal (a * ∑ j, f j x) ∂μ) =
        ∫⁻ x, ENNReal.ofReal a * ∑ j, ENNReal.ofReal (f j x) ∂μ := by
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j x]
    _ = ENNReal.ofReal a * ∑ j, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => (hf j).ennreal_ofReal),
        lintegral_finsetSum _ fun j _ => (hf j).ennreal_ofReal]
    _ ≤ ENNReal.ofReal a * ∑ _j : ι, ENNReal.ofReal C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) bot_le
    _ = ENNReal.ofReal (a * ((Fintype.card ι : ℝ) * C)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul ha,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

section Count

variable {N : ℕ}

theorem taggedCount_eq_sum (U : Set Cell) (x : Fin N → Cell × Fin 2) :
    taggedCount U x = ∑ i, U.indicator (fun _ => (1 : ℝ)) (x i).1 := by
  classical
  simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]

theorem taggedCount_nonneg (U : Set Cell) (x : Fin N → Cell × Fin 2) : 0 ≤ taggedCount U x := by
  rw [taggedCount_eq_sum]
  exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem taggedCount_le_card (U : Set Cell) (x : Fin N → Cell × Fin 2) : taggedCount U x ≤ N := by
  rw [taggedCount_eq_sum]
  calc
    (∑ i, U.indicator (fun _ => (1 : ℝ)) (x i).1) ≤ ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => indicator_le_self' (fun _ _ => zero_le_one) _
    _ = N := by simp

theorem taggedCount_mono {U V : Set Cell} (h : U ⊆ V) (x : Fin N → Cell × Fin 2) :
    taggedCount U x ≤ taggedCount V x := by
  rw [taggedCount_eq_sum, taggedCount_eq_sum]
  exact Finset.sum_le_sum fun i _ =>
    indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

/-- The torus count is subadditive over finite unions. -/
theorem taggedCount_iUnion_le {ι : Type*} [Fintype ι] (U : ι → Set Cell)
    (x : Fin N → Cell × Fin 2) :
    taggedCount (⋃ j, U j) x ≤ ∑ j, taggedCount (U j) x := by
  simp only [taggedCount_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => indicator_iUnion_le_sum U zero_le_one _

end Count

end LocalBudget

end ThermalCrystals.Ground
