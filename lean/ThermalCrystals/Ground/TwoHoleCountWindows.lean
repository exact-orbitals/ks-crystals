module

public import ThermalCrystals.Ground.TwoHoleCountMajorant
public import ThermalCrystals.Ground.TwoTagCount
public import ThermalCrystals.LatticeSums

/-! A summable weighted covering by projected physical balls controls the smooth two-hole count. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open scoped BigOperators ENNReal

namespace ThermalCrystals.Ground

open Interacting

/-- The mesh coordinate of a physical position. -/
def meshCoord (Λ : Lattice) : (Fin 3 → ℝ) →L[ℝ] Phys :=
  (((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap).comp
    (Matrix.toLin' Λ.A)).toContinuousLinearMap

/-- A mesh of spacing `h` has covering radius at most this number. -/
def twoHoleCountWindowRadius (Λ : Lattice) (h : ℝ) : ℝ := ‖meshCoord Λ‖ * h

/-- Every window is the projection of a ball to which the bound for the count applies. -/
def twoHoleCountWindow (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (h : ℝ) (c : Phys) (j : Fin 3 → ℤ) :
    Set Cell := torusBall (Λ.supercell l hl) (c + meshCoord Λ (fun i => h*(j i:ℝ)))
      (twoHoleCountWindowRadius Λ h)

/-- The coefficients of the covering are independent of the supercell and its occupation. -/
def twoHoleCountWindowWeight (h : ℝ) (j : Fin 3 → ℤ) : ℝ :=
  (3*(1+h⁻¹^2))^3 * ∏ i, (1+(j i:ℝ)^2)⁻¹

theorem twoHoleCountWindowWeight_nonneg (h : ℝ) (j : Fin 3 → ℤ) :
    0 ≤ twoHoleCountWindowWeight h j := by
  apply mul_nonneg (by positivity)
  exact Finset.prod_nonneg fun _ _ => by positivity

theorem summable_twoHoleCountWindowWeight (h : ℝ) : Summable (twoHoleCountWindowWeight h) := by
  have hs : Summable (fun m : ℤ => (1+(m:ℝ)^2)⁻¹) := by
    simpa only [Real.rpow_neg_one] using summable_one_add_int_sq_rpow (a := 1) (by norm_num)
  exact (summable_prod_fin3_int hs (fun m => by positivity)).mul_left _

/-- The centered reduced coordinate. -/
private def centered (t : UnitAddCircle) : ℝ := AddCircle.equivIoc 1 (-(1/2:ℝ)) t

private theorem centered_abs (t : UnitAddCircle) : |centered t| = ‖t‖ := by
  have h := (AddCircle.equivIoc 1 (-(1/2:ℝ)) t).property
  change -(1/2:ℝ) < centered t ∧ centered t ≤ -(1/2:ℝ)+1 at h
  have hb : |centered t| ≤ |(1:ℝ)|/2 := by
    rw [abs_one, abs_le]; exact ⟨h.1.le, by linarith [h.2]⟩
  have hc : ((centered t : ℝ) : UnitAddCircle) = t := AddCircle.coe_equivIoc
  exact ((AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).2 hb).symm.trans (congrArg norm hc)

/-- An integer index of a nearest mesh point. -/
private def meshIndex (l : ℕ) (h : ℝ) (c q : Cell) (i : Fin 3) : ℤ :=
  round ((l:ℝ) * centered (q i-c i) / h)

private theorem mesh_error (l : ℕ) {h : ℝ} (hh : 0 < h) (c q : Cell) (i : Fin 3) :
    |(l:ℝ)*centered (q i-c i) - h*(meshIndex l h c q i:ℝ)| ≤ h := by
  have hr := abs_sub_round ((l:ℝ)*centered (q i-c i)/h)
  have he : (l:ℝ)*centered (q i-c i) - h*(meshIndex l h c q i:ℝ) =
      h*((l:ℝ)*centered (q i-c i)/h - meshIndex l h c q i) := by field_simp
  rw [he, abs_mul, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hr hh.le).trans (by linarith)

private theorem circle_chord (t : UnitAddCircle) : ‖t‖ ≤ sin (π*‖t‖) := by
  have hhalf := AddCircle.norm_le_half_period (p := (1:ℝ)) (x := t) one_ne_zero
  have hhalf' : ‖t‖ ≤ 1/2 := by simpa using hhalf
  have h := Real.mul_le_sin (x := π*‖t‖) (by positivity) (by nlinarith [pi_pos])
  rw [show 2/π*(π*‖t‖) = 2*‖t‖ by field_simp] at h
  linarith [norm_nonneg t]

private theorem coord_decay_at_mesh (l : ℕ) (h : ℝ) (q c : Cell) (i : Fin 3) :
    (1+(l:ℝ)^2*circleSinSq (q i-c i))⁻¹ ≤
      (3*(1+h⁻¹^2)) * (1+(meshIndex l h c q i:ℝ)^2)⁻¹ := by
  let t := q i-c i
  let m := (meshIndex l h c q i : ℝ)
  let v := (l:ℝ) * centered t / h
  let W := (l:ℝ)*sin (π*‖t‖)
  have hr : |v-m| ≤ 1/2 := abs_sub_round v
  have hm : m^2 ≤ 2*v^2+1 := by
    rw [abs_le] at hr
    nlinarith [sq_nonneg (m-2*v), mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hr.1)]
  have hch : |(l:ℝ)*centered t| ≤ W := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (l:ℝ)), centered_abs]
    exact mul_le_mul_of_nonneg_left (circle_chord t) (by positivity)
  have hv : v^2 ≤ (h⁻¹)^2 * W^2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hch 2
    rw [sq_abs] at hsq
    simpa [v, div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hsq (sq_nonneg h⁻¹)
  have hden : 1+m^2 ≤ (3*(1+h⁻¹^2)) * (1+W^2) := by
    nlinarith [sq_nonneg h⁻¹, sq_nonneg W, mul_nonneg (sq_nonneg h⁻¹) (sq_nonneg W)]
  change (1+(l:ℝ)^2*sin (π*‖t‖)^2)⁻¹ ≤ _ * (1+m^2)⁻¹
  rw [← mul_pow]
  change (1+W^2)⁻¹ ≤ _ * (1+m^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hden

private theorem countKernel_at_mesh (l : ℕ) (h : ℝ) (c q : Cell) :
    twoHoleCountKernel l c q ≤ twoHoleCountWindowWeight h (meshIndex l h c q) := by
  unfold twoHoleCountKernel twoHoleCountWindowWeight
  calc
    _ ≤ ∏ i : Fin 3, ((3*(1+h⁻¹^2)) * (1+(meshIndex l h c q i:ℝ)^2)⁻¹) := by
      apply Finset.prod_le_prod₀
      · intro i _; unfold circleSinSq; positivity
      · intro i _; exact coord_decay_at_mesh l h q c i
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

private theorem mem_countWindow_mesh (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {h : ℝ} (hh : 0 < h)
    (c : Phys) (q : Cell) :
    q ∈ twoHoleCountWindow Λ l hl h c (meshIndex l h (greenProjection (Λ.supercell l hl) c) q) := by
  let S := Λ.supercell l hl
  let z := greenProjection S c
  let u (i : Fin 3) := centered (q i-z i)
  let j := meshIndex l h z q
  let v (i : Fin 3) := h*(j i:ℝ)
  have hu (i : Fin 3) : ((u i : ℝ) : UnitAddCircle) = q i-z i := AddCircle.coe_equivIoc
  have hdist : ‖(l:ℝ) • u - v‖ ≤ h := by
    apply (pi_norm_le_iff_of_nonneg hh.le).2
    intro i
    exact mesh_error l hh z q i
  have heq : meshCoord Λ ((l:ℝ) • u) = fromCoord S u := by
    change fromCoord Λ ((l:ℝ) • u) = fromCoord S u
    rw [← toCoord_supercell_fromCoord Λ l hl, fromCoord_toCoord]
  refine ⟨c + meshCoord Λ ((l:ℝ) • u), ?_, ?_⟩
  · change dist (c + meshCoord Λ ((l:ℝ) • u)) (c + meshCoord Λ v) ≤ ‖meshCoord Λ‖*h
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    exact ((meshCoord Λ).le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  · change greenProjection S (c + meshCoord Λ ((l:ℝ) • u)) = q
    rw [heq]
    have hsum := (toCoordCLM S).map_add c (fromCoord S u)
    change toCoord S (c + fromCoord S u) = toCoord S c + toCoord S (fromCoord S u) at hsum
    change toCell (toCoord S (c + fromCoord S u)) = q
    rw [hsum, toCoord_fromCoord]
    funext i
    change (((toCoord S c i + u i : ℝ) : UnitAddCircle)) = q i
    rw [AddCircle.coe_add, hu]
    change z i + (q i - z i) = q i
    abel

theorem measurableSet_twoHoleCountWindow (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (h : ℝ)
    (c : Phys) (j : Fin 3 → ℤ) : MeasurableSet (twoHoleCountWindow Λ l hl h c j) :=
  measurableSet_radialCoreBall _ _ _

/-- The indicator of membership in the indexed physical count window. -/
private def windowHit (U : Set Cell) (q : Cell) : ℝ := U.indicator (fun _ => (1:ℝ)) q

private theorem hit_nonneg (U : Set Cell) (q : Cell) : 0 ≤ windowHit U q :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem summable_weightHit {h : ℝ} (U : (Fin 3 → ℤ) → Set Cell) (q : Cell) :
    Summable (fun j => twoHoleCountWindowWeight h j * windowHit (U j) q) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (twoHoleCountWindowWeight_nonneg h j) (hit_nonneg _ _)) _ (summable_twoHoleCountWindowWeight h)
  intro j
  apply mul_le_of_le_one_right (twoHoleCountWindowWeight_nonneg h j)
  exact Set.indicator_le_self' (fun _ _ => zero_le_one) _

/-- A summable weighted sum of local indicators bounds the smooth kernel. -/
theorem twoHoleCountKernel_le_windows (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {h : ℝ}
    (hh : 0 < h) (c : Phys) (q : Cell) :
    twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) q ≤
      ∑' j, twoHoleCountWindowWeight h j *
        (twoHoleCountWindow Λ l hl h c j).indicator (fun _ => (1:ℝ)) q := by
  let z := greenProjection (Λ.supercell l hl) c
  let j := meshIndex l h z q
  let U := twoHoleCountWindow Λ l hl h c
  have hmem : q ∈ U j := mem_countWindow_mesh Λ l hl hh c q
  have hhit : windowHit (U j) q = 1 := Set.indicator_of_mem hmem _
  refine (countKernel_at_mesh l h z q).trans ?_
  change twoHoleCountWindowWeight h j ≤ ∑' k, twoHoleCountWindowWeight h k * windowHit (U k) q
  convert! (summable_weightHit (h := h) U q).le_tsum j (fun k _ =>
    mul_nonneg (twoHoleCountWindowWeight_nonneg h k) (hit_nonneg _ _)) using 1
  rw [hhit, mul_one]

private theorem twoHoleCountSum_le_windows (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {h : ℝ}
    (hh : 0 < h) (c : Phys) {n : ℕ} (p : TwoColumnIndex n) :
    ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (p.2.2.2 i).1 ≤
      ∑' j, twoHoleCountWindowWeight h j * twoSpecCount (twoHoleCountWindow Λ l hl h c j) p := by
  let U := twoHoleCountWindow Λ l hl h c
  let F (i : Fin n) (j : Fin 3 → ℤ) := twoHoleCountWindowWeight h j * windowHit (U j) (p.2.2.2 i).1
  calc
    _ ≤ ∑ i, ∑' j, F i j := Finset.sum_le_sum fun i _ => twoHoleCountKernel_le_windows Λ l hl hh c _
    _ = ∑' j, ∑ i, F i j := (Summable.tsum_finsetSum (fun i _ => summable_weightHit (h := h) U (p.2.2.2 i).1)).symm
    _ = _ := tsum_congr fun j => by simp [F, U, twoSpecCount, windowHit, Finset.mul_sum]

/-- The smooth symmetric multiplier is dominated by summable local spectator counts about
the two physical centres, with weights uniform in both the supercell and particle number. -/
theorem twoHoleCountMajorant_le_windows (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {h : ℝ}
    (hh : 0 < h) (c R : Phys) {n : ℕ} (p : TwoColumnIndex n) :
    twoHoleCountMajorant l (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R)
        (fun i => (p.2.2.2 i).1) ≤
      1 + ((∑' j, twoHoleCountWindowWeight h j * twoSpecCount (twoHoleCountWindow Λ l hl h c j) p) +
        ∑' j, twoHoleCountWindowWeight h j * twoSpecCount (twoHoleCountWindow Λ l hl h R j) p) := by
  unfold twoHoleCountMajorant
  rw [Finset.sum_add_distrib]
  exact add_le_add_right (add_le_add (twoHoleCountSum_le_windows Λ l hl hh c p)
    (twoHoleCountSum_le_windows Λ l hl hh R p)) 1

end ThermalCrystals.Ground
