import ThermalCrystals.DirectCountPhysicalProfile
import ThermalCrystals.DirectCountGramBank

/-! # Physical directional kinetic cost of the very rows used by the signed trial -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary CanonicalOccupations

def windowAxis (S : Lattice) (f : Cell → ℝ) (j : Fin 3) (θ : Cell) : ℝ :=
  deriv (fun t : ℝ => f (greenProjection S (t • EuclideanSpace.single j 1)+θ)) 0

private def carrier (u : Phys → ℝ) (a : ℝ) (y : Phys) (k : Fin 3 → ℤ) (s : Bool) (x : Phys) :=
  blobRoot u a y x * (if s then Real.sin (cellWindowPhase (4*a) y k x) else Real.cos (cellWindowPhase (4*a) y k x))

private theorem carrier_data {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0<a) (y : Phys)
    (k : Fin 3 → ℤ) (b : Bool) : ContDiff ℝ ∞ (carrier u a y k b) ∧ HasCompactSupport (carrier u a y k b) := by
  have h := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  have hg : ContDiff ℝ ∞ (blobRoot u a y) := contDiff_const.mul h.1
  have cg : HasCompactSupport (blobRoot u a y) := h.2.1.mul_left
  cases b
  · exact ⟨hg.mul (BlobBudget.phase_smooth _ _ _).cos,cg.mul_right⟩
  · exact ⟨hg.mul (BlobBudget.phase_smooth _ _ _).sin,cg.mul_right⟩

private def slotGrad {n : ℕ} (m : Fin n → ℕ) (S : Lattice) (u : Phys → ℝ)
    (a : Fin n → ℝ) (y : Fin n → Phys) (s : WindowSlots m) (j : Fin 3) (θ : Cell) : ℝ :=
  (Real.sqrt (m s.1:ℝ))⁻¹ * periodizedSmear S
    (fun x => fderiv ℝ (carrier u (a s.1) (y s.1) s.2.1 s.2.2) x (EuclideanSpace.single j 1)) θ

private lemma slotGrad_data {n : ℕ} (m : Fin n → ℕ) (S : Lattice) {u : Phys → ℝ} (hu : UnitBlob u)
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys) (s : WindowSlots m) (j : Fin 3) :
    Continuous (slotGrad m S u a y s j) ∧ ∀ θ, HasDerivAt
      (fun t : ℝ => slotColumn m S u a y s (greenProjection S (t • EuclideanSpace.single j 1)+θ))
      (slotGrad m S u a y s j θ) 0 := by
  obtain ⟨h,c⟩ := carrier_data hu (ha s.1) (y s.1) s.2.1 s.2.2
  let v : Phys := EuclideanSpace.single j 1
  have hD := (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))
  refine ⟨(continuous_of_isSmoothCell (periodizedSmear_smooth S hD (c.fderiv_apply ℝ v))).const_mul _,?_⟩
  intro θ
  have zero : greenProjection S (0:Phys)=0 := by
    change toCell (S.A⁻¹.mulVec (0:Fin 3 → ℝ))=0
    rw [Matrix.mulVec_zero]
    rfl
  have der := (periodized_along S h c v θ 0).const_mul (Real.sqrt (m s.1:ℝ))⁻¹
  simp only [zero_smul,zero,zero_add] at der
  rcases s with ⟨i,k,b⟩
  cases b <;> exact der

private theorem mask_axis_integral {d q : ℕ} (S : Lattice) (j : Fin 3)
    {raw rows : Fin d → Cell → ℝ} {p : Finset (Fin d) → ℝ} (rot : GramMaskRotation q raw rows p)
    (v : Fin d → Cell → ℝ) (cv : ∀ k, Continuous (v k))
    (hdv : ∀ k θ, HasDerivAt (fun t : ℝ => raw k (greenProjection S (t • EuclideanSpace.single j 1)+θ)) (v k θ) 0) :
    moment p (fun I => ∑ k, occupied I k * ∫ θ, (windowAxis S (rows k) j θ)^2 ∂cellMeasure S)
      ≤ ∑ k, ∫ θ, (v k θ)^2 ∂cellMeasure S := by
  obtain ⟨Q,s,P,orth,law,row⟩ := rot
  let D := fun k θ => (Real.sqrt (s k))⁻¹ * ∑ b, Q b k*v b θ
  have hd k θ : windowAxis S (rows k) j θ = D k θ := by
    unfold windowAxis
    simp_rw [row]
    exact ((HasDerivAt.fun_sum (u:=univ) fun b _ => (hdv b θ).const_mul (Q b k)).const_mul _).deriv
  have cD k : Continuous (D k) :=
    (continuous_finsetSum univ fun b _ => (cv b).const_mul (Q b k)).const_mul _
  let μ := cellMeasure S
  have intD (k : Fin d) : Integrable (fun θ => (D k θ)^2) μ := ((cD k).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have intV (k : Fin d) : Integrable (fun θ => (v k θ)^2) μ := ((cv k).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [hd]
  rw [← show P.prob=p from funext law,P.linear]
  have point θ : (∑ k, s k*(D k θ)^2) ≤ ∑ b, (v b θ)^2 := by
    rw [←window_rotation_squares Q orth (fun b => v b θ)]
    apply sum_le_sum
    intro k _
    dsimp only [D]
    by_cases pos : 0<s k
    · rw [mul_pow,inv_pow,Real.sq_sqrt pos.le,←mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt pos)]
      simp [sq_nonneg]
  calc
    (∑ k, s k * ∫ θ, (D k θ)^2 ∂μ) = ∫ θ, ∑ k, s k*(D k θ)^2 ∂μ := by
      symm
      calc
        _ = ∑ k, ∫ θ, s k*(D k θ)^2 ∂μ := integral_finsetSum univ (fun k _ => (intD k).const_mul (s k))
        _ = _ := sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ∫ θ, ∑ k, (v k θ)^2 ∂μ := integral_mono
      (integrable_finsetSum univ fun k _ => (intD k).const_mul (s k))
      (integrable_finsetSum _ fun k _ => intV k) point
    _ = _ := integral_finsetSum univ fun k _ => intV k

private theorem sum_slotGrad {n : ℕ} (m : Fin n → ℕ) (S : Lattice) (u : Phys → ℝ)
    (a : Fin n → ℝ) (y : Fin n → Phys) (j : Fin 3) :
    let μ := cellMeasure S
    (∑ z : WindowSlots m, ∫ θ, (slotGrad m S u a y z j θ)^2 ∂μ) =
      ∑ i, (∑ k ∈ windowModes (m i), windowPairCost S u (a i) (y i) k j)/(m i:ℝ) := by
  intro μ
  have scale (z : WindowSlots m) :
      (∫ θ, (slotGrad m S u a y z j θ)^2 ∂μ) =
        (∫ θ, (periodizedSmear S (fun x => fderiv ℝ (carrier u (a z.1) (y z.1) z.2.1 z.2.2)
          x (EuclideanSpace.single j 1)) θ)^2 ∂μ)/(m z.1:ℝ) := by
    simp only [slotGrad,mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),integral_const_mul]
    ring
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,Finset.sum_div]
  simp_rw [Fintype.sum_bool,scale]
  change (∑ k : windowModes (m i), _) = _
  rw [←Finset.sum_coe_sort (windowModes (m i))]
  apply sum_congr rfl
  intro k _
  rw [←add_div,add_comm]
  rfl

/-- The occupied rows themselves have continuous Cartesian derivatives.
This includes every zero mode of the Gram rotation. -/
theorem GramMaskRotation.window_axis {n q : ℕ} (m : Fin n → ℕ) (S : Lattice)
    {u : Phys → ℝ} (hu : UnitBlob u) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys)
    {rows : WindowRowIndex m → Cell → ℝ} {p : Finset (WindowRowIndex m) → ℝ}
    (rot : GramMaskRotation q (blockColumn m S u a y) rows p) (j : Fin 3) (k : WindowRowIndex m) :
    Continuous (windowAxis S (rows k) j) ∧ ∀ θ, HasDerivAt
      (fun t : ℝ => rows k (greenProjection S (t • EuclideanSpace.single j 1)+θ))
      (windowAxis S (rows k) j θ) 0 := by
  let e := (Fintype.equivFin (WindowSlots m)).symm
  let v := fun b => slotGrad m S u a y (e b) j
  have ht b := slotGrad_data m S hu a ha y (e b) j
  obtain ⟨Q,s,P,orth,law,row⟩ := rot
  let D := fun θ => (Real.sqrt (s k))⁻¹ * ∑ b, Q b k*v b θ
  have der θ : HasDerivAt (fun t : ℝ => rows k (greenProjection S (t • EuclideanSpace.single j 1)+θ)) (D θ) 0 := by
    simp_rw [row]
    exact (HasDerivAt.fun_sum (u:=univ) fun b _ => ((ht b).2 θ).const_mul (Q b k)).const_mul _
  have same : windowAxis S (rows k) j=D := funext fun θ => (der θ).deriv
  rw [same]
  exact ⟨(continuous_finsetSum univ fun b _ => (ht b).1.const_mul (Q b k)).const_mul _,der⟩

/-- The normalized mask rows are those passed to the signed pair and
fixed-spin preparation. The integral is over the physical cell volume. -/
theorem GramMaskRotation.window_kinetic {n q : ℕ} (m : Fin n → ℕ) (S : Lattice)
    {u : Phys → ℝ} (hu : UnitBlob u) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys)
    {rows : WindowRowIndex m → Cell → ℝ} {p : Finset (WindowRowIndex m) → ℝ}
    (rot : GramMaskRotation q (blockColumn m S u a y) rows p) (j : Fin 3) :
    moment p (fun I => ∑ k, occupied I k * ∫ θ, (windowAxis S (rows k) j θ)^2 ∂cellMeasure S) ≤
      ∑ i, (∑ k ∈ windowModes (m i), windowPairCost S u (a i) (y i) k j)/(m i:ℝ) := by
  let e := (Fintype.equivFin (WindowSlots m)).symm
  let v := fun k => slotGrad m S u a y (e k) j
  have hraw k := slotGrad_data m S hu a ha y (e k) j
  exact (mask_axis_integral S j rot v (fun k => (hraw k).1) (fun k => (hraw k).2)).trans_eq
    ((e.sum_comp (fun z => ∫ θ, (slotGrad m S u a y z j θ)^2 ∂cellMeasure S)).trans (sum_slotGrad m S u a y j))

end ThermalCrystals.BlobBudget
