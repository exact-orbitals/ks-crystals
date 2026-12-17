import ThermalCrystals.ProbeFree

/-! Separation from every reciprocal translate on the reduced Brillouin zone.
Removing a pair of thin slabs has arbitrarily small normalized volume and
leaves a common kinetic lower bound for every Fourier label. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.FixedTargetCooling

/-- Slabs at both ends of the first reduced coordinate are omitted. -/
def interiorStrip (s : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi univ fun j => Ico (if j=0 then s else 0) (if j=0 then 1-s else 1)

theorem interiorStrip_subset_zone {s : ℝ} (hs : 0 ≤ s) : interiorStrip s ⊆ BZ := by
  intro κ hκ i _
  change 0 ≤ κ i ∧ κ i < 1
  have h := hκ i (Set.mem_univ i)
  by_cases hi : i = 0
  · subst i
    have h₀ : s ≤ κ 0 ∧ κ 0 < 1-s := by simpa using h
    exact ⟨hs.trans h₀.1,lt_of_lt_of_le h₀.2 (by linarith)⟩
  · simpa [hi] using h

/-- The discarded region has normalized reciprocal volume exactly twice its
reduced width, independently of lattice shape. -/
theorem discarded_zone_volume {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    volume.real (BZ \ interiorStrip s) = 2*s := by
  have hmeas : MeasurableSet (interiorStrip s) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [measureReal_sdiff (interiorStrip_subset_zone hs) hmeas (by rw [volume_BZ]; simp),
    Measure.real,volume_BZ,ENNReal.toReal_one,Measure.real]
  have hvol : volume (interiorStrip s) = ENNReal.ofReal (1-2*s) := by
    rw [interiorStrip,Real.volume_pi_Ico]
    norm_num [Fin.prod_univ_three,sub_sub]
    ring_nf
  rw [hvol, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Uniform physical energy separation for all reciprocal labels on the kept
strip. In particular the corners that represent alternative lifts of Γ are
excluded with the same volume estimate. -/
theorem interiorStrip_kinetic_floor (L : Lattice) {s : ℝ} (hs : 0 ≤ s)
    {κ : Fin 3 → ℝ} (hk : κ ∈ interiorStrip s) (n : Fin 3 → ℤ) :
    2 * kinCoercConst L * s^2 ≤ L.kin κ n := by
  let u := fun j => (n j:ℝ) + κ j
  let w := (Matrix.transpose L.A⁻¹).mulVec u
  have hu : u = (Matrix.transpose L.A).mulVec w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit,
      Matrix.transpose_one, Matrix.one_mulVec]
  have hrow : u 0 = ∑ j, L.A j 0 * w j := by
    conv_lhs => rw [hu]
    simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
  have hκ : s ≤ κ 0 ∧ κ 0 < 1-s := by simpa [interiorStrip] using hk 0 (Set.mem_univ _)
  have habs : s ≤ |u 0| := by
    by_cases hz : 0 ≤ n 0
    · have hz' : (0:ℝ) ≤ n 0 := by exact_mod_cast hz
      exact (show s ≤ u 0 by dsimp [u]; linarith [hκ.1]).trans (le_abs_self _)
    · have hz' : (n 0:ℝ) ≤ -1 := by exact_mod_cast (show n 0 ≤ -1 by omega)
      exact (show s ≤ -(u 0) by dsimp [u]; linarith [hκ.2]).trans (neg_le_abs _)
  have hsquare : s^2 ≤ (u 0)^2 := by simpa using pow_le_pow_left₀ hs habs 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => L.A j 0) w
  rw [← hrow] at hCS
  have hA : (∑ j, (L.A j 0)^2) ≤ frobSq L := Finset.single_le_sum
    (f := fun i => ∑ j, (L.A j i)^2) (fun _ _ => by positivity) (Finset.mem_univ 0)
  have hcost := (hsquare.trans hCS).trans
    (mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hm j : (((2*Real.pi) • w) j)^2 = 4*Real.pi^2*(w j)^2 := by
    simp only [Pi.smul_apply,smul_eq_mul]; ring
  change 2 * (Real.pi^2 / frobSq L) * s^2 ≤ (1/2:ℝ) * ∑ j, (((2*Real.pi) • w) j)^2
  simp_rw [hm, ← Finset.mul_sum]
  have hf := frobSq_pos L
  field_simp
  nlinarith only [hcost]

end ThermalCrystals.FixedTargetCooling
