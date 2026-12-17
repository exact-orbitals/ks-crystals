import ThermalCrystals.QuotientGridEnergy
import ThermalCrystals.MeasurableEigen
import ThermalCrystals.BottomLower.Moments

/-! The positive energy density of the original occupied grid has a uniform L² bound.
The functions in the sums are the orbitals from the supplied grid witness. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientThermal
variable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
local notation "J" => Fin 3 → Fin G

private def orbitalMoment (R : GridFDRep L β μ v ρ G) (n : ℕ) (j : J) (i : ℕ) (x : Cell) : ℝ :=
  (fd β μ (energy R j i) * (max (energy R j i) 0)^n) * ‖(R.E (gridPoint G j)).φ i x‖^2

private def fibreMoment (R : GridFDRep L β μ v ρ G) (n : ℕ) (j : J) (x : Cell) : ℝ :=
  ∑' i, orbitalMoment R n j i x

/-- Positive part taken on each energy label before the occupation sum, per physical cell. -/
def positiveEnergyDensity (R : GridFDRep L β μ v ρ G) (x : Cell) : ℝ :=
  ((G:ℝ)^3)⁻¹ * ∑ j : J, ∑' i, (fd β μ (energy R j i) * max (energy R j i) 0) *
    ‖(R.E (gridPoint G j)).φ i x‖^2

private theorem orbital_nonneg (R : GridFDRep L β μ v ρ G) (n : ℕ) (j : J) (i : ℕ) (x : Cell) :
    0 ≤ orbitalMoment R n j i x :=
  mul_nonneg (mul_nonneg (fd_pos _ _ _).le (pow_nonneg (le_max_right _ _) _)) (sq_nonneg _)

private theorem orbital_int (R : GridFDRep L β μ v ρ G) (n : ℕ) (j : J) (i : ℕ) :
    Integrable (orbitalMoment R n j i) μcell :=
  (((R.E (gridPoint G j)).memL2 i).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _

private theorem fibre_second (R : GridFDRep L β μ v ρ G) (j : J)
    (hs : Summable fun i => fd β μ (energy R j i) * (max (energy R j i) 0)^2) :
    (∀ᵐ x ∂μcell, Summable fun i => orbitalMoment R 2 j i x) ∧
    Integrable (fibreMoment R 2 j) μcell ∧
    (∫ x, fibreMoment R 2 j x ∂μcell) = ∑' i, fd β μ (energy R j i) * (max (energy R j i) 0)^2 := by
  have he i : (∫ x, orbitalMoment R 2 j i x ∂μcell) =
      fd β μ (energy R j i) * (max (energy R j i) 0)^2 := by
    simp only [orbitalMoment, integral_const_mul, MeasurableEigen.integral_orbital_norm_sq, mul_one]
  have H := MeasurableEigen.nonnegative_series (orbital_int R 2 j) (orbital_nonneg R 2 j)
    (hs.congr fun i => (he i).symm)
  exact ⟨H.1,H.2.1,H.2.2.tsum_eq.symm.trans (tsum_congr he)⟩

private theorem fibre_first (R : GridFDRep L β μ v ρ G) (j : J) (x : Cell)
    (hs : Summable fun i => orbitalMoment R 2 j i x) :
    Summable fun i => orbitalMoment R 1 j i x := by
  let W (i : ℕ) := fd β μ (energy R j i) * ‖(R.E (gridPoint G j)).φ i x‖^2
  let e (i : ℕ) := max (energy R j i) 0
  have hW i : 0 ≤ W i := mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)
  have hf (n i : ℕ) : orbitalMoment R n j i x = W i * (e i)^n := by dsimp [orbitalMoment,W,e]; ring
  have h0 : Summable W := R.summable j x
  apply Summable.of_nonneg_of_le (fun i => orbital_nonneg R 1 j i x) _ (h0.add hs)
  intro i
  change _ ≤ W i + orbitalMoment R 2 j i x
  rw [hf, hf, pow_one, ← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (hW i)
  nlinarith [sq_nonneg (e i - 1)]

private theorem fibre_young (R : GridFDRep L β μ v ρ G) (j : J) (x : Cell)
    (hs : Summable fun i => orbitalMoment R 2 j i x) (t : ℝ) :
    2*t*fibreMoment R 1 j x ≤ t^2*fibreDensity β μ (R.E (gridPoint G j)) x + fibreMoment R 2 j x := by
  let W (i : ℕ) := fd β μ (energy R j i) * ‖(R.E (gridPoint G j)).φ i x‖^2
  let e (i : ℕ) := max (energy R j i) 0
  have hW i : 0 ≤ W i := mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)
  have hf (n i : ℕ) : orbitalMoment R n j i x = W i * (e i)^n := by dsimp [orbitalMoment,W,e]; ring
  have h0 : Summable W := R.summable j x
  have h1 := fibre_first R j x hs
  have h i : (2*t)*orbitalMoment R 1 j i x ≤ t^2*W i + orbitalMoment R 2 j i x := by
    rw [hf, hf, pow_one]
    nlinarith only [mul_nonneg (hW i) (sq_nonneg (t-e i))]
  exact ((h1.mul_left (2*t)).tsum_le_tsum h ((h0.mul_left (t^2)).add hs)).trans_eq (by
    rw [Summable.tsum_add (h0.mul_left (t^2)) hs,tsum_mul_left]; rfl) |>.trans' (by
      rw [tsum_mul_left]; rfl)

/-- A common upper bound on the actual prescribed density gives a sharp squared L²
estimate in terms of the exact positive second moment. The factor L.vol is from the
grid density identity in normalized Haar measure. -/
theorem positiveEnergyDensity_L2 (R : GridFDRep L β μ v ρ G) {M : ℝ} (hM : 0 < M)
    (hρ : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (hs : ∀ j, Summable fun i => fd β μ (energy R j i) * (max (energy R j i) 0)^2) :
    MemLp (positiveEnergyDensity R) 2 μcell ∧
    (eLpNorm (positiveEnergyDensity R) 2 μcell).toReal^2 ≤
      L.vol*M * moment R (fun j i => (max (energy R j i) 0)^2) := by
  let w := ((G:ℝ)^3)⁻¹
  let b := positiveEnergyDensity R
  let c := fun x => w * ∑ j : J, fibreMoment R 2 j x
  let B := L.vol*M
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hB : 0 < B := mul_pos (vol_pos L) hM
  have hi j := fibre_second R j (hs j)
  have hb_eq x : b x = w * ∑ j : J, fibreMoment R 1 j x := by
    simp only [b,w,positiveEnergyDensity,fibreMoment,orbitalMoment,pow_one]
  have hbm : AEStronglyMeasurable b μcell := by
    simp_rw [show b = fun x => w * ∑ j : J, fibreMoment R 1 j x from funext hb_eq]
    apply AEStronglyMeasurable.const_mul
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      AEStronglyMeasurable.tsum fun i => (orbital_int R 1 j i).aestronglyMeasurable
  have hci : Integrable c μcell := (integrable_finsetSum _ fun j _ => (hi j).2.1).const_mul _
  have hcint : (∫ x, c x ∂μcell) = moment R (fun j i => (max (energy R j i) 0)^2) := by
    simp only [c,integral_const_mul,integral_finsetSum _ (fun j _ => (hi j).2.1),(fun j => (hi j).2.2),w,moment]
  have hbd : ∀ᵐ x ∂μcell, b x^2 ≤ B*c x := by
    filter_upwards [R.density,hρ,ae_all_iff.mpr (fun j => (hi j).1)] with x hd hdM hsum
    let t := b x / B
    have hy := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => fibre_young R j x (hsum j) t)) hw
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hy
    have h0 : w * ∑ j : J, fibreDensity β μ (R.E (gridPoint G j)) x ≤ B := by
      rw [← hd]; exact mul_le_mul_of_nonneg_left hdM (vol_pos L).le
    have ht : 2*t*b x ≤ t^2*B + c x := by
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h0 (sq_nonneg t)) (le_refl (c x)))
      rw [hb_eq]
      dsimp only [c]
      linarith only [hy]
    calc
      b x^2 = B*(2*t*b x-t^2*B) := by dsimp only [t]; field_simp [hB.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht]) hB.le
  have hsq : Integrable (fun x => b x^2) μcell := (hci.const_mul B).mono' (hbm.pow 2)
    (hbd.mono fun x hx => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  have hb : MemLp b 2 μcell := (memLp_two_iff_integrable_sq hbm).2 hsq
  refine ⟨hb,?_⟩
  have he : (∫ x, b x^2 ∂μcell) = (eLpNorm b 2 μcell).toReal^2 := by
    rw [← Lp.norm_toLp b hb, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hb.coeFn_toLp.mono fun x hx => ?_)
    simp only
    rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hle := integral_mono_ae hsq (hci.const_mul B) hbd
  rw [integral_const_mul,hcint,he] at hle
  exact hle

/-- The positive part of the signed density is bounded by the positive spectral
sum wherever both energy series have their usual convergent meaning. -/
theorem energyDensity_pos_le_positiveEnergyDensity (R : GridFDRep L β μ v ρ G)
    (hs : ∀ j, Summable fun i => fd β μ (energy R j i) * (max (energy R j i) 0)^2)
    (hSigned : ∀ᵐ x ∂μcell, ∀ j : J, Summable fun i =>
      fd β μ (energy R j i) * energy R j i * ‖(R.E (gridPoint G j)).φ i x‖^2) :
    ∀ᵐ x ∂μcell, max (energyDensity R x) 0 ≤ positiveEnergyDensity R x := by
  filter_upwards [hSigned,ae_all_iff.mpr fun j => (fibre_second R j (hs j)).1] with x hS htwo
  have hw : 0 ≤ ((G:ℝ)^3)⁻¹ := by positivity
  apply max_le
  · apply mul_le_mul_of_nonneg_left _ hw
    apply Finset.sum_le_sum
    intro j _
    have hone := fibre_first R j x (htwo j)
    simp only [orbitalMoment,pow_one] at hone
    apply (hS j).tsum_le_tsum _ hone
    intro i
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (fd_pos _ _ _).le) (sq_nonneg _)
  · exact mul_nonneg hw (Finset.sum_nonneg fun j _ => tsum_nonneg fun i =>
      mul_nonneg (mul_nonneg (fd_pos _ _ _).le (le_max_right _ _)) (sq_nonneg _))

end ThermalCrystals.QuotientThermal
