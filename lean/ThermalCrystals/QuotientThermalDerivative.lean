import ThermalCrystals.QuotientCovProducts
import ThermalCrystals.QuotientThermal

/-!
# Weak differentiation of the occupation-weighted quotient density
-/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.QuotientThermal
open ThermalCrystals.Quotient

/-- A summable uniform majorant permits the interchange with each normalized
Fourier integral and controls the resulting L² representative. -/
private theorem coeff_series {ι : Type*} [Countable ι] (F : ι → Cell → ℂ)
    (hF : ∀ q, AEStronglyMeasurable (F q) μcell) {b : ι → ℝ} (hb : Summable b)
    (hB : ∀ q, ∀ᵐ x ∂μcell, ‖F q x‖ ≤ b q) :
    MemLp (fun x => ∑' q, F q x) 2 μcell ∧
      ∀ n, HasSum (fun q => coeff (F q) n) (coeff (fun x => ∑' q, F q x) n) := by
  have hs : ∀ᵐ x ∂μcell, Summable (fun q => F q x) := by
    filter_upwards [ae_all_iff.mpr hB] with x hx
    exact hb.of_norm_bounded hx
  constructor
  · refine MemLp.of_bound (.tsum hF) (∑' q, b q) ?_
    filter_upwards [ae_all_iff.mpr hB] with x hx
    have hn := Summable.of_nonneg_of_le (fun q => norm_nonneg (F q x)) hx hb
    exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hx hb)
  · intro n
    unfold coeff
    apply hasSum_integral_of_dominated_convergence (fun q (_ : Cell) => b q)
    · exact fun q => (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.mul (hF q)
    · intro q
      simpa only [norm_mul, norm_mFourier_apply, one_mul] using hB q
    · exact .of_forall (fun _ => hb)
    · exact integrable_const _
    · filter_upwards [hs] with x hx
      exact hx.hasSum.mul_left _

/-- A single orbital's density has the ordinary derivative obtained by
pairing the covariant derivative with the orbital. The opposite fibre of the
conjugate factor cancels the connection. -/
private theorem orbital_derivative (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (hB : MemLp f ∞ μcell) (i : Fin 3) (n : Fin 3 → ℤ) :
    coeff (fun x => conj (covGrad L κ hf i x) * f x + conj (f x) * covGrad L κ hf i x) n =
      (Complex.I * (L.momentum 0 n i : ℂ)) * coeff (fun x => (‖f x‖^2 : ℝ) : Cell → ℂ) n := by
  let hprod := memH1_mul (memH1_conj hf) hf hB.star hB
  have h := covGrad_mul_add L (-κ) κ (memH1_conj hf) hf hB.star hB i
  rw [neg_add_cancel] at h
  have he : (covGrad L 0 hprod i : Cell → ℂ) =ᵐ[μcell]
      fun x => conj (covGrad L κ hf i x) * f x + conj (f x) * covGrad L κ hf i x := by
    filter_upwards [h,covGrad_conj L κ hf i] with x hx hc
    exact hx.trans (by rw [hc])
  rw [← coeff_congr_ae he,coeff_covGrad]
  congr 1
  apply coeff_congr_ae
  filter_upwards with x
  rw [mul_comm,Complex.mul_conj']
  norm_cast

private theorem coeff_const_mul_raw (s : ℂ) (f : Cell → ℂ) (n : Fin 3 → ℤ) :
    coeff (fun x => s * f x) n = s * coeff f n := by
  unfold coeff
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem moment_of_flat_sum {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (F : (Fin 3 → Fin G) → ℕ → ℝ)
    (hs : Summable (fun q : (Fin 3 → Fin G) × ℕ =>
      (((G:ℝ)^3)⁻¹ * fd β μ (energy R q.1 q.2)) * F q.1 q.2)) :
    (∑' q : (Fin 3 → Fin G) × ℕ, (((G:ℝ)^3)⁻¹ * fd β μ (energy R q.1 q.2)) * F q.1 q.2)
      = moment R F := by
  rw [hs.tsum_prod,tsum_fintype]
  unfold moment
  simp only [mul_assoc,tsum_mul_left,Finset.mul_sum]

/-- The actual grid quotient density is H¹. The first bound retains the
orbitalwise factors and the mesh normalization. The second is uniform in x.
The envelope can be a polynomial in the shifted energy. -/
theorem quotientDensity_weak_derivative {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ)
    (hχ : ∀ j n, MemH1 (χ j n)) (P : (Fin 3 → Fin G) → ℕ → ℝ)
    (hm : ∀ j, Summable fun n => fd β μ (energy R j n) * (P j n)^2)
    (hB : ∀ j n, ∀ᵐ x ∂μcell, ‖χ j n x‖ ≤ P j n)
    (hD : ∀ j n i, ∀ᵐ x ∂μcell, ‖covGrad L (gridPoint G j) (hχ j n) i x‖ ≤ P j n) :
    ∃ hS : MemH1 (fun x => (quotientDensity R χ x : ℂ)), ∀ i, ∀ᵐ x ∂μcell,
      ‖covGrad L 0 hS i x‖ ≤ 2 * moment R (fun j n => ‖χ j n x‖ *
        ‖covGrad L (gridPoint G j) (hχ j n) i x‖) ∧
      2 * moment R (fun j n => ‖χ j n x‖ * ‖covGrad L (gridPoint G j) (hχ j n) i x‖)
        ≤ 2 * moment R (fun j n => (P j n)^2) := by
  classical
  let I := (Fin 3 → Fin G) × ℕ
  let w (q : I) := ((G:ℝ)^3)⁻¹ * fd β μ (energy R q.1 q.2)
  let b (q : I) := w q * (P q.1 q.2)^2
  have hw (q : I) : 0 ≤ w q :=
    mul_nonneg (by positivity) (fd_pos _ _ _).le
  have hb : Summable b := by
    apply (summable_prod_of_nonneg (f := b) (fun q => mul_nonneg (hw q) (sq_nonneg _))).2
    refine ⟨fun j => ?_, (hasSum_fintype _).summable⟩
    simpa only [b,w,mul_assoc] using (hm j).mul_left (((G:ℝ)^3)⁻¹)
  let F (q : I) (x : Cell) : ℂ := (w q : ℂ) * ((‖χ q.1 q.2 x‖^2 : ℝ) : ℂ)
  let D (i : Fin 3) (q : I) := covGrad L (gridPoint G q.1) (hχ q.1 q.2) i
  let V (i : Fin 3) (q : I) (x : Cell) :=
    (w q : ℂ) * (conj (D i q x) * χ q.1 q.2 x + conj (χ q.1 q.2 x) * D i q x)
  let A (i : Fin 3) (q : I) (x : Cell) := w q * (‖χ q.1 q.2 x‖ * ‖D i q x‖)
  have hA0 (i) (q) (x) : 0 ≤ A i q x := mul_nonneg (hw q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hA (i) (q) : ∀ᵐ x ∂μcell, A i q x ≤ b q := by
    filter_upwards [hB q.1 q.2, hD q.1 q.2 i] with x hx hd
    exact mul_le_mul_of_nonneg_left (by
      rw [sq]; exact mul_le_mul hx hd (norm_nonneg _) ((norm_nonneg _).trans hx)) (hw q)
  have hFmeas (q : I) : AEStronglyMeasurable (F q) μcell :=
    aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hχ q.1 q.2).1.aestronglyMeasurable.norm.pow 2))
  have hFn (q : I) (x : Cell) : ‖F q x‖ = w q * ‖χ q.1 q.2 x‖^2 := by
    simp [F,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw q)]
  have hFb (q : I) : ∀ᵐ x ∂μcell, ‖F q x‖ ≤ b q := by
    filter_upwards [hB q.1 q.2] with x hx
    rw [hFn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (hw q)
  have hnormV (i) (q) (x) : ‖V i q x‖ ≤ 2 * A i q x := by
    change ‖(w q : ℂ) * _‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw q)]
    apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (hw q)).trans_eq
    simp only [norm_mul, Complex.norm_conj, A]
    ring
  have hVmeas (i) (q) : AEStronglyMeasurable (V i q) μcell := by
    have hc := (hχ q.1 q.2).1.aestronglyMeasurable
    have hd := (Lp.memLp (D i q)).aestronglyMeasurable
    exact aestronglyMeasurable_const.mul ((hd.star.mul hc).add (hc.star.mul hd))
  have hVb (i) (q) : ∀ᵐ x ∂μcell, ‖V i q x‖ ≤ 2 * b q := by
    filter_upwards [hA i q] with x hx
    exact (hnormV i q x).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hFBnd (j) (n) : MemLp (χ j n) ∞ μcell := MemLp.of_bound (hχ j n).1.aestronglyMeasurable _ (hB j n)
  have hcoef (i q n) : coeff (V i q) n = (Complex.I * (L.momentum 0 n i : ℂ)) * coeff (F q) n := by
    dsimp only [V,F,D]
    rw [coeff_const_mul_raw,coeff_const_mul_raw,orbital_derivative L _ (hχ q.1 q.2) (hFBnd _ _)]
    ring
  obtain ⟨hFL,hFS⟩ := coeff_series F hFmeas hb hFb
  have hv := fun i => coeff_series (V i) (hVmeas i) (hb.mul_left 2) (hVb i)
  have htrue : (fun x => ∑' q, F q x) =ᵐ[μcell] fun x => (quotientDensity R χ x : ℂ) := by
    filter_upwards [ae_all_iff.mpr hFb] with x hx
    have hs : Summable fun q : I => w q * ‖χ q.1 q.2 x‖^2 := by
      apply Summable.of_nonneg_of_le (fun q => mul_nonneg (hw q) (sq_nonneg _)) _ hb
      exact fun q => (hFn q x).symm.le.trans (hx q)
    rw [quotientDensity, ← moment_of_flat_sum R (fun j n => ‖χ j n x‖^2) hs, Complex.ofReal_tsum]
    apply tsum_congr
    intro q
    simp only [F,w,Complex.ofReal_mul]
  let d (i : Fin 3) := (hv i).1.toLp (fun x => ∑' q, V i q x)
  have hds (i) (n) : coeff (d i) n =
      (Complex.I * (L.momentum 0 n i : ℂ)) * coeff (fun x => (quotientDensity R χ x : ℂ)) n := by
    rw [coeff_congr_ae (show (d i : Cell → ℂ) =ᵐ[μcell] _ from (hv i).1.coeFn_toLp),
      ← coeff_congr_ae htrue]
    exact ((hv i).2 n).unique (((hFS n).mul_left _).congr_fun (fun q => hcoef i q n))
  let hS := memH1_of_gradient_coeff L ((memLp_congr_ae htrue).mp hFL) d hds
  refine ⟨hS, fun i => ?_⟩
  have heq := covGrad_eq_of_coeff L 0 hS i (d i) (hds i)
  filter_upwards [(hv i).1.coeFn_toLp, ae_all_iff.mpr (hA i)] with x hx ha
  have haS := Summable.of_nonneg_of_le (fun q => hA0 i q x) ha hb
  have hnn := Summable.of_nonneg_of_le (fun q => norm_nonneg (V i q x)) (fun q => hnormV i q x) (haS.mul_left 2)
  have hgrad : covGrad L 0 hS i x = ∑' q, V i q x := by
    rw [heq]
    exact hx
  have hmA := moment_of_flat_sum R (fun j n => ‖χ j n x‖ * ‖D i (j,n) x‖) haS
  have hmb := moment_of_flat_sum R (fun j n => (P j n)^2) hb
  change ‖covGrad L 0 hS i x‖ ≤ 2 * moment R (fun j n => ‖χ j n x‖ * ‖D i (j,n) x‖) ∧ _
  rw [hgrad,←hmA]
  constructor
  · calc
      _ ≤ ∑' q, ‖V i q x‖ := norm_tsum_le_tsum_norm hnn
      _ ≤ ∑' q, 2 * A i q x := hnn.tsum_le_tsum (fun q => hnormV i q x) (haS.mul_left 2)
      _ = _ := tsum_mul_left ..
  · exact mul_le_mul_of_nonneg_left ((haS.tsum_le_tsum ha hb).trans_eq hmb) (by norm_num)

end ThermalCrystals.QuotientThermal
