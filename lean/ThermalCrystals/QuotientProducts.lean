import ThermalCrystals.Rellich

/-!
# Products of bounded Fourier H¹ cell functions

The coefficient of a product of two L² functions is an absolutely summable
convolution. This permits the weak Leibniz rule coefficient by coefficient,
with all factors represented on the same Haar probability cell.
-/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate

noncomputable section
namespace ThermalCrystals.Quotient
local notation "Modes" => Fin 3 → ℤ

/-- Parseval for the modulated conjugate of one factor gives the convolution
at every mode, including its summability. Neither factor needs to be smooth. -/
theorem hasSum_coeff_mul {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (n : Modes) : HasSum (fun k : Modes => coeff f k * coeff g (n-k))
      (coeff (fun x => f x * g x) n) := by
  let z (x : Cell) := conj (UnitAddTorus.mFourier (-n) x * g x)
  have hz : MemLp z 2 μcell := by
    have hw : MemLp (fun x => UnitAddTorus.mFourier (-n) x) ∞ μcell :=
      MemLp.of_bound (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable 1
        (.of_forall fun x => (norm_mFourier_apply _ x).le)
    exact (hw.fun_mul (r := 2) hg).star
  have hzcoeff (k : Modes) : conj (coeff z k) = coeff g (n-k) := by
    unfold coeff
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [z, map_mul, starRingEnd_self_apply]
    rw [← UnitAddTorus.mFourier_neg, neg_neg]
    rw [← mul_assoc, ← UnitAddTorus.mFourier_add]
    congr 2
    abel_nf
  let F := cellToLp hf
  let Z := cellToLp hz
  have hinner : inner2 Z F = coeff (fun x => f x*g x) n := by
    unfold inner2 coeff
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hz.coeFn_toLp] with x hx hy
    change conj (hz.toLp z x) * hf.toLp f x = _
    rw [hx,hy]
    simp only [z,starRingEnd_self_apply]
    ring
  rw [← hinner]
  apply (UnitAddTorus.hasSum_prod_mFourierCoeff Z F).congr_fun
  intro k
  change _ = conj (coeff (Z : Cell → ℂ) k) * coeff (F : Cell → ℂ) k
  rw [
    coeff_congr_ae (show (Z : Cell → ℂ) =ᵐ[μcell] z from hz.coeFn_toLp),
    coeff_congr_ae (show (F : Cell → ℂ) =ᵐ[μcell] f from hf.coeFn_toLp),hzcoeff]
  ring

theorem coeff_add_integrable {f g : Cell → ℂ} (hf : Integrable f μcell)
    (hg : Integrable g μcell) (n : Modes) :
    coeff (fun x => f x + g x) n = coeff f n + coeff g n := by
  unfold coeff
  simp only [mul_add]
  apply integral_add
  · exact hf.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (.of_forall fun x => (norm_mFourier_apply (-n) x).le)
  · exact hg.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
      (.of_forall fun x => (norm_mFourier_apply (-n) x).le)

/-- A Leibniz identity for possibly different Fourier multipliers. The
multiplier on the product splits across the two factor frequencies. -/
theorem coeff_mul_rule_L1 {f g df dg : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (hdf : MemLp df 2 μcell) (hdg : MemLp dg 2 μcell)
    {a b c : Modes → ℂ} (hfa : ∀ n, coeff df n = a n * coeff f n)
    (hgb : ∀ n, coeff dg n = b n * coeff g n)
    (hab : ∀ n k, c n = a k + b (n-k)) (n : Modes) :
    coeff (fun x => df x * g x + f x * dg x) n = c n * coeff (fun x => f x*g x) n := by
  have h₁ := hasSum_coeff_mul hdf hg n
  have h₂ := hasSum_coeff_mul hf hdg n
  have h := (hasSum_coeff_mul hf hg n).mul_left (c n)
  rw [coeff_add_integrable (memLp_one_iff_integrable.mp (hdf.fun_mul (r := 1) hg))
    (memLp_one_iff_integrable.mp (hf.fun_mul (r := 1) hdg))]
  exact (h₁.add h₂).unique (h.congr_fun fun k => by
    simp only [hfa,hgb,hab n k]
    ring)

/-- A Leibniz identity for possibly different Fourier multipliers. The
multiplier on the product splits across the two factor frequencies. -/
theorem coeff_mul_rule {f g df dg : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (hdf : MemLp df 2 μcell) (hdg : MemLp dg 2 μcell)
    (_hfB : MemLp f ∞ μcell) (_hgB : MemLp g ∞ μcell)
    {a b c : Modes → ℂ} (hfa : ∀ n, coeff df n = a n * coeff f n)
    (hgb : ∀ n, coeff dg n = b n * coeff g n)
    (hab : ∀ n k, c n = a k + b (n-k)) (n : Modes) :
    coeff (fun x => df x * g x + f x * dg x) n = c n * coeff (fun x => f x*g x) n :=
  coeff_mul_rule_L1 hf hg hdf hdg hfa hgb hab n

private theorem norm_mode_coeff (i : Fin 3) (n : Modes) (a : ℂ) :
    ‖(n i : ℂ) * a‖^2 = (n i : ℝ)^2 * ‖a‖^2 := by
  rw [norm_mul,mul_pow]
  simp

/-- Each reduced-frequency multiplier on H¹ is an actual L² field. The
physical derivative is assembled from these multipliers and lattice factors. -/
theorem exists_mode_derivative {f : Cell → ℂ} (hf : MemH1 f) (i : Fin 3) :
    ∃ d : Cell → ℂ, MemLp d 2 μcell ∧ ∀ n : Modes, coeff d n = (n i : ℂ) * coeff f n := by
  let a (n : Modes) := (n i : ℂ) * coeff f n
  have ha : Memℓp a 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat,a,norm_mode_coeff]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hf.2
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (Finset.single_le_sum (f := fun j : Fin 3 => (n j : ℝ)^2) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let y : lp (fun _ : Modes => ℂ) 2 := ⟨a,ha⟩
  let d : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm y
  refine ⟨d,Lp.memLp d, fun n => ?_⟩
  rw [coeff_coeFn_eq_repr]
  change ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm y)) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- An L² function with L² Fourier multipliers in all three directions
belongs to the project's inhomogeneous Fourier H¹ space. -/
theorem memH1_of_mode_derivatives {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (hd : ∀ i : Fin 3, ∃ d : Cell → ℂ, MemLp d 2 μcell ∧
      ∀ n : Modes, coeff d n = (n i : ℂ) * coeff f n) : MemH1 f := by
  choose d hm hc using hd
  have hsum (i : Fin 3) : Summable (fun n : Modes => (n i : ℝ)^2 * ‖coeff f n‖^2) := by
    simpa only [hc,norm_mode_coeff] using (parseval (hm i)).summable
  refine ⟨hf, ((parseval hf).summable.add (summable_sum (s := Finset.univ) fun i _ => hsum i)).congr ?_⟩
  intro n
  simp [add_mul,Finset.sum_mul]

/-- Bounded H¹ functions form an algebra, with no pointwise differentiability
required and with the exact raw product as the representative. -/
theorem memH1_mul {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g)
    (hfB : MemLp f ∞ μcell) (hgB : MemLp g ∞ μcell) : MemH1 (fun x => f x*g x) := by
  apply memH1_of_mode_derivatives (hf.1.fun_mul (r := 2) hgB)
  intro i
  obtain ⟨df,hdf,hfa⟩ := exists_mode_derivative hf i
  obtain ⟨dg,hdg,hgb⟩ := exists_mode_derivative hg i
  refine ⟨_,(hdf.fun_mul (r := 2) hgB).add (hfB.fun_mul (r := 2) hdg),fun n => ?_⟩
  exact coeff_mul_rule hf.1 hg.1 hdf hdg hfB hgB hfa hgb
    (c := fun n => (n i : ℂ)) (fun n k => by simp) n

/-- Conjugation reverses Fourier modes. -/
theorem coeff_conjugate (f : Cell → ℂ) (n : Modes) :
    coeff (fun x => conj (f x)) n = conj (coeff f (-n)) := by
  unfold coeff
  rw [← integral_conj]
  simp only [neg_neg, map_mul, UnitAddTorus.mFourier_neg]

/-- Complex conjugation preserves the normalized periodic H¹ domain. -/
theorem memH1_conj {f : Cell → ℂ} (hf : MemH1 f) : MemH1 (fun x => conj (f x)) := by
  refine ⟨hf.1.star, ?_⟩
  have h := hf.2.comp_injective (i := fun n : Modes => -n) neg_injective
  apply h.congr
  intro n
  simp [coeff_conjugate]

end ThermalCrystals.Quotient
