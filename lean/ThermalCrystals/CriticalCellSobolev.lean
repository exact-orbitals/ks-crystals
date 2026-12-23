module

public import ThermalCrystals.Uniqueness.KatoPolynomial
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.Uniqueness.FourierApprox
public import ThermalCrystals.Uniqueness.Fatou
public import ThermalCrystals.FDSpectralTail
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import ThermalCrystals.FourierCoefficients

/-! The Sobolev embedding of `H¹` into `L⁶` on the cell. The Euclidean inequality is applied to a
trigonometric polynomial times a cutoff function, and the general case follows from Fatou's lemma.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals
open Uniqueness

local notation "Modes" => Fin 3 → ℤ
private theorem derivative_sq_bound (T : Phys →L[ℝ] ℂ) :
    ‖T‖^2 ≤ 3 * ∑ j : Fin 3, ‖T (EuclideanSpace.single j 1)‖^2 := by
  let e (j : Fin 3) : Phys := EuclideanSpace.single j 1
  have hT : ‖T‖ ≤ ∑ j, ‖T (e j)‖ := by
    apply T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    intro y
    have hrep : (∑ j : Fin 3, (y j) • e j) = y := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
    conv_lhs => rw [← hrep, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [map_smul, norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y j) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hT 2
  exact hsq.trans (by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖T (e j)‖))

private theorem lpNorm_pow_eq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (n : ℕ) (hn : 0 < n) {u : α → E} (hu : MemLp u n μ) :
    lpNorm u n μ ^ n = ∫ x, ‖u x‖^n ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn.ne') (by simp) hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
  rw [← Real.rpow_natCast,← Real.rpow_mul (integral_nonneg fun _ => by positivity),
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'),Real.rpow_one]

private theorem euclidean_sixth_moment :
    ∃ K ≥ (0 : ℝ), ∀ u : Phys → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ x, ‖u x‖^6) ≤ K*(∑ j : Fin 3, (∫ x, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2))^3 := by
  let C : ℝ≥0 := SNormLESNormFDerivOfEqConst ℂ (volume : Measure Phys) 2
  refine ⟨(C:ℝ)^6*27,by positivity,fun u hu huc => ?_⟩
  have hdu : MemLp (fderiv ℝ u) 2 volume :=
    (hu.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (huc.fderiv ℝ)
  have hu6 : MemLp u 6 volume := hu.continuous.memLp_of_hasCompactSupport huc
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Phys)
    (hu.of_le (by simp)) huc (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num) (by simp) (by norm_num)
  have hr : lpNorm u 6 volume ≤ (C:ℝ)*lpNorm (fderiv ℝ u) 2 volume := by
    have he : eLpNorm u 6 volume ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume := by simpa [C] using h
    simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,toReal_eLpNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hdu.eLpNorm_ne_top) he
  have hDi (i : Fin 3) : Integrable (fun x => ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖^2) volume :=
    (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (p := (2 : ℝ≥0∞)) (huc.fderiv_apply ℝ _)).integrable_norm_pow (p := 2) (by decide)
  have hgrad := integral_mono (hdu.integrable_norm_pow (p := 2) (by decide))
    ((integrable_finsetSum Finset.univ fun i _ => hDi i).const_mul 3) (fun x => derivative_sq_bound (fderiv ℝ u x))

  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hDi i)] at hgrad
  have h6 := pow_le_pow_left₀ lpNorm_nonneg hr 6
  have hu6eq : lpNorm u 6 volume ^ 6 = ∫ x, ‖u x‖^6 := by simpa using lpNorm_pow_eq_integral 6 (by decide) hu6
  have hd2eq : lpNorm (fderiv ℝ u) 2 volume ^ 2 = ∫ x, ‖fderiv ℝ u x‖^2 := by simpa using lpNorm_pow_eq_integral 2 (by decide) hdu
  rw [hu6eq, mul_pow,
    show lpNorm (fderiv ℝ u) 2 volume ^ 6 = (lpNorm (fderiv ℝ u) 2 volume ^ 2)^3 by ring,
    hd2eq] at h6
  exact h6.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hgrad 3)
    (by positivity : 0 ≤ (C:ℝ)^6)).trans_eq (by ring))

private theorem polynomial_sixth_moment :
    ∃ D ≥ (0 : ℝ), ∀ (s : Finset Modes) (a : Modes → ℂ),
      (∫ θ, ‖∑ n ∈ s, a n * UnitAddTorus.mFourier n θ‖^6 ∂μcell) ≤
        D * (∑ n ∈ s, modeWeight n * ‖a n‖^2)^3 := by
  let L : Lattice := ⟨1, by simp⟩
  have hvol : L.vol = 1 := by simp [L,Lattice.vol]
  obtain ⟨χ,B,hχ,hc,hB,hχb,hχone⟩ := exists_cell_cutoff L
  obtain ⟨t,ht⟩ := compact_subset_cells L hc
  obtain ⟨K,hK,hSob⟩ := euclidean_sixth_moment
  let N : ℝ := t.card
  let A := 16*Real.pi^2 * ∑ j, ∑ i, |L.A⁻¹ i j|^2
  let Q := 4*N*A + 6*B^2*N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨K*Q^3,by dsimp [Q]; positivity,fun s a => ?_⟩
  let f (θ : Cell) := ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ
  let g (j : Fin 3) (θ : Cell) := ∑ n ∈ s, (a n * (Complex.I * (L.momentum 0 n j : ℂ))) * UnitAddTorus.mFourier n θ
  let E := ∑ n ∈ s, modeWeight n * ‖a n‖^2
  have hfm : Measurable f := Finset.measurable_sum s fun n _ =>
    measurable_const.mul (UnitAddTorus.mFourier n).continuous.measurable
  have hgm (j : Fin 3) : Measurable (g j) := Finset.measurable_sum s fun n _ =>
    measurable_const.mul (UnitAddTorus.mFourier n).continuous.measurable
  have hd (x : Phys) (j : Fin 3) : fderiv ℝ (L.lift f) x (EuclideanSpace.single j 1) = L.lift (g j) x := by
    rw [show f = (fun θ => ∑ n ∈ s, a n * UnitAddTorus.mFourier n θ) from rfl,
      fderiv_lift_fourier_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [Lattice.lift]
    ring
  let u : Phys → ℂ := fun x => χ x • L.lift f x
  have hu : ContDiff ℝ ∞ u := hχ.smul (contDiff_lift_fourier_sum L s a)
  have huc : HasCompactSupport u := hc.smul_right
  have hi : MemLp u 6 volume := hu.continuous.memLp_of_hasCompactSupport huc
  have hcell := cell_integral_le_global L (hfm.norm.pow_const 6) (fun θ => by positivity)
    (hi.integrable_norm_pow (p := 6) (by decide)) (fun x => by positivity) (fun x hx => by
      change ‖L.lift f x‖^6 = ‖χ x • L.lift f x‖^6
      rw [hχone x hx,one_smul])
  have hgrad := (cutoff_half_gradient_le L hχ hc (fun x => ⟨(hχb x).1,(hχb x).2.1⟩)
    (fun x => (hχb x).2.2) t ht hfm (memH1_fourier_sum s a).1 hgm
    (fun j => (memH1_fourier_sum s (fun n => a n * (Complex.I * (L.momentum 0 n j : ℂ)))).1)
    (contDiff_lift_fourier_sum L s a) hd).2
  dsimp only [g,f] at hgrad
  rw [half_gradient_fourier_sum, integral_norm_fourier_sum,hvol,mul_one] at hgrad
  have hz : (0 : Fin 3 → ℝ) ∈ BZ := by intro i _; norm_num
  have hkin : (∑ n ∈ s, L.kin 0 n * ‖a n‖^2) ≤ A*E := by
    dsimp only [E]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => (mul_le_mul_of_nonneg_right
      (kin_le_weight_of_mem_BZ L hz n) (sq_nonneg _)).trans_eq (by dsimp only [A,modeWeight]; ring)
  have hmass : (∑ n ∈ s, ‖a n‖^2) ≤ E := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hh : 1 ≤ modeWeight n := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (sq_nonneg ‖a n‖)
  have hG : (∑ j : Fin 3, (∫ x, ‖fderiv ℝ u x (EuclideanSpace.single j 1)‖^2)) ≤ Q*E := by
    change 1/2 * _ ≤ 2*N*_+3*B^2*N*_ at hgrad
    dsimp only [Q]
    nlinarith only [hgrad, mul_le_mul_of_nonneg_left hkin hN,
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (sq_nonneg B) hN)]
  have hp := (hSob u hu huc).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => integral_nonneg fun _ => sq_nonneg _) hG 3) hK)
  have hcell' := hcell.2
  rw [hvol,one_mul] at hcell'
  exact hcell'.trans (hp.trans_eq (by ring))

/-- The Sobolev inequality in `L⁶` on the cell, with a constant independent of the lattice. -/
theorem fourier_h1_lpNorm_six :
    ∃ C > (0 : ℝ), ∀ (f : Cell → ℂ), MemH1 f →
      MemLp f 6 μcell ∧ lpNorm f 6 μcell ≤ C*Real.sqrt
        (∑' n : Modes, (1+∑ i, (n i : ℝ)^2)*‖coeff f n‖^2) := by
  obtain ⟨D,hD,hpoly⟩ := polynomial_sixth_moment
  let C := D+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hCD : D ≤ C^6 := by
    have h1 : 1 ≤ C := by dsimp [C]; linarith
    exact (by dsimp [C]; linarith : D ≤ C).trans (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 6 by decide))
  refine ⟨C,hC,fun f hf => ?_⟩
  let E := ∑' n : Modes, modeWeight n * ‖coeff f n‖^2
  have hE : 0 ≤ E := tsum_nonneg fun n => mul_nonneg (by dsimp [modeWeight]; positivity) (sq_nonneg _)
  obtain ⟨s,hae⟩ := exists_fourier_polynomials_ae hf.1
  let P (j : ℕ) (x : Cell) := ∑ n ∈ s j, coeff f n * UnitAddTorus.mFourier n x
  have hcont (j : ℕ) : Continuous (P j) := continuous_finsetSum _ fun n _ => continuous_const.mul (UnitAddTorus.mFourier n).continuous
  have hfat := integrable_nonneg_ae_limit_le μcell (u := fun j x => ‖P j x‖^6)
    (f := fun x => ‖f x‖^6)
    (fun j => ((hcont j).norm.pow 6).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ _ => by positivity) (hae.mono fun x hx => hx.norm.pow 6) (B := D*E^3)
    (fun j => (hpoly _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun n (_ : n ∈ s j) => mul_nonneg (show 0 ≤ modeWeight n by unfold modeWeight; positivity) (sq_nonneg ‖coeff f n‖))
      (hf.2.sum_le_tsum _ fun n _ => mul_nonneg (show 0 ≤ 1 + ∑ i, (n i : ℝ)^2 by positivity) (sq_nonneg _)) 3) hD))
  have hmem : MemLp f 6 μcell := by
    rw [← integrable_norm_rpow_iff hf.1.aestronglyMeasurable (by norm_num) (by simp)]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using hfat.1
  refine ⟨hmem,?_⟩
  change lpNorm f 6 μcell ≤ C*Real.sqrt E
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) (by positivity)
  have hm6 : lpNorm f 6 μcell ^ 6 = ∫ x, ‖f x‖^6 ∂μcell := by simpa using lpNorm_pow_eq_integral 6 (by decide) hmem
  rw [hm6,mul_pow,
    show Real.sqrt E ^ 6 = (Real.sqrt E ^2)^3 by ring, Real.sq_sqrt hE]
  exact hfat.2.trans (mul_le_mul_of_nonneg_right hCD (by positivity))

end ThermalCrystals
