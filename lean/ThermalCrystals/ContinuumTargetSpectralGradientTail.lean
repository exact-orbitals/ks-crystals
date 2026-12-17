import ThermalCrystals.ContinuumTargetSpectralFourier
import ThermalCrystals.PassageShift
import ThermalCrystals.InverseCompactProducts

/-! Uniform approximation of graph-bounded covariant gradients in L⁴.
A finite family of Fourier tests separates the compact H¹ ball in L⁴
from each complement of a zero neighbourhood. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
open Passage Uniqueness
local notation "X" => Lp ℂ 4 μcell
local notation "Mode" => Fin 3 → ℤ

local instance : Fact (1 ≤ ENNReal.ofReal 4) := ⟨by norm_num⟩

private theorem continuous_coeff_four (n : Mode) : Continuous (fun f : X => coeff f n) := by
  let p := ENNReal.ofReal (4/3)
  letI : Fact (1 ≤ p) := ⟨by dsimp [p]; norm_num⟩
  letI : ENNReal.HolderConjugate p 4 := by
    constructor
    change (ENNReal.ofReal (4/3))⁻¹ + (4:ℝ≥0∞)⁻¹ = _
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4/3),
      ←ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4),←ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let w := UnitAddTorus.mFourier (-n)
  have hw : MemLp w p μcell := w.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let Q := B.lpPairing μcell p 4 (hw.toLp w)
  apply Q.continuous.congr
  intro f
  rw [show Q f = ∫ x, B (hw.toLp w x) (f x) ∂μcell from B.lpPairing_eq_integral (hw.toLp w) f]
  exact integral_congr_ae (hw.coeFn_toLp.mono fun x hx => by simp [hx,B,w])

private theorem compact_low_modes (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Finset Mode, ∀ u : X, MemH1 (u : Cell → ℂ) → fourierEnergy u ≤ D →
      (∀ m ∈ Q, coeff u m = 0) → ‖u‖ < δ := by
  have C : IsCompact (fourierBall 4 D) := by
    apply isCompact_fourierBall_of_higher_moment (s:=5) (by norm_num) (by norm_num)
    obtain ⟨K,hK,embed⟩ := cell_h1_five
    refine ⟨Real.toNNReal (K*Real.sqrt D),fun f hf hD => ?_⟩
    obtain ⟨hm,hb⟩ := embed f hf
    rw [←ofReal_lpNorm hm]
    exact ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) hK.le))
  let S := fourierBall 4 D ∩ {u : X | δ ≤ ‖u‖}
  have hS : IsCompact S := C.inter_right (isClosed_le continuous_const continuous_norm)
  let O (n : Mode) := {u : X | coeff u n ≠ 0}
  have hO (n) : IsOpen (O n) := isOpen_ne_fun (continuous_coeff_four n) continuous_const
  have cover : S ⊆ ⋃ n, O n := by
    intro u hu
    apply mem_iUnion.mpr
    by_contra! hz
    have hh : cellToLp hu.1.1.1 = 0 := by
      apply (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr.injective
      apply lp.ext
      funext n
      rw [←coeff_eq_repr hu.1.1.1]
      exact (not_ne_iff.mp (hz n)).trans (congrArg (fun z : lp (fun _ : Mode => ℂ) 2 => z n)
        (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr.map_zero).symm
    have he : (u : Cell → ℂ) =ᵐ[μcell] 0 := by
      have h := hu.1.1.1.coeFn_toLp.symm
      change (u : Cell → ℂ) =ᵐ[μcell] (cellToLp hu.1.1.1 : Cell → ℂ) at h
      rw [hh] at h
      exact h.trans (Lp.coeFn_zero ℂ 2 μcell)
    have : u = 0 := Lp.ext (he.trans (Lp.coeFn_zero ℂ 4 μcell).symm)
    have bad : δ ≤ ‖u‖ := hu.2
    simp only [this,norm_zero] at bad
    exact hδ.not_ge bad
  obtain ⟨Q,hQ⟩ := hS.elim_finite_subcover O hO cover
  refine ⟨Q,fun u hu hE hm => lt_of_not_ge fun h => ?_⟩
  rcases mem_iUnion.mp (hQ ⟨⟨hu,hE⟩,h⟩) with ⟨i,hi⟩
  rcases mem_iUnion.mp hi with ⟨hmem,hne⟩
  exact hne (hm i hmem)

private theorem fourierSection_coeff (Q : Finset Mode) (f : Cell → ℂ) (m : Mode) :
    coeff (fourierSection Q f) m = if m ∈ Q then coeff f m else 0 := by
  convert coeff_fourier_sum Q (coeff f) m using 2
  ext x
  simp [fourierSection,ContinuousMap.sum_apply,smul_eq_mul]

/-- The same finite section controls every H¹ field, irrespective of its
fibre or its choice in an eigenspace. -/
theorem fourier_h1_uniform_quartic (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Finset Mode, ∀ (f : Cell → ℂ) (hf : MemH1 f), fourierEnergy f ≤ D →
      lpNorm (f-(fourierSection Q f : Cell → ℂ)) 4 μcell < δ := by
  classical
  obtain ⟨Q,hQ⟩ := compact_low_modes D hδ
  refine ⟨Q,?_⟩
  intro f hf hE
  let P := fourierSection Q f
  have hP : MemH1 (P : Cell → ℂ) := by
    convert memH1_fourier_sum Q (coeff f) using 1
    ext x
    simp [P,fourierSection,ContinuousMap.sum_apply,smul_eq_mul]
  let r := f-(P : Cell → ℂ)
  have hr : MemH1 r := by simpa only [r,sub_eq_add_neg,neg_one_smul] using memH1_add hf (memH1_smul hP (-1:ℂ))
  have hcoeff m : coeff r m = if m ∈ Q then 0 else coeff f m := by
    change coeff (f-(P : Cell → ℂ)) m = _
    rw [show f-(P : Cell → ℂ) = f+(-1:ℂ) • (P : Cell → ℂ) by simp [sub_eq_add_neg],
      coeff_add hf.1 (memH1_smul hP _).1,coeff_smul hP.1,fourierSection_coeff]
    split <;> simp [*]
  obtain ⟨hr4,_⟩ := fourier_h1_lpNorm_four.choose_spec.2 r hr
  let u := hr4.toLp r
  have heq : (u : Cell → ℂ) =ᵐ[μcell] r := hr4.coeFn_toLp
  have ht (m : Mode) := (coeff_congr_ae heq m).trans (hcoeff m)
  have hu : MemH1 (u : Cell → ℂ) :=
    ⟨hr.1.ae_eq heq.symm,by simpa only [coeff_congr_ae heq] using hr.2⟩
  have huE : fourierEnergy u ≤ D := by
    apply (hu.2.tsum_le_tsum _ hf.2).trans hE
    intro m
    rw [ht]
    split <;> simp [*] <;> positivity
  have out := hQ u hu huE (fun m hm => by simp [ht,hm])
  simpa only [u,Lp.norm_toLp,toReal_eLpNorm] using out

/-- Scaling the same cutoff gives a degree-one error in the band scale. -/
theorem fourier_h1_scaled_quartic (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Finset Mode, ∀ (f : Cell → ℂ) (hf : MemH1 f) {p : ℝ}, 0 < p →
      fourierEnergy f ≤ D*p^2 → lpNorm (f-(fourierSection Q f : Cell → ℂ)) 4 μcell ≤ δ*p := by
  obtain ⟨Q,hQ⟩ := fourier_h1_uniform_quartic D hδ
  refine ⟨Q,?_⟩
  intro f hf p hp hE
  let c : ℂ := (p⁻¹ : ℝ)
  have hF := memH1_smul hf c
  have energy : fourierEnergy (c • f) = p⁻¹^2 * fourierEnergy f := by
    unfold fourierEnergy
    rw [←tsum_mul_left]
    apply tsum_congr
    intro m
    rw [coeff_smul hf.1,norm_mul,show ‖c‖ = p⁻¹ by simp [c,hp.le],mul_pow]
    ring
  have h := hQ (c • f) hF (by
    rw [energy,inv_pow,inv_mul_eq_div]
    exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr hE)
  have eq : c • f - (fourierSection Q (c • f) : Cell → ℂ) =
      c • (f - (fourierSection Q f : Cell → ℂ)) := by
    ext x
    simp only [fourierSection,ContinuousMap.sum_apply,ContinuousMap.smul_apply,Pi.smul_apply,
      Pi.sub_apply,coeff_smul hf.1,smul_eq_mul,mul_sub,Finset.mul_sum,mul_assoc]
  rw [eq,lpNorm_const_smul,coe_nnNorm,show ‖c‖ = p⁻¹ by simp [c,hp.le],inv_mul_eq_div] at h
  exact (div_lt_iff₀ hp).mp h |>.le

end ThermalCrystals.ContinuumTarget
