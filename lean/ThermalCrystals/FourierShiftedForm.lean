import ThermalCrystals.FourierFormCoordinates

/-!
# The shifted Bloch form on the Fourier H¹ Hilbert space

Pull the physical cell form back along Fourier synthesis. The coercive lower
bound makes its diagonal nonnegative. The kinetic upper bound and the
infinitesimal potential bound control its diagonal from above; the Hermitian
Cauchy–Schwarz inequality then bounds the full sesquilinear map.
-/

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate

noncomputable section
namespace ThermalCrystals.Passage
open Uniqueness

local notation "H" => Lp ℂ 2 μcell
local notation "J" => h1Synthesis

/-- Changing the right representative on a Haar-null set preserves the physical fibre form. -/
theorem form_ae_right (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (f : Cell → ℂ) {g g' : Cell → ℂ} (h : g =ᵐ[μcell] g') :
    form L v κ f g = form L v κ f g' := by
  unfold form kinForm
  apply congrArg₂ (· + ·)
  · exact tsum_congr (fun n => by rw [coeff_congr_ae h n])
  · apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]

/-- The raw cell pairing agrees with the Hilbert inner product of its L² classes. -/
theorem inner2_coeLp (f g : H) : inner2 f g = inner ℂ f g := by
  simpa only [Lp.toLp_coeFn] using (raw_inner_toLp (Lp.memLp f) (Lp.memLp g)).symm

/-- The same identity with an arbitrary raw representative as the right test. -/
theorem inner2_coeLp_raw (f : H) {g : Cell → ℂ} (hg : MemLp g 2 μcell) :
    inner2 f g = inner ℂ f (cellToLp hg) := by
  simpa only [Lp.toLp_coeFn, cellToLp] using (raw_inner_toLp (Lp.memLp f) hg).symm

/-- The actual shifted physical form on Fourier H¹ coordinates. -/
private def rawShift (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (S : ℝ)
    (u z : FourierH1) : ℂ :=
  form L v κ (J u) (J z) + (S : ℂ) * inner ℂ (J u) (J z)

private theorem rawShift_symm (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (S : ℝ) (u z : FourierH1) :
    conj (rawShift L v κ S z u) = rawShift L v κ S u z := by
  simp only [rawShift,map_add,map_mul,Complex.conj_ofReal,inner_conj_symm]
  rw [← form_conj L v κ (h1Synthesis_memH1 z) (h1Synthesis_memH1 u)]

private def rawShiftMap (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (S : ℝ)
    (hv : AEStronglyMeasurable v μcell) (hd : ∀ u : FourierH1, FormDom v (J u)) :
    FourierH1 →ₗ⋆[ℂ] FourierH1 →ₗ[ℂ] ℂ := by
  apply LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (rawShift L v κ S)
  · intro u z y
    simp only [rawShift,map_add, inner_add_left]
    rw [form_ae_left L v κ (Lp.coeFn_add (J u) (J z)),
      form_add_left L v κ (hd u).1 (hd z).1 (hd y).1
        (potential_pair_integrable hv (hd u) (hd y)) (potential_pair_integrable hv (hd z) (hd y))]
    ring
  · intro c u z
    simp only [rawShift,map_smul, inner_smul_left,smul_eq_mul]
    rw [form_ae_left L v κ (Lp.coeFn_smul c (J u)), form_smul_left L v κ (hd u).1 (hd z).1]
    ring
  · intro u z y
    simp only [rawShift,map_add, inner_add_right]
    rw [form_ae_right L v κ (J u) (Lp.coeFn_add (J z) (J y)),
      form_add_right L v κ hv (hd u) (hd z) (hd y)]
    ring
  · intro c u z
    simp only [rawShift,map_smul,inner_smul_right,smul_eq_mul,RingHom.id_apply]
    rw [form_ae_right L v κ (J u) (Lp.coeFn_smul c (J z)), form_smul_right L v κ (hd u).1 (hd z).1]
    ring

private theorem hermitian_bounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : ∀ x y, conj (A y x) = A x y)
    (hn : ∀ x, 0 ≤ (A x x).re) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ x, (A x x).re ≤ C * ‖x‖^2) (u z : V) : ‖A u z‖ ≤ C * ‖u‖ * ‖z‖ := by
  let core : PreInnerProductSpace.Core ℂ V := {
    inner := fun x y => A x y
    conj_inner_symm := hs
    re_inner_nonneg := hn
    add_left := fun x y z => by simp
    smul_left := fun x y r => by simp }
  have hcs := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ V _ _ _ core u z
  change ‖A u z‖ * ‖A z u‖ ≤ (A u u).re * (A z z).re at hcs
  have hnorm : ‖A z u‖ = ‖A u z‖ := by rw [← hs u z, Complex.norm_conj]
  rw [hnorm] at hcs
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ‖A u z‖^2 ≤ (A u u).re * (A z z).re := by simpa only [pow_two] using hcs
    _ ≤ (C * ‖u‖^2) * (C * ‖z‖^2) := mul_le_mul (hdiag u) (hdiag z) (hn z) (by positivity)
    _ = _ := by ring

/-- Any coercive shift for the actual fibre form produces a bounded Hermitian
sesquilinear form on *all* Fourier H¹ coordinates, retaining the same shift
and lower-bound constant. -/
theorem exists_bounded_shifted_form (L : Lattice) (v : Cell → ℝ) {κ : Fin 3 → ℝ}
    {p S a : ℝ} (hp : 3 / 2 < p) (hv : MemLp v (ENNReal.ofReal p) μcell)
    (ha : 0 < a)
    (hco : ∀ f : Cell → ℂ, MemH1 f → a * cellEnergy f ≤
      (form L v κ f f).re + S*(inner2 f f).re) :
    ∃ B : FourierH1 →L⋆[ℂ] FourierH1 →L[ℂ] ℂ,
      (∀ u z, B u z = form L v κ (J u) (J z) + (S:ℂ)*inner ℂ (J u) (J z)) ∧
      (∀ u z, conj (B z u) = B u z) ∧ (∀ u, a * ‖u‖^2 ≤ (B u u).re) := by
  obtain ⟨R,hR,hpot⟩ := lp_ball_infinitesimal hp (W := lpNorm v (ENNReal.ofReal p) μcell)
    lpNorm_nonneg zero_lt_one
  have hbound : eLpNorm v (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal (lpNorm v (ENNReal.ofReal p) μcell) :=
    (ofReal_lpNorm hv).symm.le
  have hd (u : FourierH1) : FormDom v (J u) := (hpot v hbound _ (h1Synthesis_memH1 u)).1
  let A := rawShiftMap L v κ S hv.aestronglyMeasurable hd
  have he (u z : FourierH1) : A u z = rawShift L v κ S u z := rfl
  have hs (u z) : conj (A z u) = A u z := rawShift_symm L v κ S u z
  have heRe (u : FourierH1) : (A u u).re =
      (form L v κ (J u) (J u)).re + S * (inner2 (J u) (J u)).re := by
    rw [he,rawShift,inner2_coeLp]
    simp
  have hlo (u) : a * ‖u‖^2 ≤ (A u u).re := by
    rw [heRe, ← h1Synthesis_energy u]
    exact hco _ (h1Synthesis_memH1 u)
  have hn (u) : 0 ≤ (A u u).re := (mul_nonneg ha.le (sq_nonneg _)).trans (hlo u)
  let K := 4 * Real.pi^2 * (∑ j, ∑ i, |L.A⁻¹ i j|^2) * (1 + ∑ i, (κ i)^2)
  have hK (f : Cell → ℂ) (hf : MemH1 f) : (kinForm L κ f f).re ≤ K * cellEnergy f := by
    have hsum := hasSum_kinetic_norm_sq L κ hf
    rw [← hsum.tsum_eq, cellEnergy, ← tsum_mul_left]
    apply hsum.summable.tsum_le_tsum (fun n => ?_) (hf.2.mul_left K)
    simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_right (kin_le_weight L κ n)
      (sq_nonneg ‖coeff f n‖)
  let C := |K| + 1 + (R + |S|) * ‖J‖^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdiag (u : FourierH1) : (A u u).re ≤ C * ‖u‖^2 := by
    let f : H := J u
    have hM : (∫ x, ‖f x‖^2 ∂μcell) = ‖f‖^2 := by
      rw [← inner2_self_re (Lp.memLp f), inner2_coeLp]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
    obtain ⟨hi,hform⟩ := form_self_re L v κ hv.aestronglyMeasurable (hd u)
    have hpotU := (hpot v hbound f (h1Synthesis_memH1 u)).2
    have hI := integral_mono hi (hd u).2 (fun x => mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have hkin := hK f (h1Synthesis_memH1 u)
    change (kinForm L κ f f).re ≤ K * cellEnergy f at hkin
    have hE : cellEnergy f = ‖u‖^2 := h1Synthesis_energy u
    change (∫ x, |v x| * ‖f x‖^2 ∂μcell) ≤ 1 * cellEnergy f + R * _ at hpotU
    rw [hE,hM,one_mul] at hpotU
    rw [hE] at hkin
    have hJ : ‖f‖^2 ≤ ‖J‖^2 * ‖u‖^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h1Synthesis.le_opNorm u) 2
    rw [heRe,hform,inner2_self_re (Lp.memLp f),hM]
    dsimp only [C]
    change _ + S * ‖f‖^2 ≤ _
    have htotal := mul_le_mul_of_nonneg_left hJ (add_nonneg hR.le (abs_nonneg S))
    nlinarith only [hI,hpotU,hkin,htotal,mul_le_mul_of_nonneg_right (le_abs_self S) (sq_nonneg ‖f‖),
      mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg ‖u‖)]
  refine ⟨A.mkContinuous₂ C (hermitian_bounded A hs hn hC hdiag), ?_, hs, hlo⟩
  exact fun u z => he u z

end ThermalCrystals.Passage
