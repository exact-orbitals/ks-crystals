module

public import ThermalCrystals.SpectralLimitResolvent
public import ThermalCrystals.NearbySpectralCutoff

/-! A lower bound for the density of a Bloch fibre. The constant function is projected onto the
low-energy eigenfunctions, and the shifted resolvent controls the error uniformly on the cell. -/

open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit Uniqueness NearbyCutoff

/-- If the resolvent `(H + S)⁻¹` maps `L²` to `L^∞` with small norm, then the projection of the
constant `1` onto the low energies is at least `1/2` in absolute value everywhere. The density of
the fibre is then at least `f(S) / 4`. -/
theorem fibre_floor_of_resolvent {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {β μ S : ℝ} (hβ : 0 < β) (hS : 0 < S)
    (hs : Summable fun i => fd β μ (E.ε i))
    (hpoint : ∀ x, Summable fun i => fd β μ (E.ε i) * ‖E.φ i x‖^2)
    (gap : ∀ i, 1 ≤ E.ε i + S) (g : Lp ℂ 2 μcell)
    (hg : ∀ i, (hilbertBasis E).repr g i = (E.ε i : ℂ) * inner2 (E.φ i) (fun _ => 1))
    {d : ℝ} (hd : 0 ≤ d) (hsmall : d*(2*‖g‖) ≤ 1/2)
    (hb : ∀ f, ∀ᵐ x ∂μcell, ‖spectralResolvent E S gap f x‖ ≤ d * ‖f‖) :
    ∀ᵐ x ∂μcell, fd β μ S / 4 ≤ fibreDensity β μ E x := by
  classical
  let b := hilbertBasis E
  let I := lowModes E β μ (S-1) hβ hs
  let oneC := fun _ : Cell => (1:ℂ)
  let p := project E I oneC
  have hI (i) : i ∈ I ↔ E.ε i ≤ S := by simp [I]
  let a (i : ℕ) : ℝ := if i ∈ I then 0 else (E.ε i + S)/E.ε i
  have ha (i) : |a i| ≤ 2 := by
    by_cases hi : i ∈ I
    · simp [a,hi]
    · have he := lt_of_not_ge (mt (hI i).mpr hi)
      have hp := hS.trans he
      rw [show a i = _ from ite_eq_right hi,abs_of_nonneg (div_nonneg (by linarith) hp.le)]
      exact (div_le_iff₀ hp).mpr (by linarith)
  let T := basisMultiplier b a (by norm_num : (0:ℝ) ≤ 2) ha
  have hT : ‖T g‖ ≤ 2 * ‖g‖ := (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (basisMultiplier_norm_le b a (by norm_num) ha) (norm_nonneg _))
  have hp := project_memLp E I oneC
  have hone : MemLp oneC 2 μcell := memLp_const 1
  have hrest := hone.sub hp
  let u := hrest.toLp (oneC-p)
  have hu : spectralResolvent E S gap (T g) = u := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [spectralResolvent_coeff,basisMultiplier_coeff,hg]
    have hcoef : b.repr u i = inner2 (E.φ i) oneC - inner2 (E.φ i) p := by
      rw [HilbertBasis.repr_apply_apply,hilbertBasis_apply,eigenvector_inner,
        MeasurableEigen.inner2_congr_ae (Filter.EventuallyEq.rfl (f:=E.φ i)) hrest.coeFn_toLp]
      unfold inner2
      simp only [Pi.sub_apply,mul_sub]
      exact integral_sub (inner2_pair_integrable (E.memL2 i) hone) (inner2_pair_integrable (E.memL2 i) hp)
    rw [hcoef,show inner2 (E.φ i) p = _ from inner_project E I oneC i]
    by_cases hi : i ∈ I
    · simp [a,hi]
    · have he := hS.trans (lt_of_not_ge (mt (hI i).mpr hi))
      have hε : (E.ε i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
      have hsum_ne : ((E.ε i:ℂ)+(S:ℂ)) ≠ 0 := by exact_mod_cast (add_pos he hS).ne'
      simp only [a,hi,ite_false,sub_zero,oneC,Complex.ofReal_add,Complex.ofReal_inv,Complex.ofReal_div]
      field_simp [hε,hsum_ne]
  have hbound := (hb (T g)).mono fun x hx => hx.trans ((mul_le_mul_of_nonneg_left hT hd).trans hsmall)
  rw [hu] at hbound
  filter_upwards [hbound,hrest.coeFn_toLp] with x hux hx
  change u x = 1 - p x at hx
  change ‖u x‖ ≤ 1/2 at hux
  rw [hx] at hux
  have htri := norm_sub_le (1-p x) (-p x)
  simp only [sub_neg_eq_add,sub_add_cancel,norm_one,norm_neg] at htri
  have hpx : 1/2 ≤ ‖p x‖ := by linarith
  have hsq : 1/4 ≤ ‖p x‖^2 := by nlinarith [sq_nonneg (‖p x‖-1/2)]
  have hcc := fd_projection_le E β μ (S-1) hβ hs hone (by simp [oneC,inner2]) x (hpoint x)
  simp only [sub_add_cancel] at hcc
  exact (by linarith only [mul_le_mul_of_nonneg_left hsq (fd_pos β μ S).le] :
      fd β μ S / 4 ≤ fd β μ S * ‖p x‖^2).trans hcc

end ThermalCrystals.PrescribedDensity
