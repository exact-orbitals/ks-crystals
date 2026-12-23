module

public import ThermalCrystals.Uniqueness.KatoExpansion
public import ThermalCrystals.FDUniformKinetic

/-! # The comparison of two Fermi–Dirac densities

The integral of `(v - w) (n_w - n_v)` is a sum over the overlaps of the orbitals, in each fibre and
after the average over the Brillouin zone. Every term of the sum is nonnegative. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Uniqueness

open SpectralLimit Interacting FDSpectralTail

variable {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ} {β : ℝ}

/-- The integral of the absolute value of a second Kato potential against the
fibre density is bounded uniformly in the quasi-momentum. -/
theorem kato_fibre_density_bound (hβ : 0 < β) (hv : Kato L v) (hw : Kato L w) :
    ∃ M : ℝ, ∀ κ ∈ BZ, ∀ E : Eigenbasis L v κ,
      Integrable (fun x => w x * fibreDensity β 0 E x) μcell ∧
      (∫ x, ‖w x * fibreDensity β 0 E x‖ ∂μcell) ≤ M := by
  obtain ⟨a, ha, C, hC, D, hD, V⟩ := kato_shifted_form_bounds hv
  obtain ⟨_, _, R, hR, K, hK, W⟩ := kato_shifted_form_bounds hw
  obtain ⟨B, heat⟩ := heat_trace_uniform L (half_pos hβ) (div_pos ha hD) C
  let A := 2 * Real.exp (β*(0+C)) * (2/β) / (a/K)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * B, fun κ hκ E => ?_⟩
  let P (i : ℕ) := ∫ x, |w x| * ‖E.φ i x‖^2 ∂μcell
  have comparison (i : ℕ) :
      a/D * (kinForm L κ (E.φ i) (E.φ i)).re ≤ E.ε i + C ∧ a/K * P i ≤ E.ε i + C := by
    obtain ⟨_, low, high⟩ := V κ hκ _ (E.eigen i).1.1
    have other := (W κ hκ _ (E.eigen i).1.1).2.2
    rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl,
      mul_one, Complex.ofReal_re, Complex.one_re, mul_one] at low
    rw [E.orthonormal i i, ite_eq_left rfl, Complex.one_re, mul_one] at high other
    have nonneg : 0 ≤ ∫ x, |v x| * ‖E.φ i x‖^2 ∂μcell := integral_nonneg fun _ => by positivity
    have scale {t p : ℝ} (ht : 0 < t) (hp : p ≤ t * fourierEnergy (E.φ i)) :
        a/t * p ≤ E.ε i + C := by
      refine (mul_le_mul_of_nonneg_left hp (div_pos ha ht).le).trans ?_
      rw [← mul_assoc, div_mul_cancel₀ _ ht.ne']
      exact low
    exact ⟨scale hD (by linarith only [high, nonneg, hC]),
      scale hK (by unfold P; linarith only [other, hR, kinForm_self_nonneg L κ (E.eigen i).1.1])⟩
  obtain ⟨heatSum, heatBound⟩ := heat hκ E (fun i => (comparison i).1)
  let G (i : ℕ) (x : Cell) := fd β 0 (E.ε i) * (|w x| * ‖E.φ i x‖^2)
  have gi (i) : Integrable (G i) μcell :=
    (W κ hκ _ (E.eigen i).1.1).1.2.const_mul _
  have gn (i x) : 0 ≤ G i x := mul_nonneg (fd_pos _ _ _).le (by positivity)
  have major (i) : (∫ x, G i x ∂μcell) ≤ A * Real.exp (-(β/2) * E.ε i) := by
    unfold G
    rw [integral_const_mul]
    exact fd_kinetic_per_mode hβ (div_pos ha hK) hC
      (show 0 ≤ P i from integral_nonneg fun _ => by positivity) (comparison i).2
  have summ := Summable.of_nonneg_of_le (fun i => integral_nonneg (gn i)) major (heatSum.mul_left A)
  obtain ⟨_, integrable, sum⟩ := MeasurableEigen.nonnegative_series gi gn summ
  have eq : (fun x => ‖w x * fibreDensity β 0 E x‖) = fun x => ∑' i, G i x := by
    funext x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (MeasurableEigen.fibreDensity_nonneg E β 0 x),
      fibreDensity, ← tsum_mul_left]
    exact tsum_congr fun i => by unfold G; ring
  have trace := ((gibbsFormBounds_of_kato hv).occupation hκ E hβ 0).1
  have hd := (MeasurableEigen.fibreDensity_integrable_of_summable E β 0 trace).2.1
  rw [← eq] at integrable
  refine ⟨(integrable_norm_iff (hw.1.mul hd.aestronglyMeasurable)).mp integrable, ?_⟩
  rw [eq, ← sum.tsum_eq]
  refine (summ.tsum_le_tsum major (heatSum.mul_left A)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left heatBound hA

private theorem overlap_difference (hβ : 0 < β) (hv : Kato L v) (hw : Kato L w)
    (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    (hs : ∀ x, Summable fun j => fd β 0 (F.ε j) * ‖F.φ j x‖^2) :
    Integrable (fun x => (v x - w x) * fibreDensity β 0 F x) μcell ∧
    HasSum (fun p : ℕ × ℕ => overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
      ((E.ε p.1 - F.ε p.2) * fd β 0 (F.ε p.2)))
      (∫ x, (v x - w x) * fibreDensity β 0 F x ∂μcell) := by
  have iv := ((kato_fibre_density_bound hβ hw hv).choose_spec κ hκ F).1
  have iw := ((kato_fibre_density_bound hβ hw hw).choose_spec κ hκ F).1
  have absInt {V : Cell → ℝ} (hi : Integrable (fun x => V x * fibreDensity β 0 F x) μcell) :
      Integrable (fun x => |V x| * fibreDensity β 0 F x) μcell := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (MeasurableEigen.fibreDensity_nonneg F β 0 _)]
      using hi.norm
  have gv := gibbsFormBounds_of_kato hv
  have gw := gibbsFormBounds_of_kato hw
  obtain ⟨trace, energy, _, _⟩ := gw.occupation hκ F hβ 0
  have hi := (MeasurableEigen.fibreDensity_integrable_of_summable F β 0 trace).2.1
  have double := (overlap_energy_sum_le gv gw hκ E F hβ 0 0 hs hi iv iw).1
  simp only [sub_zero] at double
  have cross := fibre_cross_form_hasSum F β 0 hv.1 hw.1 hs (absInt iv) (absInt iw) energy
  have row (j : ℕ) : HasSum (fun i => overlap (hilbertBasis E) (hilbertBasis F) i j *
      ((E.ε i - F.ε j) * fd β 0 (F.ε j)))
      (fd β 0 (F.ε j) * (form L v κ (F.φ j) (F.φ j)).re - F.ε j * fd β 0 (F.ε j)) := by
    have h := kato_form_hasSum hv hκ E (F.eigen j).1.1
    have p := canonical_parseval E (F.memL2 j)
    rw [F.orthonormal, ite_eq_left rfl, Complex.one_re] at p
    convert (h.sub (p.mul_left (F.ε j))).mul_right (fd β 0 (F.ε j)) using 1
    · funext i
      rw [overlap_inner2]
      ring
    · ring
  have total := (((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr double.hasSum).prod_fiberwise row).unique
    (cross.sub energy.hasSum)
  have diff : (fun x => (v x - w x) * fibreDensity β 0 F x) =
      fun x => v x * fibreDensity β 0 F x - w x * fibreDensity β 0 F x := by
    funext x
    rw [sub_mul]
  rw [diff, integral_sub iv iw]
  refine ⟨iv.sub iw, ?_⟩
  convert double.hasSum using 1
  rw [total]
  ring

/-- One fibre of the density comparison at chemical potential zero, with the chemical
potentials absorbed into the two potentials. The sum is over the product of both bases. -/
theorem fibre_density_identity (hβ : 0 < β) (hv : Kato L v) (hw : Kato L w)
    (hκ : κ ∈ BZ) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    (hsE : ∀ x, Summable fun i => fd β 0 (E.ε i) * ‖E.φ i x‖^2)
    (hsF : ∀ x, Summable fun j => fd β 0 (F.ε j) * ‖F.φ j x‖^2) :
    HasSum (fun p : ℕ × ℕ => overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
      ((E.ε p.1 - F.ε p.2) * (fd β 0 (F.ε p.2) - fd β 0 (E.ε p.1))))
      (∫ x, (v x - w x) * (fibreDensity β 0 F x - fibreDensity β 0 E x) ∂μcell) := by
  obtain ⟨iF, sF⟩ := overlap_difference hβ hv hw hκ E F hsF
  obtain ⟨iE, sE⟩ := overlap_difference hβ hw hv hκ F E hsE
  have eq : (fun x => (v x - w x) * (fibreDensity β 0 F x - fibreDensity β 0 E x)) =
      fun x => (v x - w x) * fibreDensity β 0 F x + (w x - v x) * fibreDensity β 0 E x := by
    funext x
    ring
  rw [eq, integral_add iF iE]
  refine (sF.add ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr sE)).congr_fun fun p => ?_
  have symm : overlap (hilbertBasis F) (hilbertBasis E) p.2 p.1 =
      overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 := by
    rw [overlap, overlap, norm_inner_symm]
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, symm]
  ring

private theorem kato_density_prod (hβ : 0 < β) (hv : Kato L v) (hw : Kato L w)
    {r : Cell → ℝ} (B : BlochFDRep L β 0 v r) :
    Integrable (fun p : (Fin 3 → ℝ) × Cell => w p.2 * fibreDensity β 0 (B.E p.1) p.2)
      ((volume.restrict BZ).prod μcell) := by
  have hm : AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × Cell =>
      w p.2 * fibreDensity β 0 (B.E p.1) p.2) ((volume.restrict BZ).prod μcell) :=
    hw.1.comp_snd.mul B.integrable.aestronglyMeasurable
  obtain ⟨M, bound⟩ := kato_fibre_density_bound hβ hv hw
  have hzone := ae_restrict_mem (μ := volume) measurableSet_BZ
  have : IsFiniteMeasure (volume.restrict BZ) := ⟨by
    rw [Measure.restrict_apply_univ, volume_BZ]
    exact ENNReal.one_lt_top⟩
  apply (integrable_prod_iff hm).mpr
  refine ⟨hzone.mono fun κ hκ => (bound κ hκ (B.E κ)).1,
    (integrable_const M).mono' hm.norm.integral_prod_right' ?_⟩
  filter_upwards [hzone] with κ hκ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (bound κ hκ (B.E κ)).2

/-- For Kato potentials the average of the double sum of orbital overlaps is the
physical cell integral of `(v-w)(n_w-n_v)`. The reduced zone has unit measure and
`L.vol` converts normalized cell measure to physical volume. -/
theorem density_identity (hβ : 0 < β) (hv : Kato L v) (hw : Kato L w)
    {r d : Cell → ℝ} (B : BlochFDRep L β 0 v r) (C : BlochFDRep L β 0 w d) :
    let T := fun κ => ∑' p : ℕ × ℕ,
      overlap (hilbertBasis (B.E κ)) (hilbertBasis (C.E κ)) p.1 p.2 *
        (((B.E κ).ε p.1 - (C.E κ).ε p.2) *
          (fd β 0 ((C.E κ).ε p.2) - fd β 0 ((B.E κ).ε p.1)))
    IntegrableOn T BZ volume ∧
      (∫ κ in BZ, T κ) = L.vol * ∫ x, (v x - w x) * (d x - r x) ∂μcell := by
  intro T
  let G (p : (Fin 3 → ℝ) × Cell) := (v p.2 - w p.2) *
    (fibreDensity β 0 (C.E p.1) p.2 - fibreDensity β 0 (B.E p.1) p.2)
  have hG : Integrable G ((volume.restrict BZ).prod μcell) := by
    have iC := (kato_density_prod hβ hw hv C).sub (kato_density_prod hβ hw hw C)
    have iB := (kato_density_prod hβ hv hv B).sub (kato_density_prod hβ hv hw B)
    refine (iC.sub iB).congr (.of_forall fun p => ?_)
    simp only [G, Pi.sub_apply]
    ring
  have eq : T =ᵐ[volume.restrict BZ] fun κ => ∫ x, G (κ,x) ∂μcell := by
    filter_upwards [ae_restrict_mem measurableSet_BZ] with κ hκ
    exact (fibre_density_identity hβ hv hw hκ (B.E κ) (C.E κ)
      (B.summable κ hκ) (C.summable κ hκ)).tsum_eq
  refine ⟨hG.integral_prod_left.congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, ← integral_prod _ hG, integral_prod_symm _ hG, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [B.density, C.density, B.integrable.prod_left_ae,
    C.integrable.prod_left_ae] with x hx hy ix iy
  dsimp only [G]
  rw [integral_const_mul, integral_sub iy ix, ← hx, ← hy]
  ring

end ThermalCrystals.Uniqueness
