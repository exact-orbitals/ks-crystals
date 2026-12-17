import ThermalCrystals.Uniqueness.CellLower
import ThermalCrystals.Uniqueness.Cutoff
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness
open ThermalCrystals.Inputs

/-- Transfer of the cited Euclidean infinitesimal form estimate to smooth
periodic vectors with their actual physical derivatives. Every cutoff and cell
normalization is proved above; no periodic form bound is an input. -/
theorem kato_periodic_smooth_form_bound (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) (hvm : Measurable v) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (f : Cell → ℂ) (g : Fin 3 → Cell → ℂ),
      Measurable f → MemLp f 2 μcell → (∀ j, Measurable (g j)) → (∀ j, MemLp (g j) 2 μcell) →
      ContDiff ℝ ∞ (L.lift f) →
      (∀ x j, fderiv ℝ (L.lift f) x (EuclideanSpace.single j 1) = L.lift (g j) x) →
      Integrable (fun θ => |v θ| * ‖f θ‖ ^ 2) μcell ∧
        (∫ θ, |v θ| * ‖f θ‖ ^ 2 ∂μcell) ≤
          ε * ((1/2 : ℝ) * (∑ j : Fin 3, (∫ θ, ‖g j θ‖ ^ 2 ∂μcell))) +
            C * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
  obtain ⟨χ,B,hχ,hc,hB0,hχb,hχone⟩ := exists_physical_cell_cutoff L
  obtain ⟨s,hcover⟩ := compact_subset_cells L hc
  let N : ℝ := s.card
  have hN : 0 ≤ N := Nat.cast_nonneg _
  intro ε hε
  let t := ε / (2*N+1)
  have ht : 0 < t := div_pos hε (by positivity)
  have htε : t * (2*N) ≤ ε := by
    have hh : t * (2*N+1) = ε := div_mul_cancel₀ _ (by positivity : 2*N+1 ≠ 0)
    exact (mul_le_mul_of_nonneg_left (by linarith : 2*N ≤ 2*N+1) ht.le).trans_eq hh
  obtain ⟨C,hC,hcore⟩ := kato_lift_core_form_bound L hInput hv t ht
  let Ccell := (3*t*B^2+C)*N
  have hCcell : 0 ≤ Ccell := by dsimp [Ccell]; positivity
  refine ⟨Ccell,hCcell,fun f g hfm hf hgm hg hφ hd => ?_⟩
  let ψ : Phys → ℂ := fun x => χ x • L.lift f x
  have hψ : ContDiff ℝ ∞ ψ := hχ.smul hφ
  have hψc : HasCompactSupport ψ := hc.smul_right
  obtain ⟨hH,hpot⟩ := hcore ψ hψ hψc
  have hcell := cell_integral_le_global L (hvm.abs.mul (hfm.norm.pow_const 2))
    (fun θ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) hH
    (fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun x hx => by
      change |L.lift v x| * ‖L.lift f x‖ ^ 2 = |L.lift v x| * ‖χ x • L.lift f x‖ ^ 2
      rw [hχone x hx]
      simp)
  have hm := (cutoff_mass_le L hχ hc (fun x => ⟨(hχb x).1,(hχb x).2.1⟩)
    s hcover hfm hf hφ).2
  have he := (cutoff_half_gradient_le L hχ hc (fun x => ⟨(hχb x).1,(hχb x).2.1⟩)
    hB0 (fun x => (hχb x).2.2) s hcover hfm hf hgm hg hφ hd).2
  let M := ∫ θ, ‖f θ‖ ^ 2 ∂μcell
  let E := (1/2 : ℝ) * (∑ j : Fin 3, (∫ θ, ‖g j θ‖ ^ 2 ∂μcell))
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hphys : L.vol * (∫ θ, |v θ| * ‖f θ‖ ^ 2 ∂μcell) ≤ L.vol * (ε * E + Ccell*M) := by
    calc
      _ ≤ ∫ x, |L.lift v x| * ‖ψ x‖ ^ 2 := hcell.2
      _ ≤ _ := hpot
      _ ≤ t * (2 * (N*L.vol) * E + 3*B^2*(N*L.vol)*M) + C*((N*L.vol)*M) :=
        add_le_add (mul_le_mul_of_nonneg_left he ht.le) (mul_le_mul_of_nonneg_left hm hC)
      _ = L.vol * ((t*(2*N))*E+Ccell*M) := by dsimp [Ccell]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right htε hE) le_rfl) (abs_nonneg _)
  exact ⟨hcell.1, le_of_mul_le_mul_left hphys (abs_pos.mpr L.det_ne_zero)⟩
end ThermalCrystals.Uniqueness
