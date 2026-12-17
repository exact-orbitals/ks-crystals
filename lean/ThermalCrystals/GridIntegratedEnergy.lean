import ThermalCrystals.GridOrbitalSummability
import ThermalCrystals.GridFourierOccupations
import ThermalCrystals.Uniqueness.Coercivity

/-! Exact first spectral moment on a finite grid as the sum of the actual FD
operator kinetic energy and the represented physical potential energy. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Hydrodynamic
open ThermalCrystals.QuotientThermal

/-- Reading the nonnegative operator kinetic trace in the original FD eigenbasis
yields a genuine summable series of kinetic form expectations. -/
theorem fd_kinetic_form_summable {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} {β μ : ℝ}
    (E : Eigenbasis L v κ) (hs : Summable fun n => fd β μ (E.ε n))
    (hT : (Passage.fdMatrix β μ E hs).FiniteKinetic L κ) :
    Summable fun n => fd β μ (E.ε n) * (kinForm L κ (E.φ n) (E.φ n)).re := by
  apply OperatorLayerMajorization.summable_of_ofReal_tsum_lt_top
    (fun n => mul_nonneg (fd_pos _ _ _).le (kinForm_self_nonneg L κ (E.eigen n).1.1).2)
  change (∑' p : ℕ × (Fin 3 → ℤ), ENNReal.ofReal (fd β μ (E.ε p.1) * L.kin κ p.2 * ‖coeff (E.φ p.1) p.2‖^2)) < ⊤ at hT
  rw [tsum_prod'] at hT
  apply lt_of_eq_of_lt _ hT
  apply tsum_congr
  intro n
  have hrow := (FDSpectralTail.kinetic_fourier_hasSum L κ (E.eigen n).1.1).mul_left (fd β μ (E.ε n))
  simp_rw [mul_assoc]
  rw [← ENNReal.ofReal_tsum_of_nonneg _ hrow.summable,hrow.tsum_eq]
  exact fun t => mul_nonneg (fd_pos _ _ _).le (mul_nonneg (kin_nonneg _ _ _) (sq_nonneg _))

/-- The spectral first absolute moment at a fixed mesh follows from finite kinetic
form and bounded represented density, even before a common lower spectral bound. -/
theorem absolute_first_moment_of_kinetic_form {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ} {β μ : ℝ}
    (R : GridFDRep L β μ v ρ G) (hG : 0 < G) {M : ℝ} (hρ : Integrable ρ μcell)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell) (j : Fin 3 → Fin G)
    (hK : Summable fun n => weight R j n * (kinForm L (gridPoint G j) ((R.E (gridPoint G j)).φ n) ((R.E (gridPoint G j)).φ n)).re) :
    Summable fun n => weight R j n * |energy R j n| := by
  let κ := gridPoint G j
  let E := R.E κ
  let w := weight R j
  let d := orbitalMass R j
  have hVi := grid_potential_L1Series R hG hρ hM hv j
  have hs := hasSum_integral_of_summable_integral_norm hVi.1 hVi.2
  have h := hK.add hs.summable
  have hh : Summable (fun n => w n*energy R j n) := h.congr fun n => by
    have hb := (Uniqueness.form_self_re L v κ hv.1 (E.eigen n).1).2
    rw [(E.eigen n).2 _ (E.eigen n).1,E.orthonormal n n,ite_eq_left rfl,mul_one,Complex.ofReal_re] at hb
    change w n*(kinForm L κ (E.φ n) (E.φ n)).re + (∫ x, w n*(v x*d n x) ∂μcell) = w n*E.ε n
    rw [integral_const_mul, hb, mul_add]
  simpa only [w, abs_mul,abs_of_nonneg (fd_pos β μ _).le] using hh.abs

/-- Testing each actual eigenpair on itself gives the scalar energy balance without
requiring a Laplacian for the target or any uniform bound on the first moment. -/
theorem grid_spectral_kinetic_balance {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ} {β μ : ℝ}
    (R : GridFDRep L β μ v ρ G) (hG : 0 < G) {M : ℝ} (hρ : Integrable ρ μcell)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell)
    (hE : ∀ j, Summable fun n => weight R j n * |energy R j n|) :
    let ht := Passage.grid_fd_summable R hρ hG
    let γ := fun j => Passage.fdMatrix β μ (R.E (gridPoint G j)) (ht j)
    ∃ hT : ∀ j, (γ j).FiniteKinetic L (gridPoint G j),
      moment R (energy R) = ((G:ℝ)^3)⁻¹ * (∑ j, (γ j).kineticEnergy L (gridPoint G j) (hT j))
        + L.vol * ∫ x, v x*ρ x ∂μcell := by
  let ht := Passage.grid_fd_summable R hρ hG
  let γ j := Passage.fdMatrix β μ (R.E (gridPoint G j)) (ht j)
  let κ := gridPoint G
  let w := weight R
  let d := orbitalMass R
  let V (j : Fin 3 → Fin G) (n : ℕ) (x : Cell) := w j n*(v x*d j n x)
  let K j n := w j n * (kinForm L (κ j) ((R.E (κ j)).φ n) ((R.E (κ j)).φ n)).re
  have hVi j := grid_potential_L1Series R hG hρ hM hv j
  have hV j : HasSum (fun n => ∫ x, V j n x ∂μcell) (∫ x, ∑' n, V j n x ∂μcell) := hasSum_integral_of_summable_integral_norm (hVi j).1 (hVi j).2
  have hsumE j : Summable fun n => w j n * energy R j n := (hE j).of_norm_bounded fun n => by simp [w,weight, Real.norm_eq_abs,abs_of_pos (fd_pos _ _ _)]
  have he j n : w j n * energy R j n - (∫ x, V j n x ∂μcell) = K j n := by
    let E := R.E (κ j)
    have h := (Uniqueness.form_self_re L v (κ j) hv.1 (E.eigen n).1).2
    rw [(E.eigen n).2 _ (E.eigen n).1, E.orthonormal n n, ite_eq_left rfl,mul_one,Complex.ofReal_re] at h
    dsimp [K,V]; rw [integral_const_mul]
    change _ = w j n * (kinForm L (κ j) (E.φ n) (E.φ n)).re
    change E.ε n = _ + ∫ x, v x*d j n x ∂μcell at h
    change w j n*E.ε n - w j n*(∫ x, v x*d j n x ∂μcell) = _
    rw [h]; ring
  have hKs j : HasSum (K j) ((∑' n, w j n * energy R j n) - ∫ x, ∑' n, V j n x ∂μcell) :=
    ((hsumE j).hasSum.sub (hV j)).congr_fun (fun n => (he j n).symm)
  choose hFin hval using fun j => BottomLower.fdMatrix_kinetic_of_form (R.E (κ j)) (ht j) (hKs j).summable
  refine ⟨hFin,?_⟩
  have hcell : ((G:ℝ)^3)⁻¹ * (∑ j, ∫ x, ∑' n, V j n x ∂μcell) = L.vol * ∫ x, v x*ρ x ∂μcell := by
    rw [←integral_finsetSum Finset.univ (fun j _ => (hVi j).integrable), ← integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [R.density] with x hx
    have hrow j : (∑' n, V j n x) = v x * fibreDensity β μ (R.E (κ j)) x := by
      unfold fibreDensity V; rw [←tsum_mul_left]; apply tsum_congr; intro n; dsimp [w,d,weight,energy,orbitalMass,κ]; ring
    change ((G:ℝ)^3)⁻¹ * (∑ j, ∑' n, V j n x) = L.vol*(v x*ρ x)
    simp_rw [hrow]; rw [←Finset.mul_sum]
    calc
      _ = v x*(L.vol*ρ x) := by rw [hx]; ring
      _ = _ := by ring
  rw [← hcell, ← mul_add, ← Finset.sum_add_distrib]
  apply congrArg _ (Finset.sum_congr rfl ?_)
  intro j _
  have hx := (hval j).trans (hKs j).tsum_eq
  change (∑' n, w j n*energy R j n) = _ + _
  linarith only [hx]

/-- The first spectral moment and the energy balance from fixed finite kinetic
alone. This direction can precede a uniform lower bound for the bottom level. -/
theorem grid_spectral_balance_of_finite_kinetic {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ} {β μ : ℝ}
    (R : GridFDRep L β μ v ρ G) (hG : 0 < G) {M : ℝ} (hρ : Integrable ρ μcell)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell) :
    let ht := Passage.grid_fd_summable R hρ hG
    let γ := fun j => Passage.fdMatrix β μ (R.E (gridPoint G j)) (ht j)
    ∀ hT : ∀ j, (γ j).FiniteKinetic L (gridPoint G j),
      (∀ j, Summable fun n => weight R j n * |energy R j n|) ∧
      moment R (energy R) = ((G:ℝ)^3)⁻¹ * (∑ j, (γ j).kineticEnergy L (gridPoint G j) (hT j))
        + L.vol * ∫ x, v x*ρ x ∂μcell := by
  intro ht γ hT
  have hE j := absolute_first_moment_of_kinetic_form R hG hρ hM hv j
    (fd_kinetic_form_summable (R.E (gridPoint G j)) (ht j) (hT j))
  obtain ⟨_,h⟩ := grid_spectral_kinetic_balance R hG hρ hM hv hE
  exact ⟨hE,h⟩

end ThermalCrystals.Hydrodynamic
