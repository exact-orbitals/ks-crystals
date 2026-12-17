import ThermalCrystals.QuotientGridKinetic
import ThermalCrystals.GridPotentialIdentity
import ThermalCrystals.GridCoefficientSeries

/-! Absolute L¹ sums of the four terms in the normalized finite-grid density
identity. The only spectral input is the first absolute energy moment. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Hydrodynamic
open ThermalCrystals.Quotient ThermalCrystals.QuotientThermal
variable {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ} {β μ : ℝ}
local notation "J" => Fin 3 → Fin G
abbrev weight (R : GridFDRep L β μ v ρ G) (j : J) (n : ℕ) := fd β μ (energy R j n)
abbrev orbitalMass (R : GridFDRep L β μ v ρ G) (j : J) (n : ℕ) (x : Cell) := ‖(R.E (gridPoint G j)).φ n x‖^2

def L1Series (F : ℕ → Cell → ℝ) := (∀ n, Integrable (F n) μcell) ∧ Summable (fun n => ∫ x, ‖F n x‖ ∂μcell)

theorem L1Series.integrable {F : ℕ → Cell → ℝ} (h : L1Series F) : Integrable (fun x => ∑' n, F n x) μcell :=
  (mode_series F h.1 h.2).2.1

theorem L1Series.modes {F : ℕ → Cell → ℝ} (h : L1Series F) (k : Fin 3 → ℤ) : HasSum (fun n => mode (F n) k) (mode (fun x => ∑' n, F n x) k) :=
  (mode_series F h.1 h.2).2.2 k

private theorem mode_zero (f : Cell → ℝ) : mode f 0 = ((∫ x, f x ∂μcell : ℝ):ℂ) := by
  simp only [mode, coeff, neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_mul]
  exact integral_complex_ofReal

private theorem lap_zero (L : Lattice) : L.lapSymbol 0 = 0 := by
  simp [Lattice.lapSymbol, Lattice.kin, Lattice.momentum, Matrix.mulVec, dotProduct]

/-- A bounded represented density controls the whole absolute potential-energy
series from v ∈ L¹. This step is independent of all spectral or kinetic moments. -/
theorem grid_potential_L1Series (R : GridFDRep L β μ v ρ G) (hG : 0 < G) {M : ℝ}
    (hρ : Integrable ρ μcell) (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell)
    (j : J) : L1Series (fun n x => weight R j n * (v x*orbitalMass R j n x)) := by
  let E := R.E (gridPoint G j)
  let w := weight R j
  let d := orbitalMass R j
  have hw n : 0 ≤ w n := (fd_pos _ _ _).le
  have hd n : Integrable (d n) μcell := (E.memL2 n).integrable_norm_pow (by decide : 2 ≠ 0)
  have hnn n x : 0 ≤ d n x := sq_nonneg _
  let F := fibreDensity β μ E
  have hiF := Passage.grid_fibre_integrable R hρ hG j
  have hF : ∀ᵐ x ∂μcell, F x ≤ (G:ℝ)^3*L.vol*M := by
    filter_upwards [R.density,hM] with x hden hmax
    have h0 : 0 < (G:ℝ)^3 := by positivity
    have hle := Finset.single_le_sum (s := Finset.univ) (f := fun t : J => fibreDensity β μ (R.E (gridPoint G t)) x)
      (fun t _ => Uniqueness.fibre_density_nonneg _ _ _ _) (Finset.mem_univ j)
    calc
      _ ≤ _ := hle
      _ = (G:ℝ)^3*L.vol*ρ x := by rw [mul_assoc,hden, ←mul_assoc,mul_inv_cancel₀ h0.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (mul_nonneg h0.le (vol_pos L).le)
  have hiVF : Integrable (fun x => |v x| *F x) μcell := by
    apply hv.abs.mul_bdd (c := (G:ℝ)^3*L.vol*M) hiF.aestronglyMeasurable
    filter_upwards [hF] with x hx
    change ‖F x‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ F x from Uniqueness.fibre_density_nonneg E β μ x)]; exact hx
  let z n x := w n*(|v x| *d n x)
  have hzi n : Integrable (z n) μcell := ((E.eigen n).1.2).const_mul _
  have hzNN n x : 0 ≤ z n x := mul_nonneg (hw n) (mul_nonneg (abs_nonneg _) (hnn n x))
  have hze x : HasSum (fun n => z n x) (|v x| *F x) := by
    apply ((R.summable j x).hasSum.mul_left |v x|).congr_fun
    intro n; change w n*(|v x| *d n x) = |v x| *(w n*d n x); ring
  have hz : Summable (fun n => ∫ x, z n x ∂μcell) := by
    apply (hasSum_integral_of_dominated_convergence z (fun n => (hzi n).1)
      (fun n => Eventually.of_forall fun x => (Real.norm_of_nonneg (hzNN n x)).le)
      (Eventually.of_forall fun x => (hze x).summable) _ (Eventually.of_forall hze)).summable
    exact hiVF.congr (Eventually.of_forall fun x => (hze x).tsum_eq.symm)
  have hvi n : Integrable (fun x => w n*(v x*d n x)) μcell := by
    apply (hzi n).mono' ((hv.1.mul (hd n).1).const_mul _)
    filter_upwards with x
    simp [z, Real.norm_eq_abs,abs_of_nonneg (hw n),abs_of_nonneg (hnn n x)]
  have hve n : (fun x => ‖w n*(v x*d n x)‖) = z n := by
    funext x; simp [z, Real.norm_eq_abs,abs_of_nonneg (hw n),abs_of_nonneg (hnn n x)]
  exact ⟨hvi,hz.congr fun n => by change _ = ∫ x, ‖w n*(v x*d n x)‖ ∂μcell; rw [hve]⟩

/-- The individual levels, spectral energies, local potential terms and Cartesian
kinetic terms all form absolutely summable L¹ series within each grid fibre. -/
theorem grid_orbital_L1Series (R : GridFDRep L β μ v ρ G) (hG : 0 < G) {M : ℝ}
    (hρ : Integrable ρ μcell) (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell)
    (hE : ∀ j, Summable fun n => weight R j n * |energy R j n|) (j : J) :
    L1Series (fun n x => weight R j n * orbitalMass R j n x) ∧
    L1Series (fun n x => (weight R j n * energy R j n) * orbitalMass R j n x) ∧
    L1Series (fun n x => weight R j n * (v x*orbitalMass R j n x)) ∧
    ∀ a, L1Series (fun n x => weight R j n * ‖orbitalGrad R j n a x‖^2) := by
  let E := R.E (gridPoint G j)
  let w := weight R j
  let d := orbitalMass R j
  have hw n : 0 ≤ w n := (fd_pos _ _ _).le
  have hd n : Integrable (d n) μcell := (E.memL2 n).integrable_norm_pow (by decide : 2 ≠ 0)
  have hdi n : ∫ x, d n x ∂μcell = 1 := Uniqueness.eigenbasis_integral_norm_sq E n
  have hnn n x : 0 ≤ d n x := sq_nonneg _
  have hds n : ∫ x, ‖w n*d n x‖ ∂μcell = w n := by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hw n) (hnn n _)),integral_const_mul,hdi,mul_one]
  have hes n : ∫ x, ‖(w n * E.ε n)*d n x‖ ∂μcell = w n*|E.ε n| := by
    simp_rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw n),abs_of_nonneg (hnn n _),integral_const_mul,hdi,mul_one]
  let z n x := ‖w n*(v x*d n x)‖
  have hV := grid_potential_L1Series R hG hρ hM hv j
  have hz : Summable fun n => ∫ x, z n x ∂μcell := hV.2
  refine ⟨⟨fun n => (hd n).const_mul _, ?_⟩, ⟨fun n => (hd n).const_mul _, ?_⟩, hV, ?_⟩
  · exact (Passage.grid_fd_summable R hρ hG j).congr fun n => (hds n).symm
  · exact (hE j).congr fun n => (hes n).symm
  · intro a
    let b n a := ∫ x, ‖orbitalGrad R j n a x‖^2 ∂μcell
    have hb n a : 0 ≤ b n a := integral_nonneg fun _ => sq_nonneg _
    have heq n : (∫ x, v x*d n x ∂μcell) = E.ε n - (1/2:ℝ)*∑ a, b n a := by
      have h := orbital_potential_density_coeff L (E.eigen n) (grid_orbital_memLp_top R hG hM j n) 0
      change coeff _ 0 = _ at h
      have hvcast : (fun x => (v x:ℂ)*((d n x):ℂ)) = fun x => ((v x*d n x:ℝ):ℂ) := by ext x; simp
      rw [hvcast] at h
      change mode (fun x => v x*d n x) 0 = (E.ε n:ℂ)*mode (d n) 0 - (1/2:ℂ)*∑ a, mode (fun x => ‖orbitalGrad R j n a x‖^2) 0 + (1/4:ℂ)*(L.lapSymbol 0:ℂ)*mode (d n) 0 at h
      simp only [lap_zero,Complex.ofReal_zero,mul_zero,zero_mul,add_zero,mode_zero] at h
      change ((∫ x, v x*d n x ∂μcell : ℝ):ℂ) = (E.ε n:ℂ)*((∫ x, d n x ∂μcell : ℝ):ℂ) - (1/2:ℂ)*(∑ a, (b n a:ℂ)) at h
      rw [hdi n,Complex.ofReal_one,mul_one] at h
      apply Complex.ofReal_injective; push_cast; exact h
    have hle n : w n * b n a ≤ 2*(w n*|E.ε n|) + 2*(∫ x, z n x ∂μcell) := by
      have hba := Finset.single_le_sum (s := Finset.univ) (fun c _ => hb n c) (Finset.mem_univ a)
      have hi : |w n*(∫ x, v x*d n x ∂μcell)| ≤ ∫ x, z n x ∂μcell := by
        simpa only [integral_const_mul,z,Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => w n*(v x*d n x)) (μ := μcell)
      have hmul := congrArg (fun t : ℝ => w n*t) (heq n)
      nlinarith [mul_le_mul_of_nonneg_left hba (hw n),neg_abs_le (w n*(∫ x, v x*d n x ∂μcell)),mul_le_mul_of_nonneg_left (le_abs_self (E.ε n)) (hw n)]
    refine ⟨fun n => ((Lp.memLp (orbitalGrad R j n a)).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _, ?_⟩
    have hh := Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (hb n a)) hle (((hE j).mul_left 2).add (hz.mul_left 2))
    exact hh.congr fun n => by
      simp [b, Real.norm_of_nonneg (mul_nonneg (hw n) (sq_nonneg _)), integral_const_mul,w]

end ThermalCrystals.Hydrodynamic
