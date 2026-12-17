import ThermalCrystals.GridOrbitalSummability
import ThermalCrystals.QuotientGridEnergy

/-! The finite-grid potential–density identity for the chosen potential, density
and chemical ensemble, as a pointwise a.e. identity of integrable fields. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Hydrodynamic
open ThermalCrystals.Quotient ThermalCrystals.QuotientThermal
variable {L : Lattice} {v ρ : Cell → ℝ} {G : ℕ} {β μ : ℝ}
local notation "J" => Fin 3 → Fin G

private theorem mode_sum {ι : Type*} (s : Finset ι) (f : ι → Cell → ℝ)
    (hi : ∀ a ∈ s, Integrable (f a) μcell) (k : Fin 3 → ℤ) :
    mode (fun x => ∑ a ∈ s, f a x) k = ∑ a ∈ s, mode (f a) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mode,coeff]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [mode_add (hi a (Finset.mem_insert_self ..)) (integrable_finsetSum s (fun q hq => hi q (Finset.mem_insert_of_mem hq))),
      ih (fun q hq => hi q (Finset.mem_insert_of_mem hq))]

private def avg {G : ℕ} (f : (Fin 3 → Fin G) → Cell → ℝ) (x : Cell) := ((G:ℝ)^3)⁻¹ * ∑ j, f j x

private theorem mode_avg (f : J → Cell → ℝ) (h : ∀ j, Integrable (f j) μcell) (k : Fin 3 → ℤ) :
    mode (avg f) k = (((G:ℝ)^3)⁻¹:ℂ) * ∑ j, mode (f j) k := by
  unfold avg; rw [mode_smul,mode_sum Finset.univ f (fun j _ => h j)]; push_cast; rfl

/-- The physical density identity on an individual grid. Only the absolute first
energy moment is required. The kinetic field is forced to be integrable by the
weak orbital equations and the representability of the bounded density. -/
theorem grid_density_potential_identity (R : GridFDRep L β μ v ρ G) (hG : 0 < G)
    {M : ℝ} (hρ : Integrable ρ μcell) (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell)
    (hE : ∀ j, Summable fun n => weight R j n * |energy R j n|)
    {lap : Cell → ℝ} (hlap : IsLaplacian L ρ lap) :
    Integrable (energyDensity R) μcell ∧ Integrable (kineticDensity R) μcell ∧
    (∀ᵐ x ∂μcell, (L.vol*ρ x)*v x = energyDensity R x - kineticDensity R x + (L.vol/4)*lap x) := by
  let w := weight R
  let d := orbitalMass R
  let V j x := ∑' n, w j n*(v x*d j n x)
  let D j x := ∑' n, w j n*d j n x
  let E j x := ∑' n, (w j n*energy R j n)*d j n x
  let T a j x := ∑' n, w j n*‖orbitalGrad R j n a x‖^2
  have h j := grid_orbital_L1Series R hG hρ hM hv hE j
  have hVi j : Integrable (V j) μcell := (h j).2.2.1.integrable
  have hDi j : Integrable (D j) μcell := (h j).1.integrable
  have hEi j : Integrable (E j) μcell := (h j).2.1.integrable
  have hTi a j : Integrable (T a j) μcell := ((h j).2.2.2 a).integrable
  have hfib j k : mode (V j) k = mode (E j) k - (1/2:ℂ)*(∑ a, mode (T a j) k) +
      ((1/4:ℂ)*(L.lapSymbol k:ℂ))*mode (D j) k := by
    have hs := ((h j).2.1.modes k).sub ((hasSum_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) => ((h j).2.2.2 a).modes k).mul_left (1/2:ℂ))
    have hs' := hs.add (((h j).1.modes k).mul_left ((1/4:ℂ)*(L.lapSymbol k:ℂ)))
    apply ((h j).2.2.1.modes k).unique (hs'.congr_fun ?_)
    intro n
    have he := orbital_potential_density_coeff L ((R.E (gridPoint G j)).eigen n)
      (grid_orbital_memLp_top R hG hM j n) k
    have hvcast : (fun x => (v x:ℂ)*((d j n x):ℂ)) = fun x => ((v x*d j n x:ℝ):ℂ) := by ext x; simp
    rw [hvcast] at he
    simp only [mode_smul,Complex.ofReal_mul]
    change (w j n:ℂ)*mode (fun x => v x*d j n x) k = _
    change mode (fun x => v x*d j n x) k = (energy R j n:ℂ)*mode (d j n) k - _ + _ at he
    rw [he]
    simp only [← Finset.mul_sum, w, d, mode, orbitalGrad, weight, energy, orbitalMass]
    ring
  have avgInt (f : J → Cell → ℝ) (hi : ∀ j, Integrable (f j) μcell) : Integrable (avg f) μcell :=
    (integrable_finsetSum Finset.univ (fun j _ => hi j)).const_mul _
  have hDen : avg D =ᵐ[μcell] fun x => L.vol*ρ x := R.density.mono fun _ h => h.symm
  have hPot : avg V =ᵐ[μcell] fun x => (L.vol*ρ x)*v x := by
    filter_upwards [hDen] with x hx
    rw [←hx]
    unfold avg
    have hh j : V j x = v x*D j x := by
      dsimp [V,D]; rw [←tsum_mul_left]; exact tsum_congr fun n => by ring
    simp_rw [hh]; rw [←Finset.mul_sum]; ring
  have hTau : kineticDensity R = fun x => (1/2:ℝ)*∑ a, avg (T a) x := by
    funext x; unfold kineticDensity kineticComponent avg moment; rw [Finset.mul_sum]
  have hEint : Integrable (energyDensity R) μcell := avgInt E hEi
  have hTsum : Integrable (fun x => ∑ a, avg (T a) x) μcell := integrable_finsetSum Finset.univ fun a _ => avgInt (T a) (hTi a)
  have hTint : Integrable (kineticDensity R) μcell := hTau ▸ hTsum.const_mul (1/2:ℝ)
  refine ⟨hEint,hTint,eq_ae_of_mode ((avgInt V hVi).congr hPot) ((hEint.sub hTint).add (hlap.2.1.const_mul _)) ?_⟩
  intro k
  have hN : (((G:ℝ)^3)⁻¹:ℂ)*(∑ j, mode (D j) k) = (L.vol:ℂ)*mode ρ k := by
    rw [←mode_avg D hDi,mode_congr hDen,mode_smul]
  have hL := hlap.2.2 k
  change mode lap k = _ * mode ρ k at hL
  have hS := congrArg (fun z : ℂ => (((G:ℝ)^3)⁻¹:ℂ)*z) (Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hfib j k))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hS
  rw [Finset.sum_comm (f := fun j a => mode (T a j) k)] at hS
  rw [←mode_congr hPot,mode_avg V hVi, mode_add (f := fun x => energyDensity R x - kineticDensity R x) (h := fun x => (L.vol/4)*lap x) (hEint.sub hTint) (hlap.2.1.const_mul _) k, mode_smul]
  have hsub : mode (fun x => energyDensity R x - kineticDensity R x) k = mode (energyDensity R) k - mode (kineticDensity R) k := by
    have ha := mode_add (f := energyDensity R) (h := fun x => (-1)*kineticDensity R x) hEint (hTint.const_mul (-1)) k
    rw [mode_smul] at ha
    simpa only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,sub_eq_add_neg] using ha
  rw [hsub,show energyDensity R = avg E by rfl,mode_avg E hEi,hTau,mode_smul,mode_sum Finset.univ _ (fun a _ => avgInt (T a) (hTi a))]
  simp_rw [mode_avg _ (hTi _)]
  rw [←Finset.mul_sum,hL]
  push_cast
  linear_combination hS + ((1/4:ℂ)*(L.lapSymbol k:ℂ))*hN

/-- The signed kinetic/energy correction for the very same grid witness and the
same distributional Laplacian used to split the physical potential. -/
theorem grid_potential_residual (R : GridFDRep L β μ v ρ G) (hG : 0 < G)
    {m M : ℝ} (hm : 0 < m) (hρ : Integrable ρ μcell) (hf : ∀ᵐ x ∂μcell, m ≤ ρ x)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hv : Integrable v μcell)
    (hE : ∀ j, Summable fun n => weight R j n * |energy R j n|)
    {lap : Cell → ℝ} (hlap : IsLaplacian L ρ lap) :
    (fun x => v x - lap x/(4*ρ x)) =ᵐ[μcell]
      fun x => (energyDensity R x - kineticDensity R x)/(L.vol*ρ x) := by
  filter_upwards [(grid_density_potential_identity R hG hρ hM hv hE hlap).2.2,hf] with x hx hρx
  have hv0 := (vol_pos L).ne'
  have hρ0 := (hm.trans_le hρx).ne'
  field_simp; linarith only [hx]

/-- The centered chemical-potential ensemble obtains the spectral input of the
identity directly from the FD occupation q-moment and a lower spectral floor. -/
theorem absolute_first_moment_of_occupation (R : GridFDRep L β 0 v ρ G) {q B : ℝ}
    (hβ : 0 < β) (hq : q < 1) (hB : 0 ≤ B) (hfloor : ∀ j n, -B ≤ energy R j n)
    (hs : ∀ j, Summable fun n => (weight R j n)^q) (j : J) :
    Summable fun n => weight R j n * |energy R j n| := by
  obtain ⟨_,_,h⟩ := shifted_moment_of_grid_occupation hβ hq hB 1
  have h' := (h R (u := 0) (by simpa using hB) hfloor hs le_rfl).1 j
  simp only [sub_zero,pow_one] at h'
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (fd_pos _ _ _).le (abs_nonneg _))
    (fun n => mul_le_mul_of_nonneg_left (by linarith : |energy R j n| ≤ 1+|energy R j n|) (fd_pos _ _ _).le) h'

end ThermalCrystals.Hydrodynamic
