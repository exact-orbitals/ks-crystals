module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights

/-! The Coulomb energy of each interacting eigenstate. -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Interacting

/-- The Coulomb potential is integrable against `|ψⱼ|²`, and its expectation is the eigenvalue
minus the kinetic energy. -/
theorem GibbsCell.level_coulomb_energy {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (j : ℕ) :
    let S := Λ.supercell l hl
    let μ := fermionConfigMeasure S (M.q*l^3)
    let V := coulomb M l hl B.green
    Integrable (fun x => V x * ‖B.ψ j x‖^2) μ ∧
      (∫ x, V x * ‖B.ψ j x‖^2 ∂μ) =
        B.levels.energy j - (sectorKin S (B.ψ j) (B.ψ j)).re := by
  intro S μ V
  let u := B.ψ j
  let T := sectorKinOp S u (B.graph j)
  let E := B.levels.energy j
  let d (x : SectorConfig (M.q*l^3)) := (inner ℂ (u x) (u x)).re
  let t (x : SectorConfig (M.q*l^3)) := (inner ℂ (u x) (T x)).re
  have hd : Integrable d μ := (L2.integrable_inner (𝕜 := ℂ) u u).re
  have ht : Integrable t μ := (L2.integrable_inner (𝕜 := ℂ) u T).re
  have eqn : (fun x => V x * ‖u x‖^2) =ᵐ[μ] fun x => E*d x-t x := by
    filter_upwards [B.eigen j] with x hx
    change T x + (V x : ℂ)*u x = (E : ℂ)*u x at hx
    have h := congrArg (fun z => (inner ℂ (u x) z).re) hx
    change _ = E * (inner ℂ (u x) (u x)).re - (inner ℂ (u x) (T x)).re
    change (inner ℂ (u x) (T x + (V x : ℂ) • u x)).re =
      (inner ℂ (u x) ((E : ℂ) • u x)).re at h
    have sq : (inner ℂ (u x) (u x)).re = ‖u x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u x)
    simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, sq] at h ⊢
    linarith
  have one : (∫ x, d x ∂μ) = 1 := by
    calc
      _ = (inner ℂ u u).re := integral_re (L2.integrable_inner (𝕜 := ℂ) u u)
      _ = ‖u‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
      _ = 1 := by simp [u, B.ortho.norm_eq_one j]
  have kin : (∫ x, t x ∂μ) = (sectorKin S u u).re := by
    calc
      _ = (inner ℂ u T).re := integral_re (L2.integrable_inner (𝕜 := ℂ) u T)
      _ = _ := congrArg Complex.re (sectorKin_eq_inner_kinOp S u u (B.graph j).memH1 (B.graph j)).symm
  refine ⟨((hd.const_mul E).sub ht).congr eqn.symm, ?_⟩
  rw [integral_congr_ae eqn, integral_sub (hd.const_mul E) ht, integral_const_mul, one,
    mul_one, kin]

end ThermalCrystals.Interacting
