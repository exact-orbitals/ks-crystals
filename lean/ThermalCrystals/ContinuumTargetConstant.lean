import ThermalCrystals.Uniqueness.Recovery
import ThermalCrystals.Uniqueness.Basis
import ThermalCrystals.MeasurableEigen
import ThermalCrystals.ProbeFree

/-! The constant trial in the operator domain of every real L² fibre.
Its image has a common L² bound over the entire zone and potential ball. -/

open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Uniqueness

private theorem trial_image (v : Lp ℝ 2 μcell) {k : ℝ} (hk : 0 ≤ k) :
    ∃ g : Lp ℂ 2 μcell, ‖g‖ ≤ k + ‖v‖ ∧
      (g : Cell → ℂ) =ᵐ[μcell] fun x => (k:ℂ)+(v x:ℂ) := by
  let f : Cell → ℂ := fun x => (v x:ℂ)
  have hf : MemLp f 2 μcell := (Lp.memLp v).ofReal
  let z := hf.toLp f
  let g := Lp.const 2 μcell (k:ℂ) + z
  have hzAE : (z : Cell → ℂ) =ᵐ[μcell] f := hf.coeFn_toLp
  have hgAE : (g : Cell → ℂ) =ᵐ[μcell] fun x => (k : ℂ)+(v x:ℂ) := by
    apply (Lp.coeFn_add (Lp.const 2 μcell (k:ℂ)) z).trans
    filter_upwards [Lp.coeFn_const 2 μcell (k:ℂ),hzAE] with x h1 h2
    exact congrArg₂ (· + ·) h1 h2
  have hz : ‖z‖ = ‖v‖ := by
    rw [Lp.norm_toLp,Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
      (Lp.memLp v).ofReal.aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable
      (.of_forall fun _ => Complex.norm_real _))
  have hkN : ‖Lp.const 2 μcell (k : ℂ)‖ = k := by
    simp [Lp.norm_const 2 μcell (k:ℂ) (by norm_num),Real.norm_of_nonneg hk]
  exact ⟨g,(norm_add_le ..).trans_eq (by rw [hkN,hz]),hgAE⟩

private theorem constant_kinetic_form {L : Lattice} {κ : Fin 3 → ℝ} {v : Cell → ℝ}
    (E : Eigenbasis L v κ) (i : ℕ) (hD : FormDom v (fun _ => (1:ℂ))) :
    kinForm L κ (E.φ i) (fun _ => 1) = (L.kin κ 0:ℂ)*inner2 (E.φ i) (fun _ => 1) := by
  let oneC := fun _ : Cell => (1:ℂ)
  let k := L.kin κ 0
  have free := (isWeakEigen_zero_mFourier L κ 0).2 (E.φ i) ⟨(E.eigen i).1.1,by simp⟩
  have hfree : kinForm L κ oneC (E.φ i) = (k : ℂ)*inner2 oneC (E.φ i) := by
    simpa [oneC,k,form,UnitAddTorus.mFourier_zero] using free
  have hkin : kinForm L κ (E.φ i) oneC = (k:ℂ)*inner2 (E.φ i) oneC := by
    rw [kinForm_conj L κ hD.1 (E.eigen i).1.1,hfree,map_mul,Complex.conj_ofReal,
      ← MeasurableEigen.inner2_conj]
  exact hkin

private theorem image_inner {φ : Cell → ℂ} (hφ : MemLp φ 2 μcell)
    (v : Lp ℝ 2 μcell) (k : ℝ) (g : Lp ℂ 2 μcell)
    (hg : (g : Cell → ℂ) =ᵐ[μcell] fun x => (k:ℂ)+(v x:ℂ)) :
    inner2 φ g = (k:ℂ)*inner2 φ (fun _ => 1) +
      ∫ x, (v x:ℂ)*(conj (φ x)*(1:ℂ)) ∂μcell := by
  have hi : Integrable (fun x => conj (φ x)) μcell := hφ.star.integrable (by norm_num)
  have hmul : Integrable (fun x => conj (φ x) * (v x : ℂ)) μcell :=
    hφ.star.integrable_mul (Lp.memLp v).ofReal
  have hc : Integrable (fun x => (k:ℂ)*conj (φ x)) μcell := hi.const_mul _
  calc
    _ = ∫ x, (k:ℂ)*conj (φ x) + conj (φ x)*(v x:ℂ) ∂μcell := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      change conj (φ x)*g x = _
      rw [hx]; ring
    _ = _ := by
      rw [integral_add hc hmul,integral_const_mul]
      simp only [inner2,mul_comm (conj (φ _)),one_mul]

/-- The coefficients of the actual Hamiltonian applied to the constant trial
are εᵢ times those of the constant, with one kinetic cost bound over the zone. -/
theorem constant_graph_ball (L : Lattice) (W : ℝ) :
    ∃ A ≥ (0:ℝ), ∀ (v : Lp ℝ 2 μcell), ‖v‖ ≤ W → ∀ κ : BZ,
      ∀ E : Eigenbasis L v κ.val, ∃ g : Lp ℂ 2 μcell, ‖g‖ ≤ A ∧
      ∀ i, (hilbertBasis E).repr g i = (E.ε i : ℂ) * inner2 (E.φ i) (fun _ => 1) := by
  let K := 16 * Real.pi^2 * (∑ j : Fin 3, ∑ i : Fin 3, |L.A⁻¹ i j|^2)
  refine ⟨K+|W|,by dsimp [K]; positivity,fun v hv κ E => ?_⟩
  let k := L.kin κ.val 0
  have hk : 0 ≤ k := by dsimp [k,Lattice.kin]; positivity
  have hk' : k ≤ K := by simpa [K,k] using kin_le_weight_of_mem_BZ L κ.property 0
  obtain ⟨g,hg,hrep⟩ := trial_image v hk
  refine ⟨g,hg.trans (add_le_add hk' (hv.trans (le_abs_self W))),fun i => ?_⟩
  let oneC := fun _ : Cell => (1:ℂ)
  have hD : FormDom (v:Cell→ℝ) oneC := formDom_one_of_integrable ((Lp.memLp v).integrable (by norm_num))
  have he := (E.eigen i).2 oneC hD
  change kinForm L κ.val (E.φ i) oneC + _ = _ at he
  rw [constant_kinetic_form E i hD] at he
  rw [HilbertBasis.repr_apply_apply,hilbertBasis_apply,eigenvector_inner]
  exact (image_inner (E.memL2 i) v k g hrep).trans he

end ThermalCrystals.ContinuumTarget
