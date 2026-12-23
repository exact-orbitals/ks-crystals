module

public import ThermalCrystals.CriticalCellSobolev
public import ThermalCrystals.PrescribedDensityKineticSeries
public import ThermalCrystals.PrescribedDensitySpectralKineticIdentity

/-! The kinetic energy density of a fibre is bounded in `L³`, uniformly over the zone and a ball
of `L²` potentials. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit ForwardRegularity ThermalCrystals.Quotient
local notation "V" => Lp ℝ 2 μcell

/-- At fixed `β` and `μ` the kinetic energy densities of all fibres of all potentials with `‖v‖₂ ≤
W` lie in one ball of `L³`. -/
theorem kineticFibre_cubic_ball (L : Lattice) {β W : ℝ} (hβ : 0 < β) (μ : ℝ) (hW : 0 ≤ W) :
    ∃ K : ℝ, ∀ (v : V), ‖v‖ ≤ W → ∀ k : BZ, ∀ E : Eigenbasis L v k.val,
      eLpNorm (kineticFibre E β μ : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal K := by
  obtain ⟨C,hC,emb⟩ := fourier_h1_lpNorm_six
  obtain ⟨D,hD,graph⟩ := Response.gradient_energy_ball L hW
  obtain ⟨M,moment⟩ := fd_polynomial_moment_ball L hβ μ hW 2
  let B := C^2*D
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) hD
  refine ⟨(1/2:ℝ)*(3*(B*M)),fun v hv k E => ?_⟩
  let G i a := (covGrad L k.val (E.eigen i).1.1 a : Cell → ℂ)
  let w i := fd β μ (E.ε i)
  let q i := (1+|E.ε i|)^2
  let A (a : Fin 3) (x : Cell) := ∑' i, w i*‖G i a x‖^2
  have hw i : 0 ≤ w i := (fd_pos ..).le
  have weight : Summable (fun i => w i*q i) := fd_polynomial_moment hβ μ (Lp.memLp v) k.property E 2
  have component (a : Fin 3) : MemLp (A a) 3 μcell ∧ lpNorm (A a) 3 μcell ≤ B*M := by
    have g i := graph v hv k E i a
    have e i := emb (G i a) (g i).1
    have b i : lpNorm (G i a) 6 μcell ^ 2 ≤ B*q i := by
      have he : 0 ≤ fourierEnergy (G i a) := tsum_nonneg fun _ => by positivity
      have z := pow_le_pow_left₀ lpNorm_nonneg (e i).2 2
      change _ ≤ (C*Real.sqrt (fourierEnergy (G i a)))^2 at z
      rw [mul_pow,Real.sq_sqrt he] at z
      exact z.trans ((mul_le_mul_of_nonneg_left (g i).2 (sq_nonneg C)).trans_eq (by dsimp only [B,q]; ring))
    have maj i : w i*(lpNorm (G i a) 6 μcell)^2 ≤ B*(w i*q i) :=
      (mul_le_mul_of_nonneg_left (b i) (hw i)).trans_eq (by ring)
    have s := Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) maj (weight.mul_left B)
    obtain ⟨hA,nh⟩ := cubic_kinetic_series hw (fun i => (e i).1) s
    refine ⟨hA,nh.trans ?_⟩
    exact ((s.tsum_le_tsum maj (weight.mul_left B)).trans_eq (tsum_mul_left (a:=B))).trans
      (mul_le_mul_of_nonneg_left (moment v (Lp.memLp v) hv k E) hB)
  have hs : MemLp (∑ a : Fin 3, A a) 3 μcell := memLp_finsetSum' Finset.univ (fun a _ => (component a).1)
  have rep : (kineticFibre E β μ : Cell → ℝ) =ᵐ[μcell] (1/2:ℝ) • ∑ a : Fin 3, A a := by
    filter_upwards [kineticFibre_ae (μ:=μ) hβ E] with x hx
    simpa only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,A,G,w] using hx
  rw [eLpNorm_congr_ae rep,← ofReal_lpNorm (hs.const_smul _),lpNorm_const_smul,coe_nnNorm,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (lpNorm_sum_le (fun a _ => (component a).1) (by norm_num)).trans
    ((Finset.sum_le_sum fun a _ => (component a).2).trans_eq (by simp))

end ThermalCrystals.PrescribedDensity
