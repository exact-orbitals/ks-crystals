import ThermalCrystals.ContinuumTargetSpectralEigenEstimate
import ThermalCrystals.QuotientCovGradient
import ThermalCrystals.ContinuumTargetSpectralLaplacian
import ThermalCrystals.InverseCompactProducts

/-! Continuum physical-gradient Fourier graph estimates across an entire
ball of real local potentials, with arbitrary Brillouin-zone momentum. -/
noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.KineticRemainder
open Passage ThermalCrystals.Quotient

/-- Each physical covariant derivative loses precisely one order from the
kinetic graph norm on the Brillouin zone. The lattice constant is common to
all three coordinates, momenta and Fourier cutoffs. -/
theorem covGrad_h1_from_graph (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {f : Cell → ℂ} (hf : MemH1 f) (i : Fin 3)
    (hgraph : Summable fun n => (1+2*L.kin κ n)^2 * ‖coeff f n‖^2) :
    MemH1 (covGrad L κ hf i) ∧ fourierEnergy (covGrad L κ hf i) ≤
      (7 + (kinCoercConst L)⁻¹) * ∑' n, (1+2*L.kin κ n)^2 * ‖coeff f n‖^2 := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have h := hgraph.mul_left (7+c⁻¹)
  let w (n : Fin 3 → ℤ) := 1+∑ j, ((n j : ℝ))^2
  have hd (n : Fin 3 → ℤ) : w n * ‖coeff (covGrad L κ hf i) n‖^2 ≤
      (7+c⁻¹) * ((1+2*L.kin κ n)^2 * ‖coeff f n‖^2) := by
    let k := L.kin κ n
    have hk : 0 ≤ k := kin_nonneg L κ n
    have h0 : c*(w n-7) ≤ k := by
      dsimp [c,w,k]
      linarith [kin_ge_of_mem_BZ L hκ n]
    have hw : w n ≤ (7+c⁻¹)*(1+2*k) := by
      have h1 : w n-7 ≤ k/c := (le_div_iff₀ hc).mpr (by linarith)
      rw [div_eq_mul_inv] at h1
      nlinarith [mul_nonneg hk (inv_nonneg.mpr hc.le), inv_nonneg.mpr hc.le]
    have hp : (L.momentum κ n i)^2 ≤ 1+2*k := by
      have hh := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (L.momentum κ n j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      dsimp [k,Lattice.kin]
      linarith
    have hw' := mul_le_mul hw hp (sq_nonneg _) (by positivity)
    rw [coeff_covGrad]
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    change w n * (_ * _) ≤ (7+c⁻¹) * ((1+2*k)^2 * _)
    nlinarith only [mul_le_mul_of_nonneg_right hw' (sq_nonneg ‖coeff f n‖)]
  have hsum := Summable.of_nonneg_of_le (fun n => show 0 ≤ w n * ‖coeff (covGrad L κ hf i) n‖^2 by
    dsimp [w]; positivity) hd h
  refine ⟨⟨Lp.memLp _,hsum⟩,?_⟩
  simpa only [fourierEnergy,tsum_mul_left] using hsum.tsum_le_tsum hd h

end ThermalCrystals.KineticRemainder
namespace ThermalCrystals.PhysicalResponse
open Interior ForwardRegularity KineticRemainder Passage ThermalCrystals.Quotient
local notation "V" => Lp ℝ 2 μcell
local notation "H" => Lp ℂ 2 μcell

private theorem coeff_mass {u : Cell → ℂ} (hu : MemLp u 2 μcell) :
    HasSum (fun n => ‖coeff u n‖^2) (‖cellToLp hu‖^2) := by
  convert parseval hu using 1
  rw [← Uniqueness.inner2_self_re hu, ← Uniqueness.raw_inner_toLp hu hu, inner_self_eq_norm_sq_to_K]
  simp [cellToLp, ← Complex.ofReal_pow]

/-- A single polynomial bound for the actual Fourier H¹ energy of each physical
covariant gradient, uniform over every normalized orbital and Brillouin-zone node. -/
theorem gradient_energy_ball (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ D ≥ (0:ℝ), ∀ (w : V), ‖w‖ ≤ W → ∀ κ : BZ, ∀ E : Eigenbasis L w κ.val, ∀ n a,
      let f := covGrad L κ.val (E.eigen n).1.1 a
      MemH1 f ∧ fourierEnergy f ≤ D*(1+|E.ε n|)^2 := by
  obtain ⟨K,hK,hφ⟩ := weak_eigen_ball_bound L hW
  let D := 7+(kinCoercConst L)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity [kinCoercConst_pos L]
  let B := 3+2*K*W
  refine ⟨D*B^2,mul_nonneg hD (sq_nonneg _),?_⟩
  intro w hw κ E n a
  have he := E.eigen n
  have hu : ‖cellToLp he.1.1.1‖ = 1 := by
    simpa only [Uniqueness.hilbertBasis_apply,Uniqueness.eigenvector,cellToLp] using
      (Uniqueness.hilbertBasis E).orthonormal.norm_eq_one n
  have hsup := hφ (Lp.memLp w) (show lpNorm (w:Cell→ℝ) 2 μcell ≤ W from hw) κ he
  rw [hu,mul_one] at hsup
  obtain ⟨F,hF,hN⟩ := orbital_laplacian he (Lp.memLp w) hsup
  rw [hu,mul_one,Lp.toLp_coeFn] at hN
  let f := cellToLp he.1.1.1
  let Z := f + F
  have hZ (m) : coeff Z m = (((1+2*L.kin κ.val m):ℝ):ℂ) * coeff (E.φ n) m := by
    rw [show coeff Z m = _ from coeff_congr_ae (Lp.coeFn_add f F) m,
      coeff_add (Lp.memLp _) (Lp.memLp _),hF,
      show coeff f m = _ from coeff_congr_ae he.1.1.1.coeFn_toLp m]
    push_cast
    ring
  have hseries := coeff_mass (Lp.memLp Z)
  rw [show cellToLp (Lp.memLp Z) = Z from Lp.toLp_coeFn ..] at hseries
  have hg : HasSum (fun m => (1+2*L.kin κ.val m)^2 * ‖coeff (E.φ n) m‖^2) (‖Z‖^2) := by
    apply hseries.congr_fun
    intro m
    rw [hZ,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have hgrad := covGrad_h1_from_graph L κ.property he.1.1 a hg.summable
  rw [hg.tsum_eq] at hgrad
  have hZnorm : ‖Z‖ ≤ B*(1+|E.ε n|) := by
    have hb := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ K*(1+|E.ε n|))
    have hz := norm_add_le f F
    change ‖f‖ = 1 at hu
    change ‖f+F‖ ≤ _
    dsimp [B]
    nlinarith only [hN,hb,hz,hu,abs_nonneg (E.ε n)]
  refine ⟨hgrad.1, hgrad.2.trans ?_⟩
  change D*‖Z‖^2 ≤ _
  calc
    _ ≤ D*(B*(1+|E.ε n|))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hZnorm 2) hD
    _ = _ := by ring

end ThermalCrystals.PhysicalResponse
