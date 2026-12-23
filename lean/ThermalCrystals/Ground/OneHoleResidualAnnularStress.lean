module

public import ThermalCrystals.Ground.OneHoleResidualAnnularPolar
public import ThermalCrystals.Ground.OneHoleJetRowEquation

/-! The weak equation gives the adjoint annular test with the singular scalar term represented as a
difference of tested columns. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Laplacian

namespace ThermalCrystals.Ground.AnnularResidual

open CuspRadialTests Interacting SmoothMultiplier Transport

private theorem apply_mask {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (F U : Phys → H)
    (φ ψ d : Phys → ℝ)
    (h : ∀ᵐ x, ψ x = 1 / 2 * Δ φ x + d x * φ x)
    (hp : Integrable (fun x => ψ x • B (F x)) volume)
    (hu : Integrable (fun x => φ x • U x) volume)
    (hd : Integrable (fun x => Δ φ x • F x) volume)
    (he : (1/2 : ℝ) • (∫ x, Δ φ x • F x) = ∫ x, φ x • U x) :
    Integrable (fun x => φ x • (B (U x) + (d x : ℂ) • B (F x))) volume ∧
      (∫ x, ψ x • B (F x)) = ∫ x, φ x • (B (U x) + (d x : ℂ) • B (F x)) := by
  have eq : (fun x => φ x • (B (U x) + (d x : ℂ) • B (F x))) =ᵐ[volume]
      fun x => ψ x • B (F x) + B (φ x • U x) - (1/2 : ℝ) • B (Δ φ x • F x) := by
    filter_upwards [h] with x hx
    have cast : (d x : ℂ) • B (F x) = d x • B (F x) :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) (d x) (B (F x))).symm
    have mul : φ x • (d x • B (F x)) = (d x * φ x) • B (F x) := by
      rw [smul_smul (φ x) (d x), mul_comm (φ x) (d x)]
    simp only [hx, B.map_smul_of_tower, cast, smul_add, add_smul, mul,
      smul_smul (1/2 : ℝ) (Δ φ x)]
    abel
  have iu : Integrable (fun x => B (φ x • U x)) volume := B.integrable_comp hu
  have idl : Integrable (fun x => B (Δ φ x • F x)) volume := B.integrable_comp hd
  refine ⟨((hp.add iu).sub (idl.smul (1/2 : ℝ))).congr eq.symm, ?_⟩
  have hU := B.integral_comp_comm hu
  have hD := B.integral_comp_comm hd
  have cancel : (1/2 : ℝ) • (∫ x, B (Δ φ x • F x)) = ∫ x, B (φ x • U x) :=
    (congrArg ((1/2 : ℝ) • ·) hD).trans
      ((B.map_smul_of_tower (1/2 : ℝ) (∫ x, Δ φ x • F x)).symm.trans
        ((congrArg B he).trans hU.symm))
  refine ((integral_congr_ae eq).trans ?_).symm
  calc
    _ = (∫ x, ψ x • B (F x) + B (φ x • U x)) -
        ∫ x, (1/2 : ℝ) • B (Δ φ x • F x) :=
      integral_sub (hp.add iu) (idl.smul (1/2 : ℝ))
    _ = ∫ x, ψ x • B (F x) := by
      rw [integral_add hp iu, integral_smul, cancel, add_sub_cancel_right]

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem stress_identity (c : Phys) {R : ℝ} {bc : Fin 3 → ℝ}
    (chart : ball c R ⊆ hardyChartRegion S bc) {φ : Phys → ℝ}
    (smooth : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ) (supp : tsupport φ ⊆ ball 0 R) :
    Integrable (fun x => φ x • E.stressColumn (reducePosition S (c+x))) volume ∧
    Integrable (fun x => Δ φ x • E.chartColumn c x) volume ∧
    (1/2 : ℝ) • (∫ x, Δ φ x • E.chartColumn c x) =
      ∫ x, φ x • E.stressColumn (reducePosition S (c+x)) := by
  let φc : Phys → ℂ := fun x => (φ x : ℂ)
  have ht : ColumnChart.IsTest φc :=
    ⟨Complex.ofRealCLM.contDiff.comp smooth, cp.comp_left Complex.ofReal_zero⟩
  have hsup : tsupport φc ⊆ ball 0 R := (tsupport_comp_subset Complex.ofReal_zero φ).trans supp
  obtain ⟨iS, eq⟩ := chart_weak_equation E c R bc chart φc ht hsup
  have hlap : ∀ x, Δ φc x = ((Δ φ x : ℝ) : ℂ) := fun x =>
    (smooth.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  obtain ⟨hΔcont, hΔc, -⟩ := laplacian_complex_test ht.1 ht.2
  have iΔ := integrable_test_smul_chartColumn E c hΔcont hΔc
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num] at eq
  simp only [hlap, Complex.coe_smul] at eq iΔ
  simp only [φc, Complex.coe_smul] at eq iS
  refine ⟨iS, iΔ, ?_⟩
  have eq' : (∫ x : Phys, Δ φ x • E.chartColumn c x) =
      (2 : ℝ) • ∫ x : Phys, φ x • E.stressColumn (reducePosition S (c+x)) := eq
  rw [eq', smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul]

/-- The masked stress column with the restored Coulomb pole and constant shift. -/
def forcing (c : Phys) (Z δ N : ℝ) (x : Phys) : ColumnSpace S n :=
  let B := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  B (E.stressColumn (reducePosition S (c+x))) +
    ((Z / ‖x‖ + N : ℝ) : ℂ) • B (E.chartColumn c x)

theorem stress_test (c : Phys) (Z δ N : ℝ) (k : ℕ) (a : Fin (2*k+1))
    {R : ℝ} (hR : 0 < R) {bc : Fin 3 → ℝ} (chart : ball c R ⊆ hardyChartRegion S bc)
    {f : ℝ → ℝ} (hf : IsRadialTest R f) :
    let B := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
    let κ := twoHoleKappa Z k
    let g := adjointRad k κ (κ^2 / 2 + N) f
    Integrable (fun x => test k a Z f x • forcing E c Z δ N x) volume ∧
      (∫ x, test k a Z g x • B (E.chartColumn c x)) =
        ∫ x, test k a Z f x • forcing E c Z δ N x := by
  intro B κ g
  obtain ⟨sm, cp, supp, -⟩ := annularTest_isRadialTest k a Z hf
  obtain ⟨hu, hd, he⟩ := stress_identity E c chart sm cp supp
  have hp := (polar_chart E c Z δ k a hR (isRadialTest_adjointRad k κ (κ^2/2+N) hf)).1
  exact apply_mask B (E.chartColumn c) (fun x => E.stressColumn (reducePosition S (c+x)))
    (test k a Z f) (test k a Z g) (fun x => Z / ‖x‖ + N)
    ((volume.ae_ne (0 : Phys)).mono fun x hx => adjoint_test k a Z N hf hx) hp hu hd he

end ThermalCrystals.Ground.AnnularResidual
