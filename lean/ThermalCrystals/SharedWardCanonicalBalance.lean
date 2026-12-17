import ThermalCrystals.SharedWardGibbsStressSum

/-! Signed Fourier Ward balance of the full canonical Gibbs mixture on each folded
primitive mode. Configuration volume, cell folding and the canonical weights are explicit. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "Mode" => Fin 3 → ℤ

/-- The diagonal trace on a folded Fourier character is precisely the measured
density coefficient, including the physical primitive volume. -/
theorem GibbsCell.canonical_density_mode (B : GibbsCell M β l hl) (m : Mode) :
    let S := Λ.supercell l hl
    let fold : ℂ := (((l:ℝ)^3)⁻¹:ℝ)
    let w := fun t => (canonicalGibbs B.levels t : ℂ)
    HasSum (fun t => fold * (w t * ∑ i, tagCross S i (l • (-m)) (B.ψ t) (B.ψ t)))
      ((Λ.vol:ℂ) * coeff (fun x => (B.primitiveDensity x:ℂ)) m) := by
  intro S fold w
  let z (i : Fin (M.q*l^3)) (x : SectorConfig (M.q*l^3)) :=
    UnitAddTorus.mFourier (-m) (l • (x i).1)
  have ci i : Continuous (z i) := (UnitAddTorus.mFourier (-m)).continuous.comp (by fun_prop)
  let one (t : ℕ) := ENNReal.ofReal (canonicalGibbs B.levels t) •
    (fermionConfigMeasure S (M.q*l^3)).withDensity (fun x => ENNReal.ofReal (‖B.ψ t x‖^2))
  have single i : HasSum (fun t => w t * tagCross S i (l • (-m)) (B.ψ t) (B.ψ t))
      (∫ x, z i x ∂B.configurationLaw) := by
    have hh := hasSum_integral_measure (μ:=one) (f:=z i)
      (show Integrable (z i) B.configurationLaw from (ci i).integrable_of_hasCompactSupport (.of_compactSpace _))
    apply hh.congr_fun
    intro t
    rw [show one t = _ from rfl,integral_smul_measure,
      ENNReal.toReal_ofReal (canonicalGibbs_pos _ _).le,Complex.real_smul]
    congr 1
    have hm : AEMeasurable (fun x => ENNReal.ofReal (‖B.ψ t x‖^2)) (fermionConfigMeasure S _) :=
      ((Lp.aestronglyMeasurable (B.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),tagCross_integral]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,
      Complex.conj_mul', folded_tag_mode,z,Complex.ofReal_pow]
    ring
  rw [B.primitiveDensity_coeff]
  simpa only [← Finset.mul_sum,Complex.real_smul] using
    (hasSum_sum (fun i (_ : i ∈ (Finset.univ:Finset (Fin (M.q*l^3)))) => single i)).mul_left fold

/-- Canonical integral of the whole signed Ewald product-rule force. The
individual force expectations summed over all tags form a convergent series;
the limit is the physical stress divergence and the measured density term. -/
theorem GibbsCell.canonical_ward_balance (B : GibbsCell M β l hl) (m : Mode) (j : Fin 3) :
    let S := Λ.supercell l hl
    let k := l • (-m)
    let q := Λ.momentum 0 (-m)
    let w := fun t => (canonicalGibbs B.levels t : ℂ)
    let fold : ℂ := (((l:ℝ)^3)⁻¹:ℝ)
    let stress := fun a : Fin 3 => ∑' t, w t * ∑ i, tagStress S i k (B.ψ t) j a
    Summable (fun t => canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re) →
    HasSum (fun t => fold * (w t * ∑ i : Fin (M.q*l^3), ∫ x,
      (coulomb M l hl B.green x : ℂ) * tagMode i k x *
        (I*(q j:ℂ)*(conj (B.ψ t x)*B.ψ t x) +
          conj (WardPilot.first S (B.ψ t) i j x) * B.ψ t x +
          conj (B.ψ t x) * WardPilot.first S (B.ψ t) i j x) ∂fermionConfigMeasure S _))
      ((∑ a, -(I * (q a:ℂ)) * (fold * stress a)) -
        (I*(q j:ℂ)*(Λ.kin 0 (-m):ℂ)/2) *
          ((Λ.vol:ℂ) * coeff (fun x => (B.primitiveDensity x:ℂ)) m)) := by
  intro S k q w fold stress he
  have moment : S.momentum 0 k = q := folded_tag_momentum Λ l hl (-m)
  have kinetic : S.kin 0 k = Λ.kin 0 (-m) := by simp only [Lattice.kin,moment,q]
  have dist := B.canonical_density_mode m
  simp only at dist
  let c a := -(I * (q a:ℂ))
  let b := I * (q j:ℂ) * (Λ.kin 0 (-m):ℂ)/2
  have one (a : Fin 3) := (((B.canonical_stress_summable k j a he).hasSum).mul_left fold).mul_left (c a)
  have all := (hasSum_sum (fun a (_ : a ∈ (Finset.univ:Finset (Fin 3))) => one a)).sub (dist.mul_left b)
  apply all.congr_fun
  intro t
  have eq (i : Fin (M.q*l^3)) : (∫ x, (coulomb M l hl B.green x : ℂ) * tagMode i k x *
      (I*(q j:ℂ)*(conj (B.ψ t x)*B.ψ t x) +
        conj (WardPilot.first S (B.ψ t) i j x)*B.ψ t x +
        conj (B.ψ t x)*WardPilot.first S (B.ψ t) i j x) ∂fermionConfigMeasure S _) =
        (∑ a : Fin 3, -(I*(q a:ℂ))*tagStress S i k (B.ψ t) j a) -
          (I*(q j:ℂ)*(Λ.kin 0 (-m):ℂ)/2)*tagCross S i k (B.ψ t) (B.ψ t) := by
    rw [← moment,← kinetic]
    exact B.weak_ward_stress t i j k
  simp_rw [eq]
  simp only [Finset.sum_sub_distrib,mul_sub,Finset.mul_sum, c,b,w,S,k,fold]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin (M.q*l^3))) (t:=Finset.univ (α:=Fin 3))]
  apply congrArg₂ (·-·)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

end ThermalCrystals.PhysicalBoundary
