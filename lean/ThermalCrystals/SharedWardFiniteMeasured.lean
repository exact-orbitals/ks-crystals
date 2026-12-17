import ThermalCrystals.SharedWardFiniteTraceBudget
import ThermalCrystals.SharedWardMeasuredMode

/-! Apply the signed equation to the genuine finite canonical trace. The
only unidentified physical terms in this statement are the stress
divergence and the electronic forces. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "Mode" => Fin 3 → ℤ
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => L.supercell l hl

theorem GibbsCell.signed_mean_of_electronic_forces (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (ek : Summable (fun t => canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re))
    (hd : MemH1 (fun y => (B.primitiveDensity y:ℂ))) (stress electronic : Fin 3 → Cell → ℂ)
    (hs : ∀ j, MemLp (stress j) p₀ μcell) (he : ∀ j, MemLp (electronic j) p₀ μcell)
    (hn : ∀ j, MemLp (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell)
    {H : ℝ} (budget : (∑ j, (lpNorm (stress j) p₀ μcell + lpNorm (electronic j) p₀ μcell +
      lpNorm (fun x => (V x:ℂ)*Quotient.covGrad L 0 hd j x) p₀ μcell)) ≤ H)
    (stressTrace : ∀ m : Mode, m ≠ 0 → ∀ j, B.wardStressDivergence m j = (L.vol:ℂ)*coeff (stress j) m)
    (pairTrace : ∀ m : Mode, m ≠ 0 → ∀ j, HasSum (fun t =>
      B.wardLevelRow m j t (fun _ => coulomb M l hl B.green) +
      B.wardLevelRow m j t (fun i x => V (l • (x i).1))) (-((L.vol:ℂ)*coeff (electronic j) m)))
    (k : ℕ) :
    eLpNorm (signedWardMean L V B.primitiveDensity k) 3 μcell ≤ ENNReal.ofReal
      (4*U*(∫ x, |V x| ∂μcell) +
        (fourier_h1_lpNorm_six.choose*Real.sqrt (7*BottomLower.groundPoincareConst L+(kinCoercConst L)⁻¹))*(4*H)) := by
  have absCap : ∀ᵐ x ∂μcell, |B.primitiveDensity x| ≤ U := cap.mono fun x hx => by
    rwa [abs_of_nonneg (show 0 ≤ B.primitiveDensity x from ENNReal.toReal_nonneg)]
  have bounded : MemLp B.primitiveDensity ∞ μcell := MemLp.of_bound B.measurable_primitiveDensity.aestronglyMeasurable
    U absCap
  apply signed_finite_cell_budget L hV bounded absCap stress electronic _ hs he hn budget _ k
  intro m hm j
  exact B.measured_signed_ward_mode cap ek hd hV m j _ _ (stressTrace m hm j) (pairTrace m hm j)

end ThermalCrystals.PhysicalBoundary
