import ThermalCrystals.SharedWardModeEquation
import ThermalCrystals.SharedWardNuclearForce
import ThermalCrystals.SharedWardCanonicalBalance

/-! Read the signed stationarity identity at a primitive mode after removing
the bare nuclear contribution from the physical total potential. -/
noncomputable section
open MeasureTheory Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "Mode" => Fin 3 → ℤ
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl

def GibbsCell.wardLevelRow (B : GibbsCell M β l hl) (m : Mode) (j : Fin 3) (t : ℕ)
    (V : Fin N → SectorConfig N → ℝ) : ℂ :=
  let k := l • (-m)
  let a := I*(L.momentum 0 (-m) j:ℂ)
  let D i := WardPilot.first S (B.ψ t) i j
  (((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t:ℝ) * ∑ i : Fin N, ∫ x,
    (V i x:ℂ)*tagMode i k x*
      (a*(conj (B.ψ t x)*B.ψ t x) + conj (D i x)*B.ψ t x + conj (B.ψ t x)*D i x)
      ∂fermionConfigMeasure S N

def GibbsCell.wardStressDivergence (B : GibbsCell M β l hl) (m : Mode) (j : Fin 3) : ℂ :=
  ∑ a : Fin 3, -(I*(L.momentum 0 (-m) a:ℂ)) *
    ((((l:ℝ)^3)⁻¹:ℝ) * ∑' t, (canonicalGibbs B.levels t:ℂ) *
      ∑ i, tagStress S i (l • (-m)) (B.ψ t) j a)

/-- The electronic row adds the positive bare multiplier to the total
Hamiltonian row. Its value is minus the physical electronic gradient. The
result identifies the positive nuclear remainder with the exact factor four. -/
theorem GibbsCell.measured_signed_ward_mode (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U)
    (ek : Summable (fun t => canonicalGibbs B.levels t*(sectorKin S (B.ψ t) (B.ψ t)).re))
    (hd : MemH1 (fun y => (B.primitiveDensity y:ℂ))) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (m : Mode) (j : Fin 3) (stress electronic : Cell → ℂ)
    (hs : B.wardStressDivergence m j = (L.vol:ℂ)*coeff stress m)
    (he : HasSum (fun t => B.wardLevelRow m j t (fun _ => coulomb M l hl B.green) +
      B.wardLevelRow m j t (fun i x => V (l • (x i).1))) (-((L.vol:ℂ)*coeff electronic m))) :
    let D := Quotient.covGrad L 0 hd j
    (I*(L.momentum 0 m j:ℂ))*wardMode L V B.primitiveDensity m =
      4*(coeff stress m + coeff electronic m + coeff (fun x => (V x:ℂ)*D x) m) := by
  intro D
  have stat := B.canonical_ward_balance m j ek
  let d := coeff (fun y => (B.primitiveDensity y:ℂ)) m
  let v := coeff (fun y => ((V y*B.primitiveDensity y:ℝ):ℂ)) m
  let p := I*(L.momentum 0 (-m) j:ℂ)
  have total : HasSum (fun t => B.wardLevelRow m j t (fun _ => coulomb M l hl B.green))
      (B.wardStressDivergence m j - (p*(L.kin 0 (-m):ℂ)/2)*((L.vol:ℂ)*d)) := by
    apply stat.congr_fun
    intro t
    simp only [GibbsCell.wardLevelRow,Complex.ofReal_mul,mul_assoc]
  have bare := B.canonical_bare_nuclear_force cap ek hd hV m j
  have both := (total.add bare).unique he
  change B.wardStressDivergence m j - (p*(L.kin 0 (-m):ℂ)/2)*((L.vol:ℂ)*d) +
    (p*((L.vol:ℂ)*v) + (L.vol:ℂ)*coeff (fun x => (V x:ℂ)*D x) m) = _ at both
  rw [hs] at both
  have neg : p = -(I*(L.momentum 0 m j:ℂ)) := by simp [p,primitive_momentum_neg]
  have kn : L.kin 0 (-m) = L.kin 0 m := by
    simp only [Lattice.kin,primitive_momentum_neg,Pi.neg_apply,neg_sq]
  rw [neg,kn] at both
  rw [wardMode_four,Lattice.lapSymbol,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (vol_pos L).ne')
  change (L.vol:ℂ)*((I*_) * (-(2 * (L.kin 0 m:ℂ))*d+4*v)) = _
  linear_combination -4*both

end ThermalCrystals.PhysicalBoundary
