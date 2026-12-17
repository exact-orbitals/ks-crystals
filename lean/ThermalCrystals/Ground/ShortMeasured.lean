import ThermalCrystals.Ground.ShortCancel

/-! Physical Taylor data without auxiliary choices of bounded extensions. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Nat Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport JOrigin

def testedSymbol {S : Lattice} {N : ℕ} (ξ v : ColumnSpace' S N)
    (f : ColumnIndex' N → ℝ) : ℂ :=
  ∫ p, (f p : ℂ) * (star (ξ p) * v p) ∂columnMeasure' S N

theorem testedSymbol_eq {S : Lattice} {N : ℕ} {ξ : ColumnSpace' S N}
    (v : ColumnSpace' S N) {f g : ColumnIndex' N → ℝ} (hf : BddSymbol f)
    (eq : ∀ᵐ p ∂columnMeasure' S N, ξ p ≠ 0 → f p = g p) :
    inner ℂ (spectatorMul' S N f ξ) v = testedSymbol ξ v g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coe ξ,eq] with p hp he
  rw [hp,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  by_cases nz : ξ p = 0
  · simp [nz]
  rw [he nz]
  change v p * ((g p : ℂ) * star (ξ p)) = _
  ring

@[simp] theorem testedSymbol_zero {S : Lattice} {N : ℕ}
    (v : ColumnSpace' S N) (f : ColumnIndex' N → ℝ) : testedSymbol 0 v f = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℂ 2 (columnMeasure' S N)] with p hp
  rw [hp,Pi.zero_apply,star_zero,zero_mul,mul_zero]

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- A Taylor term reads the derivative of the first spectator increment
and the pair derivative against the same harmonic column. -/
def measuredModes (green : T.TestGreen) (j : ℕ) (ξ : T.TestColumn j)
    (z : Chart T.q) : ModeValues := fun t ι e i =>
  let v := (T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R e i ‖z.1‖ z.2
  if t = 0 then 0 else
    testedSymbol ξ v (fun p => T.lowerCoeff green j t ι p.2.2.2) +
    (pairCoeff (S(j).lift (green j).value) (R-c) z.2 t ι : ℂ) * inner ℂ ξ v

def tagDefect (green : T.TestGreen) (s : ℝ) (j : ℕ) (y x : Phys)
    (p : ColumnIndex' N(j)) : ℝ :=
  let P := pairTaylorFn (S(j).lift (green j).value) (R-c+y)
  (T.seq.ensemble j).firstTagSymbol (T.two j) (green j) c R s x y p -
    ∑ t ∈ Finset.range (T.q+8+1), ∑ ι : Fin t → Fin 3,
      ((t ! : ℝ)⁻¹ * ∏ i, x (ι i)) * symbolCoeff 1 (T.lowerCoeff green j) P t ι p

def measuredDefect (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  ((‖z.1‖⁻¹ ^ T.q : ℝ) : ℂ) * ∫ ω : sphere (0 : Phys) 1,
    let x := ‖z.1‖ • (ω : Phys)
    (Yk ⟨T.q,b⟩ ω : ℂ) * testedSymbol ξ
      ((T.seq.ensemble j).twoHoleChartColumn (T.two j) c R (x,z.2))
      (T.tagDefect green s j z.2 x) ∂sphMeasure

def highB (green : T.TestGreen) (s : ℝ) (j : ℕ) (ξ : T.TestColumn j)
    (b : Fin (2*T.q+1)) (z : Chart T.q) : ℂ :=
  positiveModes T.q b ‖z.1‖ (T.q+8) (T.measuredModes green j ξ z) +
    T.measuredDefect green s j ξ b z

end CFinalGDRetained
end ThermalCrystals.Ground
