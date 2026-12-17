import ThermalCrystals.SharedWardNuclearCurrent

/-! The bare signed clamped-nuclear contribution to the actual Gibbs Ward
balance, including transport of the density and its spatial derivative. -/
noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "H" => SpaceSpinL2 S N

private theorem folded_inner_integrable (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (t : ℕ) (i : Fin N) (D : H) :
    let a := fun x : SectorConfig N => f (l • (x i).1)
    Integrable (fun x => a x * (conj (D x)*B.ψ t x)) (fermionConfigMeasure S N) ∧
      Integrable (fun x => a x * (conj (B.ψ t x)*D x)) (fermionConfigMeasure S N) := by
  intro a
  constructor
  · apply (L2.integrable_inner (𝕜:=ℂ) D (B.foldedTestColumn cap hf t i)).congr
    filter_upwards [B.foldedTestColumn_ae cap hf t i] with x hx
    simp only [RCLike.inner_apply,hx,a]
    ring
  · have hbar : MemLp (fun x => conj (f x)) 2 μcell := hf.star
    apply (L2.integrable_inner (𝕜:=ℂ) (B.foldedTestColumn cap hbar t i) D).congr
    filter_upwards [B.foldedTestColumn_ae cap hbar t i] with x hx
    simp only [RCLike.inner_apply,hx,a,map_mul,conj_conj]
    ring

/-- Fourier Ward readout for the actual *positive* nuclear factor V. The
electron Hamiltonian has external energy −V and therefore subtracts this
whole expression. Every density coefficient here uses the original total
density per physical volume. -/
theorem GibbsCell.canonical_bare_nuclear_force (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U)
    (ek : Summable (fun t => canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re))
    (hd : MemH1 (fun y => (B.primitiveDensity y:ℂ)))
    {V : Cell → ℝ} (hV : MemLp V 2 μcell) (m : Fin 3 → ℤ) (j : Fin 3) :
    let k := l • (-m)
    let a := I*(L.momentum 0 (-m) j:ℂ)
    let D t i := WardPilot.first S (B.ψ t) i j
    let d := Quotient.covGrad L 0 hd j
    HasSum (fun t => ((((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t:ℝ):ℂ) *
      ∑ i : Fin N, ∫ x, (V (l • (x i).1):ℂ)*tagMode i k x*
        (a*(conj (B.ψ t x)*B.ψ t x) + conj (D t i x)*B.ψ t x + conj (B.ψ t x)*D t i x)
          ∂fermionConfigMeasure S N)
      (a*((L.vol:ℂ)*coeff (fun y => ((V y*B.primitiveDensity y:ℝ):ℂ)) m) +
        (L.vol:ℂ)*coeff (fun y => (V y:ℂ)*d y) m) := by
  intro k a D d
  let χ := UnitAddTorus.mFourier (-m)
  let f (y : Cell) := χ y*(V y:ℂ)
  have hχ : MemLp (χ : Cell → ℂ) ∞ μcell := χ.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hf : MemLp f 2 μcell := hχ.fun_mul (r:=2) hV.ofReal
  have current := B.folded_current_derivative cap j ek hd hf
  have mass := (B.canonical_nuclear_product_mode cap hV m).mul_left a
  have cid : (∫ y, f y*d y ∂μcell) = coeff (fun y => (V y:ℂ)*d y) m := by
    unfold coeff
    exact integral_congr_ae (.of_forall fun y => by dsimp only [f,χ]; ring)
  rw [←cid]
  apply (mass.add current).congr_fun
  intro t
  let w : ℂ := (((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t:ℝ)
  let ν := fermionConfigMeasure S N
  let s (i : Fin N) (x : SectorConfig N) := l • (x i).1
  let P (i : Fin N) (x : SectorConfig N) := ‖B.ψ t x‖^2 • f (s i x)
  let J (i : Fin N) (x : SectorConfig N) := f (s i x)*(conj (D t i x)*B.ψ t x+conj (B.ψ t x)*D t i x)
  have ip i : Integrable (P i) ν := by
    apply (folded_inner_integrable B cap hf t i (B.ψ t)).1.congr
    filter_upwards with x
    simp only [P,s,Complex.conj_mul',Complex.real_smul,Complex.ofReal_pow]
    ring
  have ij i : Integrable (J i) ν := by
    have q := folded_inner_integrable B cap hf t i (D t i)
    exact (q.1.add q.2).congr (.of_forall fun x => by simp only [Pi.add_apply,J,s]; ring)
  let T (i : Fin N) := ∫ x, (V (s i x):ℂ)*tagMode i k x*
    (a*(conj (B.ψ t x)*B.ψ t x) + conj (D t i x)*B.ψ t x + conj (B.ψ t x)*D t i x) ∂ν
  have scalar (i : Fin N) : T i = a*(∫ x, P i x ∂ν) + ∫ x, J i x ∂ν := by
    unfold T
    rw [←integral_const_mul,←integral_add ((ip i).const_mul a) (ij i)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [k,folded_tag_mode,s,J,P,f,χ,Complex.conj_mul',Complex.real_smul,Complex.ofReal_pow]
    ring
  change w*(∑ i, T i) = a*(((l:ℝ)^3)⁻¹ • (canonicalGibbs B.levels t • ∑ i, ∫ x, P i x ∂ν)) +
    w*∑ i, ∫ x, J i x ∂ν
  simp only [scalar,Finset.sum_add_distrib,←Finset.mul_sum,Complex.real_smul,w,Complex.ofReal_mul]
  ring

end ThermalCrystals.PhysicalBoundary
