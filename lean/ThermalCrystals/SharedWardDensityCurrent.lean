import ThermalCrystals.SharedWardCanonicalBalance
import ThermalCrystals.SharedWardSpectatorCancellation

/-! Fourier coefficients of the physical derivative of the folded density.
The derivative acts on the same canonical wavefunctions on both sides of
the diagonal pairing. -/
noncomputable section
open MeasureTheory Complex Filter
open scoped ComplexConjugate
namespace ThermalCrystals.SharedWard
variable {N : ℕ}

private theorem integrable_tag_product (S : Lattice) (i : Fin N) (k : Fin 3 → ℤ)
    (u v : SpaceSpinL2 S N) : Integrable
      (fun x => tagMode i k x*(conj (u x)*v x)) (fermionConfigMeasure S N) := by
  have h := L2.integrable_inner (𝕜:=ℂ) (tagModeKet S i (-k) u) v
  apply h.congr
  filter_upwards [tagModeKet_ae S i (-k) u] with x hx
  simp [RCLike.inner_apply,hx,tagMode,UnitAddTorus.mFourier_neg]
  ring

/-- Exact integration by parts for the derivative of the diagonal of one
physical H¹ column. The spectator identity is applied to the constant 1. -/
theorem tag_density_derivative (S : Lattice) (i : Fin N) (j : Fin 3) (k : Fin 3 → ℤ)
    (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u) :
    let D := WardPilot.first S u i j
    tagCross S i k D u + tagCross S i k u D = -(I*(S.momentum 0 k j:ℂ))*tagCross S i k u u := by
  intro D
  let a := I*(S.momentum 0 k j:ℂ)
  let p (v w : SpaceSpinL2 S N) (x : SectorConfig N) := tagMode i k x*(conj (v x)*w x)
  have integ v w : Integrable (p v w) (fermionConfigMeasure S N) := integrable_tag_product S i k v w
  have z := spectator_force_zero S i j k u u hu (fun _ => 1)
    (.of_forall fun x => by simp) (fun _ => .of_forall fun _ => rfl)
  have expn (x : SectorConfig N) : ((1:ℝ):ℂ)*tagMode i k x*
      (I*(S.momentum 0 k j:ℂ)*(conj (u x)*u x)+conj (D x)*u x+conj (u x)*D x) =
      a*p u u x + p D u x + p u D x := by
    dsimp only [a,p]
    push_cast
    ring
  change (∫ x, ((1:ℝ):ℂ)*tagMode i k x*
    (I*(S.momentum 0 k j:ℂ)*(conj (u x)*u x)+conj (D x)*u x+conj (u x)*D x)
    ∂fermionConfigMeasure S N) = 0 at z
  simp_rw [expn] at z
  have ip : Integrable (fun x => a*p u u x + p D u x) (fermionConfigMeasure S N) :=
    ((integ u u).const_mul a).add (integ D u)
  rw [integral_add ip (integ u D),
    integral_add ((integ u u).const_mul a) (integ D u),integral_const_mul] at z
  simp only [tagCross_integral]
  change (∫ x, p D u x ∂_) + (∫ x, p u D x ∂_) = -a*(∫ x, p u u x ∂_)
  linear_combination z

end ThermalCrystals.SharedWard
namespace ThermalCrystals.PhysicalBoundary
open SharedWard

theorem GibbsCell.canonical_density_derivative {L : Lattice} {M : NeutralMotif L}
    {β : ℝ} {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) (m : Fin 3 → ℤ) (j : Fin 3) :
    let S := L.supercell l hl
    let k := l • (-m)
    let fold : ℂ := (((l:ℝ)^3)⁻¹:ℝ)
    let D t i := WardPilot.first S (B.ψ t) i j
    HasSum (fun t => fold * ((canonicalGibbs B.levels t:ℂ) *
      ∑ i, (tagCross S i k (D t i) (B.ψ t) + tagCross S i k (B.ψ t) (D t i))))
      ((-(I*(L.momentum 0 (-m) j:ℂ))) *
        ((L.vol:ℂ)*coeff (fun y => (B.primitiveDensity y:ℂ)) m)) := by
  intro S k fold D
  let c := -(I*(L.momentum 0 (-m) j:ℂ))
  have mom : S.momentum 0 k = L.momentum 0 (-m) := folded_tag_momentum L l hl (-m)
  have sums := B.canonical_density_mode m
  apply (sums.mul_left c).congr_fun
  intro t
  have de i : tagCross S i k (D t i) (B.ψ t) + tagCross S i k (B.ψ t) (D t i) =
      c * tagCross S i k (B.ψ t) (B.ψ t) := by
    simpa only [D,c,←mom] using tag_density_derivative S i j k (B.ψ t) (B.graph t).memH1
  simp_rw [de,←Finset.mul_sum]
  dsimp only [fold,k,S]
  ring

end ThermalCrystals.PhysicalBoundary
