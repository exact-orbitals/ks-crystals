import ThermalCrystals.SharedWardCurrentColumns
import ThermalCrystals.SharedWardDensityCurrent
import ThermalCrystals.QuotientDensityGradient

/-! Integration of the signed physical density current against unbounded
folded L² tests. The physical derivative of the primitive density is
identified by the full Gibbs Ward identity on every Fourier character. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "H" => SpaceSpinL2 S N
local notation "P₂" => Lp ℂ 2 μcell

private def rowCurrent (B : GibbsCell M β l hl) (j : Fin 3) (t : ℕ) (i : Fin N) (f : Cell → ℂ) :=
  let D := WardPilot.first S (B.ψ t) i j
  ∫ x, f (l • (x i).1) * (conj (D x)*B.ψ t x + conj (B.ψ t x)*D x)
    ∂fermionConfigMeasure S N

private theorem rowCurrent_inner (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) (j : Fin 3) (t : ℕ) (i : Fin N)
    (f : P₂) :
    let D := WardPilot.first S (B.ψ t) i j
    rowCurrent B j t i f = inner ℂ D (B.foldedTestColumn cap (Lp.memLp f) t i) +
      inner ℂ (B.foldedTestColumn cap (Lp.memLp (star f)) t i) D := by
  intro D
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner (𝕜:=ℂ) D _)
    (L2.integrable_inner (𝕜:=ℂ) _ D)]
  apply integral_congr_ae
  filter_upwards [B.foldedTestColumn_ae cap (Lp.memLp f) t i,
    B.foldedTestColumn_ae cap (Lp.memLp (star f)) t i,(tag_fold_qmp (hl:=hl) i).ae (Lp.coeFn_star f)] with x h1 h2 h3
  simp only [RCLike.inner_apply,h1,h2,h3,Pi.star_apply,Complex.star_def,map_mul,Complex.conj_conj]
  ring

private theorem current_represents (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) (j : Fin 3)
    (ek : Summable (fun t => canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re)) :
    ∃ J : Cell → ℂ, MemLp J 2 μcell ∧ ∀ {f : Cell → ℂ}, MemLp f 2 μcell →
      HasSum (fun t => ((((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t:ℝ):ℂ) *
        ∑ i, rowCurrent B j t i f) (∫ y, f y * J y ∂μcell) := by
  obtain ⟨z,hz⟩ := B.exists_folded_current_representer cap j ek
  let J (x : Cell) := conj (z x)+z x
  refine ⟨J,(Lp.memLp z).star.add (Lp.memLp z),?_⟩
  intro f hf
  let F := hf.toLp f
  have h := (hz F).add ((RCLike.hasSum_conj' ℂ).mpr (hz (star F)))
  have id : inner ℂ z F + conj (inner ℂ z (star F)) = ∫ y, f y * J y ∂μcell := by
    rw [inner_conj_symm,L2.inner_def,L2.inner_def,←integral_add (L2.integrable_inner (𝕜:=ℂ) z F)
      (L2.integrable_inner (𝕜:=ℂ) (star F) z)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star F,hf.coeFn_toLp] with x hx he
    simp only [RCLike.inner_apply,hx,Pi.star_apply,Complex.star_def,Complex.conj_conj,J,F] at *
    rw [he]
    ring
  rw [←id]
  apply h.congr_fun
  intro t
  simp only [map_mul, map_sum,Complex.conj_ofReal,inner_conj_symm,←mul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←rowCurrent_inner B cap j t i F]
  exact integral_congr_ae (((tag_fold_qmp (hl:=hl) i).ae hf.coeFn_toLp).mono
    fun x hx => by dsimp only; rw [hx])

private theorem row_fourier (B : GibbsCell M β l hl) (j : Fin 3) (m : Fin 3 → ℤ) (t : ℕ) (i : Fin N) :
    let D := WardPilot.first S (B.ψ t) i j
    rowCurrent B j t i (UnitAddTorus.mFourier (-m)) =
      tagCross S i (l • (-m)) D (B.ψ t) + tagCross S i (l • (-m)) (B.ψ t) D := by
  intro D
  rw [rowCurrent,tagCross_integral,tagCross_integral]
  let k := l • (-m)
  have hi (u v : H) : Integrable (fun x => tagMode i k x * (conj (u x)*v x)) (fermionConfigMeasure S N) := by
    have h := L2.integrable_inner (𝕜:=ℂ) (tagModeKet S i (-k) u) v
    apply h.congr
    filter_upwards [tagModeKet_ae S i (-k) u] with x hx
    simp [RCLike.inner_apply,hx,tagMode,UnitAddTorus.mFourier_neg]
    ring
  rw [←integral_add (hi D (B.ψ t)) (hi (B.ψ t) D)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [k,D,folded_tag_mode,mul_add]

/-- With a measured density ceiling and finite physical kinetic trace, any
folded L² test (in particular a modulated bare nuclear potential) pairs the
true tagged current against the spatial weak derivative of the same density. -/
theorem GibbsCell.folded_current_derivative (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) (j : Fin 3)
    (ek : Summable (fun t => canonicalGibbs B.levels t * (sectorKin S (B.ψ t) (B.ψ t)).re))
    (hd : MemH1 (fun x => (B.primitiveDensity x:ℂ))) {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    HasSum (fun t => ((((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t:ℝ):ℂ) * ∑ i,
      ∫ x, f (l • (x i).1) * (conj (WardPilot.first S (B.ψ t) i j x)*B.ψ t x +
        conj (B.ψ t x)*WardPilot.first S (B.ψ t) i j x) ∂fermionConfigMeasure S N)
      ((L.vol:ℂ)*(∫ y, f y * Quotient.covGrad L 0 hd j y ∂μcell)) := by
  obtain ⟨J,hJ,sums⟩ := current_represents B cap j ek
  let d := Quotient.covGrad L 0 hd j
  have hder : J =ᵐ[μcell] fun y => (L.vol:ℂ)*d y := by
    have hvec : hJ.toLp J = (L.vol:ℂ) • d := by
      apply (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr.injective
      apply lp.ext
      funext m
      let base : HilbertBasis (Fin 3 → ℤ) ℂ P₂ := UnitAddTorus.mFourierBasis
      have mult := congrArg (fun a : lp (fun _ : Fin 3 → ℤ => ℂ) 2 => a m) (base.repr.map_smul (L.vol:ℂ) d)
      apply Eq.trans _ mult.symm
      change (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr (cellToLp hJ) m =
        (L.vol:ℂ)*(UnitAddTorus.mFourierBasis (d:=Fin 3)).repr d m
      rw [←coeff_eq_repr hJ, ←coeff_coeFn_eq_repr]
      let e := UnitAddTorus.mFourier (-m)
      have he : MemLp (e : Cell → ℂ) 2 μcell := e.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
      have id := (sums he).unique ((B.canonical_density_derivative m j).congr_fun (fun t => by
        simp only [e,row_fourier,Complex.ofReal_mul,mul_assoc]))
      have mom : L.momentum 0 (-m) j = - L.momentum 0 m j := by
        simp [Lattice.momentum,Matrix.mulVec,dotProduct,Finset.sum_neg_distrib]
      change (∫ y, e y*J y ∂μcell) = _
      rw [id,show d = Quotient.covGrad L 0 hd j from rfl, Quotient.coeff_covGrad,mom]
      push_cast
      ring
    exact hJ.coeFn_toLp.symm.trans (hvec ▸ Lp.coeFn_smul (L.vol:ℂ) d)
  have hs := sums hf
  convert hs using 1 <;> try rfl
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hder] with y hy
  rw [hy]
  ring

end ThermalCrystals.PhysicalBoundary
