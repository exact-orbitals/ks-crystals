module

public import ThermalCrystals.Ground.TwoTagExteriorKineticAction
public import ThermalCrystals.Ground.TwoHoleProductEquation

/-! # The regular held two-tag form represents the spectator graph -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nspec" => N-2
local notation "μ" => twoTagColumnMeasure S nspec

private theorem potentialColumn_eq (Γ : GroundCell M l hl) (hN : 2≤N) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)),
      ⇑(Γ.twoPotentialColumn hN xy) =ᵐ[μ] Γ.twoPotentialColumnFun hN xy := by
  let T (k : ℕ) := (Γ.cell.levels.energy k : ℂ) • Γ.cell.ψ k - sectorKinOp S (Γ.cell.ψ k) (Γ.cell.graph k)
  have eig (k : ℕ) : ∀ᵐ q ∂fermionConfigMeasure S N, T k q = (coulomb M l hl Γ.cell.green q:ℂ)*Γ.cell.ψ k q := by
    filter_upwards [Lp.coeFn_sub ((Γ.cell.levels.energy k : ℂ) • Γ.cell.ψ k) (sectorKinOp S (Γ.cell.ψ k) (Γ.cell.graph k)),
      Lp.coeFn_smul (Γ.cell.levels.energy k:ℂ) (Γ.cell.ψ k),Γ.cell.eigen k] with q hs he h
    change (((Γ.cell.levels.energy k : ℂ) • Γ.cell.ψ k) - sectorKinOp S (Γ.cell.ψ k) (Γ.cell.graph k)) q = _
    rw [hs,Pi.sub_apply,he,Pi.smul_apply,smul_eq_mul]
    linear_combination -h
  have all := ae_all_iff.mpr fun k => ae_twoTagSlice S (n := nspec) (by omega) (eig k)
  filter_upwards [ae_memLp_slice (Γ.twoLevelColumnFun_stronglyMeasurable hN T) (Γ.twoLevelColumnFun_lintegral_lt_top hN T),
    all] with xy mem eqs
  have eq : Γ.twoLevelColumnFun hN T xy =ᵐ[μ] Γ.twoPotentialColumnFun hN xy := by
    apply ae_columnMeasure'
    intro k
    filter_upwards [eqs k] with z hz
    exact congrArg ((Real.sqrt (Γ.weight k*(N:ℕ)*(N-1:ℕ)):ℂ)*·) hz
  exact coeFn_curryL2 (mem.ae_eq eq)

/-- For almost every pair of tagged positions the mixed held form on the
original ground column equals the full Hilbert pairing with its regular rest
graph. The null set does not depend on the charges, the origins of the charts and the tests. -/
theorem twoColumn_regularForm_graph_action (Γ : GroundCell M l hl) (hN : 2≤N)
    (green : GreenLocalRepresentative S Γ.cell.green) :
    ∀ᵐ xy ∂((cellMeasure S).prod (cellMeasure S)), ∀ (c R : Cell) (Z ζ : ℝ) (x y : Phys),
      xy = (c + greenProjection S x,R + greenProjection S y) →
      x ∈ ball 0 (greenInjectivityRadius S) → y ∈ ball 0 (greenInjectivityRadius S) →
      x≠0 → y≠0 → ∀ w : ColumnSpace' S nspec, (∀ k a b, sectorMemH1 S (twoHoleSlice w k a b)) →
      Γ.twoHoleRegularFormPair (n := nspec) (by omega) green c R Z ζ x y (Γ.twoColumn hN xy) w =
        inner ℂ (Γ.twoHoleRestGraph hN c R Z ζ (x,y)) w := by
  filter_upwards [Γ.twoColumn_spectator_kinetic_action hN,Γ.potentialColumn_eq hN,
    Γ.ae_twoHoleRegularPotential_column hN green,
    ae_memLp_slice (Γ.twoColumnFun_stronglyMeasurable hN) (Γ.twoColumnFun_lintegral_lt_top hN)]
    with xy kinetic potcol physical hc c R Z ζ x y eq hx hy nx ny w hw
  let f := Γ.twoColumn hN xy
  let V (p : TwoColumnIndex nspec) : ℝ := Γ.twoHoleRegularPotential (n := nspec) (by omega) green c R Z ζ x y p.2.2.2
  let d : ℂ := (Z/‖x‖+ζ/‖y‖-Γ.groundEnergy : ℝ)
  let v := Γ.twoPotentialColumn hN xy + d • f
  have raw : ⇑f =ᵐ[μ] Γ.twoColumnFun hN xy := coeFn_curryL2 hc
  have mult : ⇑v =ᵐ[μ] fun p => (V p:ℂ)*f p := by
    filter_upwards [Lp.coeFn_add (Γ.twoPotentialColumn hN xy) (d • f),Lp.coeFn_smul d f,potcol,raw,physical]
      with p a b c₁ e h
    change (Γ.twoPotentialColumn hN xy + d • f) p = _
    rw [a,Pi.add_apply,b,Pi.smul_apply,smul_eq_mul,c₁,e]
    exact (h c R Z ζ x y eq hx hy nx ny).symm
  have integralEq : (∫ p, (V p:ℂ)*(starRingEnd ℂ (f p)*w p) ∂μ) = inner ℂ v w := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mult] with p hp
    rw [hp,RCLike.inner_apply, map_mul,Complex.conj_ofReal]
    ring
  change twoHoleKineticPair (Γ.twoColumn hN xy) w + (∫ p, (V p:ℂ)*(starRingEnd ℂ (f p)*w p) ∂μ) = _
  rw [kinetic w hw,integralEq,←inner_add_left]
  apply congrArg (inner ℂ · w)
  change Γ.twoRestKinColumn hN xy + (Γ.twoPotentialColumn hN xy+d • Γ.twoColumn hN xy) = _
  rw [twoHoleRestGraph]
  dsimp only
  rw [←eq]
  simp only [d,Complex.ofReal_sub,Complex.ofReal_add,sub_smul,add_smul]
  abel

end GroundCell
end ThermalCrystals.Ground
