module

public import ThermalCrystals.ForceBalanceLongRangePotential
public import ThermalCrystals.ForceBalanceDoubleSmear
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The smeared Coulomb energy without the energy of a charge with itself -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff Convolution
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

private theorem even_self_gradient {f : Phys → ℝ} (hd : DifferentiableAt ℝ f 0) (even : ∀ y, f (-y) = f y) :
    HasFDerivAt (𝕜:=ℝ) f 0 0 := by
  have zero : fderiv ℝ f 0 = 0 := by
    ext w
    let g (t : ℝ) := f (t • w)
    have dg : HasDerivAt g (fderiv ℝ f 0 w) 0 := by
      simpa only [g,Function.comp_def,id_eq,zero_smul,one_smul] using
        (show HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • w) by simpa only [zero_smul] using hd.hasFDerivAt).comp_hasDerivAt 0
          ((hasDerivAt_id (0:ℝ)).smul_const w)
    have sym : (fun t : ℝ => g (-t)) = g := funext fun t => by simp only [g,neg_smul,even]
    have h := deriv_comp_neg (f:=g) (x:=0)
    rw [sym,neg_zero,dg.deriv] at h
    change _ = (0:ℝ)
    linarith
  exact zero ▸ hd.hasFDerivAt

/-- The energy of a smeared charge with itself has zero gradient, since it is even. The gradient
in one electron of its smeared Coulomb energy with all other charges is therefore the long-range
force. -/
theorem GibbsCell.long_tag_differentiable_gradient (B : GibbsCell M β l hl) (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) (x : SectorConfig N) (i : Fin N) (a : Fin 3 → ℝ)
    (tag : (x i).1 = toCell a) :
    let S := Λ.supercell l hl
    let K := symmetricSmearPair S B.green η
    DifferentiableAt ℝ (fun v => tagPotential M hl K x i (toCell (a+toCoord S v))) 0 ∧
    gradient (fun v => tagPotential M hl K x i (toCell (a+toCoord S v))) 0 = B.restoredForce η i x := by
  intro S K
  let R (y : Phys) := toCell (toCoord S y)
  let Q (y : Phys) := toCell (a+toCoord S y)
  have sm : ContDiff ℝ ∞ (K ∘ toCell) := by
    rw [show K = smearedPotential S B.green (doubleSmearProfile η hr) [(1,0)] from
      (double_smear_potential S B.green_eq η hr).symm]
    exact smearedPotential_contDiff S B.green_eq _ _
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have self : HasFDerivAt (𝕜:=ℝ) (fun v => K (R v)) 0 0 := by
    apply even_self_gradient
    · exact ((sm.comp T.contDiff).differentiable (by simp)).differentiableAt
    · intro y
      have neg : R (-y) = -R y := by rw [show R (-y) = toCell (-toCoord S y) from congrArg toCell (Matrix.mulVec_neg _ _)]; rfl
      simp only [neg,K,symmetricSmearPair,neg_neg,add_comm]
  have dif (v) : Q v - (x i).1 = R v := by rw [tag,show Q v = toCell a+R v from rfl,add_sub_cancel_left]
  have eqn : (fun v => tagPotential M hl K x i (Q v)) =
      fun v => configurationPotential M hl K x (Q v) - K (R v) := by
    funext v
    rw [tagPotential_eq_configuration_sub_self M hl K (fun y => by simp only [K,symmetricSmearPair,neg_neg,add_comm]),dif]
  let P := η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fullSmearChart B η x a
  have smoothP : DifferentiableAt ℝ (fun v => configurationPotential M hl K x (Q v)) 0 := by
    have source := B.double_smear_configuration η x a
    have hp : ContDiff ℝ ∞ P := η.compact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) η.smooth
      (((smearedPotential_contDiff S B.green_eq η _).comp (contDiff_const.add T.contDiff)).continuous.locallyIntegrable)
    have p : P = _ := source
    rw [p] at hp
    simpa only [neg_neg] using (hp.neg.differentiable (by simp)).differentiableAt
  rw [show (fun v => tagPotential M hl K x i (toCell (a+toCoord S v))) = _ from eqn,
    B.restoredForce_eq_snapshot_gradient η x i a tag]
  refine ⟨smoothP.sub self.differentiableAt,?_⟩
  unfold gradient
  apply congrArg (InnerProductSpace.toDual ℝ Phys).symm
  exact (smoothP.hasFDerivAt.sub self).fderiv.trans (sub_zero _)

end ThermalCrystals.Interacting
