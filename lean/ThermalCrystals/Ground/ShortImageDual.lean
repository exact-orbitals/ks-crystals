import ThermalCrystals.Ground.ShortImage

/-! Evaluate the frozen form against the image on the same physical mask. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary PhysicalSpectator Transport GateKinetic SpectatorSymbol
open private CFinalGDRetained.image_gate_first from ThermalCrystals.Ground.ShortImage

namespace CFinalGDRetained

private theorem tighten_dual {S : Lattice} {n : ℕ} (χ : Rep n) (x : ColumnSpace' S n) :
    ∃ u : ColumnSpace' S n, ‖u‖ ≤ ‖x‖ ∧ ∀ w : ColumnSpace' S n,
      inner ℂ x (twoHoleColumnMult S (LocalGate.tighten χ) w) = inner ℂ u w := by
  let g := LocalGate.tighten χ
  refine ⟨twoHoleColumnMult S g x,?_,?_⟩
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [twoHoleColumnMult_ae g x] with p hp
    rw [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := LocalGate.range χ p.2.2.2
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg h.1).le.trans h.2)
  · have adj : IsSelfAdjoint (twoHoleColumnMult S g) :=
      isSelfAdjoint_spectatorMul' (g.continuous.measurable.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (fun p => g.norm_coe_le_norm p.2.2.2)
    exact fun w => (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp adj x w).symm

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- A single bounded column reads the frozen image pairing almost everywhere
on the chart. The tightened gate acts on the dual vector independently of z. -/
theorem image_dual (green : T.TestGreen) {η : NeutralSmear} {t : ℝ}
    (hη : GreenSmear t η.profile) (r s C K : ℝ) (j : ℕ) {L : ℝ}
    (hs : 0 < s) (fit : ‖toCoordCLM S(j)‖ * L < 1/2) (υ x : T.TestColumn j)
    (Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      (green j) (cellPoint S(j) c) (cellPoint S(j) R) (2*s/(T.seq.size j : ℝ)) C)
    (y : Q.Carrier) (ev : Q.evaluation y = υ)
    (dual : ∀ z, inner ℂ y z = inner ℂ x (Q.evaluation z)) (b : Fin (2*T.q+1)) :
    ∃ u : T.TestColumn j, ‖u‖ ≤ ‖x‖ ∧
      T.imageForm green hη r s C K j υ b =ᵐ[volume.restrict (ball 0 L)] fun z =>
        inner ℂ u ((T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
          ((T.seq.ensemble j).twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2)) := by
  let E := T.seq.ensemble j
  obtain ⟨D,perm⟩ := CFinalGDRetained.image_gate_first T hη r s K j
  obtain ⟨u,hu,shift⟩ := tighten_dual (S := S(j)) (T.imageGate hη r s K j) x
  refine ⟨u,hu,?_⟩
  have pos : 0 < 2*s := by positivity
  filter_upwards [E.frozen_coeff_domain (T.two j) c R pos fit T.q b] with z dom
  let w := E.twoHolePhysicalSmoothMask c R (2*s)
    (E.twoHoleHarmonicCoeff (T.two j) c R T.q b ‖z.1‖ z.2)
  let p := twoHoleColumnMult S(j) (LocalGate.tighten (T.imageGate hη r s K j)) w
  obtain ⟨a,ha⟩ := (Q.mem_domain_iff p).mp
    (dom.mult (LocalGate.tightenFirst D) (LocalGate.symm perm))
  have h := dual a
  rw [Q.represents,ev,ha] at h
  exact h.trans (shift w)

end CFinalGDRetained
end ThermalCrystals.Ground
