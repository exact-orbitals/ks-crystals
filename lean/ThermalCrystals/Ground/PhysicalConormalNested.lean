import ThermalCrystals.Ground.PhysicalConormalGate
import ThermalCrystals.Ground.PhysicalConormalTransverseMove
import ThermalCrystals.Ground.PhysicalConormalMaskPlateau
import ThermalCrystals.Ground.GenericConormalNestedPlateau

/-! # Nested physical conormal steps in the same normalized exterior Hilbert space -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open TransverseDomain
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {G : AngularChartDomain F Q H n}

private theorem nested_from_readouts (s t : ConormalInteriorStep G) (O I : G.Mask) (js : s.J=O) (jt : t.J=I)
    (scalar : ∀ x∈t.U, s.χ ‖x‖=1) (op : ∀ u, O.value (I.value u)=I.value u)
    (off : ∀ i u, I.value (O.derivative i u)=0) (act : Phys → Q → Q → ℂ)
    (read : ∀ x∈t.U, ∀ f h, t.F₀.val x f h=act x (G.spectator f) (G.spectator h))
    (form : ∀ x, ∀ u v, act x (I.form (I.form u)) (O.form v)=act x (I.form (I.form u)) v) : s.Nested t := by
  subst O
  subst I
  apply ConormalInteriorStep.nested_of_spectator scalar op off
  intro x hx f h
  rw [read x hx,read x hx,s.J.spec,t.J.spec,t.J.spec]
  exact form x _ _

private theorem integrated_mask_plateau {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {Y : Set Phys} (mY : MeasurableSet Y) (A B : Phys → ℝ) (plateau : ∀ y, A y*B y=B y)
    (J I : supported V mY →L[ℂ] supported V mY) (T P : V →L[ℂ] V)
    (outer : ∀ v, ⇑((J v).val) =ᵐ[volume] fun y => A y • T (v.val y))
    (inner : ∀ u, ⇑((I u).val) =ᵐ[volume] fun y => B y • P (u.val y))
    (act : V → V → Phys → ℂ)
    (smul : ∀ s t u v z, act (s • u) (t • v) z=(s*t : ℝ) • act u v z)
    (keep : ∀ u v z, act (P (P u)) (T v) z=act (P (P u)) v z) (u v : supported V mY) :
    (∫ y in Y, act ((I (I u)).val y) ((J v).val y) y)=∫ y in Y, act ((I (I u)).val y) (v.val y) y := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (inner (I u)),ae_restrict_of_ae (inner u),ae_restrict_of_ae (outer v)] with y hhi hi ho
  have right := smul (B y*B y) 1 (P (P (u.val y))) (v.val y) y
  rw [one_smul,mul_one] at right
  rw [hhi,hi,ho,P.map_smul_of_tower,smul_smul,smul,right,keep]
  rw [mul_right_comm (B y) (B y) (A y),mul_comm (B y) (A y),plateau]

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private reference_pair_real_smul mask_square_ae from ThermalCrystals.Ground.PhysicalConormalTransverseMove
open private column_mult_plateau from ThermalCrystals.Ground.PhysicalConormalSpectatorMask
open private map_scaled from ThermalCrystals.Ground.PhysicalConormalGate
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C α : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C) (ha : 0<α)
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
local notation "S" => Λ.supercell l hl
local notation "E" => conormalEvaluation Q α
local notation "G" => conormalTransverseChart Q ha mY

private theorem nested_reference_integral
    {a b : Rep n} (d : FirstDerivatives S a) (e : FirstDerivatives S b)
    (σa : ∀ (π : Equiv.Perm (Fin n)) q, a (q ∘ π)=a q) (σb : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π)=b q)
    (crop : ∀ q, a q*b q=b q) (A B : Phys → ℝ) (plateau : ∀ y, A y*B y=B y)
    (J I : supported Q.Carrier mY →L[ℂ] supported Q.Carrier mY)
    (outer : ∀ v, ⇑((J v).val) =ᵐ[volume] fun y => A y • conormalSpectatorMap Q d σa (v.val y))
    (inner : ∀ u, ⇑((I u).val) =ᵐ[volume] fun y => B y • conormalSpectatorMap Q e σb (u.val y))
    (x : Phys) (u v : supported Q.Carrier mY) :
    (∫ y in Y₀, referenceChartPair Q ((I (I u)).val y) ((J v).val y) (x,y))=
      ∫ y in Y₀, referenceChartPair Q ((I (I u)).val y) (v.val y) (x,y) := by
  exact integrated_mask_plateau mY A B plateau J I (conormalSpectatorMap Q d σa) (conormalSpectatorMap Q e σb) outer inner
    (fun u v y => referenceChartPair Q u v (x,y))
    (fun s t u v y => reference_pair_real_smul (Q:=Q) s t u v (x,y))
    (fun u v y => referenceChartPair_plateau (Q:=Q) d e crop _ _ (conormalSpectatorMap_act Q d σa)
      (conormalSpectatorMap_act Q e σb) (x,y) u v) u v

/-- The inner squared physical test kills the outer electron and y cutoff costs,
including the full complex shifted Γ form on the transverse graph. -/
theorem conormal_steps_nested
    {a b : Rep n} (d : FirstDerivatives S a) (e : FirstDerivatives S b)
    (σa : ∀ (π : Equiv.Perm (Fin n)) q, a (q ∘ π)=a q) (σb : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π)=b q)
    (crop : ∀ q, a q*b q=b q) (A B : Phys → ℝ) (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B)
    (ca : HasCompactSupport A) (cb : HasCompactSupport B) (plateau : ∀ y, A y*B y=B y)
    (s t : ConormalInteriorStep G) (js : s.J=conormalGate Q ha mY d σa A sa ca)
    (jt : t.J=conormalGate Q ha mY e σb B sb cb) (scalar : ∀ x∈t.U, s.χ ‖x‖=1)
    (ref : ∀ x∈t.U, ∀ f h, t.F₀.val x f h=α • ∫ y in Y₀,
      referenceChartPair Q (((G).spectator f).val y) (((G).spectator h).val y) (x,y)) : s.Nested t := by
  have both := nested_mask_values E (conormalEvaluation_injective Q ha) mY
    (conormalSpectatorMap Q d σa) (conormalSpectatorMap Q e σb) (twoHoleColumnMult S a) (twoHoleColumnMult S b)
    (map_scaled Q d σa) (map_scaled Q e σb) (isSelfAdjoint_twoHoleColumnMult S a).adjoint_eq
    (isSelfAdjoint_twoHoleColumnMult S b).adjoint_eq A B sa sb ca cb plateau (column_mult_plateau crop)
  exact nested_from_readouts s t _ _ js jt scalar both.1 both.2
    (fun x u v => α • ∫ y in Y₀, referenceChartPair Q (u.val y) (v.val y) (x,y)) ref
    (fun x u v => congrArg (α • ·) (nested_reference_integral Q mY d e σa σb crop A B plateau _ _
      (conormalGate_form_ae Q ha mY d σa A sa ca) (conormalGate_form_ae Q ha mY e σb B sb cb) x u v))

end ThermalCrystals.Ground.GroundCell
