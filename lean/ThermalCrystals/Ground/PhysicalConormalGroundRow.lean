import ThermalCrystals.Ground.PhysicalConormalGroundTest
import ThermalCrystals.Ground.PhysicalConormalCurriedLaw
import ThermalCrystals.Ground.GenericConormalInteriorStep

/-! # The conormal row of a physical signed ground tensor -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain
namespace GroundCell.ConormalGaugedJet

variable {F Q K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
local notation "μ" => (volume : Measure Phys)
local notation "P" => Phys × Phys
local notation "H" => Lp K 2 μ

omit [CompleteSpace Q] in
/-- A tested joint ground tensor gives the literal interior row at the squared
test when the physical frozen action is read with its matching shift. -/
theorem row_of_tested {G : AngularChartDomain F Q H 3} (s : ConormalInteriorStep G)
    (w : Lp F 2 μ) (D : Fin 3 → Lp H 2 μ) (u : ConormalGaugedJet K)
    (weak : HasHilbertWeakGradient (G.kinetic.compLp w) (fun i => D i))
    (read : ∀ᵐ x ∂μ, (⇑(G.kinetic (w x)) =ᵐ[μ] fun y => u.value (x,y)) ∧
      (∀ i, ⇑(G.dy i (w x)) =ᵐ[μ] fun y => u.dy i (x,y)) ∧ ∀ i, ⇑(D i x) =ᵐ[μ] fun y => u.dx i (x,y))
    (radial : s.vel.row=radialVelocity 0) (Z ζ C : ℝ) (cz : s.Z=Z) (cs : s.ζ=ζ) (ck : s.κ=C+ζ^2/2)
    {φ : Phys → ℝ} (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ) (inside : tsupport φ⊆s.U)
    (v : F) (p : Phys → K) (dp : Fin 3 → Phys → K) (q : P → ℂ)
    (vp : ⇑(G.kinetic v) =ᵐ[μ] p) (vdp : ∀ i, ⇑(G.dy i v) =ᵐ[μ] dp i)
    (law : u.Tested Z ζ φ p dp q)
    (trace : (∫ x : Phys, φ x • s.F₀.val x v (w x))=(∫ z, q z)+(C:ℂ)*(∫ z : P, inner ℂ (φ z.1 • p z.2) (u.value z))) :
    tagFormRow G.kinetic s.Z s.fullForm.val w φ v=0 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : TopologicalSpace.SeparableSpace F := separable_of_embedding G.kinetic (G.embed_inj.comp G.spec_inj)
  have rb : ∀ᵐ x ∂μ, ⇑(s.vel.derivative (w x)) =ᵐ[μ] fun y => ∑ i : Fin 3, cuspDirection i y • u.dy i (x,y) := by
    filter_upwards [read] with x hx
    filter_upwards [s.vel.at_cusp radial (w x),ae_all_iff.mpr hx.2.1] with y hy hd
    exact hy.trans (Finset.sum_congr rfl fun i _ => congrArg ((cuspDirection i y) • ·) (hd i))
  obtain ⟨kin,_,drift,pole,mass,shift,balance⟩ := law
  unfold ConormalInteriorStep.fullForm
  rw [cz,cs,ck]
  exact conormal_scalar_row_of_joint s.openU s.F₀ G.kinetic G.dy s.vel.derivative w D weak Z ζ C sm cp inside v
    u.value (fun z : P => ∑ i : Fin 3, cuspDirection i z.2 • u.dy i z) u.dx u.dy p dp q
    (read.mono fun _ h => h.1) (fun i => read.mono fun _ h => h.2.2 i) (fun i => read.mono fun _ h => h.2.1 i)
    rb vp vdp kin drift pole mass shift trace balance

end GroundCell.ConormalGaugedJet
end ThermalCrystals.Ground
