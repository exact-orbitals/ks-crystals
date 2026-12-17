import ThermalCrystals.Ground.TwoHolePacketGeometry
import ThermalCrystals.Ground.TwoHoleInsertionLimit
import ThermalCrystals.Ground.ShellRadialPacket
import ThermalCrystals.SharedTaggedHessianAnchorImage

/-! # Physical radial trial orbitals for the two-hole form -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

/-- A normalized radial orbital at a specified physical centre and spin. Its kinetic image
has the same support, and its kinetic cost is controlled in physical units. -/
structure TwoHoleTrialOrbital (S : Lattice) (x : Phys) (b : ℝ) (spin : Fin 2) (C : ℝ) where
  f : OneMode S
  ρ : Phys → ℝ
  graph : sectorMemH2 S (oneElectron S f)
  radial : IsRadialPacket S (greenProjection S x) b ρ f
  unit : ‖f‖ = 1
  support : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ twoHolePacketSet S x b → f p = 0
  kinetic_support : ∀ᵐ p ∂spaceSpinMeasure S, p ∉ twoHolePacketSet S x b →
    probeKinOp S f graph p = 0
  selected_spin : ∀ᵐ p ∂spaceSpinMeasure S, p.2 ≠ spin → f p = 0
  kinetic : (inner ℂ f (probeKinOp S f graph)).re ≤ C / b^2

/-- Every embedded positive-radius ball admits such an orbital with one kinetic constant
independent of its centre, spin, radius and lattice. The two holes can therefore be filled
independently. -/
theorem exists_twoHoleTrialOrbital :
    ∃ C ≥ (0:ℝ), ∀ (S : Lattice) (x : Phys) {b : ℝ}, 0 < b → b < greenInjectivityRadius S →
      ∀ spin : Fin 2, Nonempty (TwoHoleTrialOrbital S x b spin C) := by
  obtain ⟨D,hD,packet⟩ := exists_shellRadialPacket
  refine ⟨64*D, by positivity, ?_⟩
  intro S x b hb hfit spin
  obtain ⟨ρ,f,H,rad,unit,supp,ksupp,kin⟩ := packet (s := b/2) (w := b/8) (b := b)
    (by positivity) (by linarith) (by linarith) S hfit (greenProjection S x) spin
  let A := shellPacketCore S (greenProjection S x) spin {u : Phys | |‖u‖-b/2| ≤ (b/8)/2}
  have sub : A ⊆ twoHolePacketSet S x b := by
    rintro p ⟨_,u,hu,he⟩
    change |‖u‖-b/2| ≤ (b/8)/2 at hu
    refine ⟨x-u, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith [(abs_le.mp hu).2]
    · change greenProjection S (x-u) = p.1
      rw [PhysicalBoundary.greenProjection_sub, he]
      abel
  refine ⟨⟨f,ρ,H,rad,unit, ?_, ?_, ?_, ?_⟩⟩
  · exact supp.mono fun p hp h => hp (fun ha => h (sub ha))
  · exact ksupp.mono fun p hp h => hp (fun ha => h (sub ha))
  · exact supp.mono fun p hp h => hp (fun ha => h ha.1)
  · convert kin using 1
    ring

variable {Λ : Lattice} {l n : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

/-- Two independent unit orbitals preserve the full norm of each spectator slice in the
common exterior domain. The frozen spins of the column and the inserted spins may be chosen
independently. -/
theorem TwoHoleFormDomain.norm_sq_radialInsertion {c R x y : Phys} {a₁ a₂ b₁ b₂ δ C : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain (greenProjection S c) (greenProjection S R)
      (δ/(l:ℝ)) v) (k : ℕ) (σ τ : Fin 2)
    (hx : dist x c ≤ a₁) (hy : dist y R ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+b₁) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+b₂) < 2*δ)
    (hsep : 4*(δ/(l:ℝ)) ≤ dist (greenProjection S c) (greenProjection S R))
    {s₁ s₂ : Fin 2} (f₁ : TwoHoleTrialOrbital S x b₁ s₁ C)
    (f₂ : TwoHoleTrialOrbital S y b₂ s₂ C) :
    let u : FermionSpace S n := ⟨twoHoleSlice v k σ τ, hv.fermion k σ τ⟩
    ‖createMode f₁.f (createMode f₂.f u)‖^2 = ‖u‖^2 := by
  simpa only [f₁.unit, f₂.unit, one_pow, one_mul] using
    hv.norm_sq_packetInsertion k σ τ hx hy h₁ h₂ hsep f₁.f f₂.f f₁.support f₂.support

/-- The physical double trial lies in the H¹ domain and its kinetic increase is exactly the
sum of the two individual orbital energies times the spectator mass. -/
theorem TwoHoleFormDomain.kinetic_radialInsertion {c R x y : Phys} {a₁ a₂ b₁ b₂ δ C : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain (greenProjection S c) (greenProjection S R)
      (δ/(l:ℝ)) v) (k : ℕ) (σ τ : Fin 2)
    (hx : dist x c ≤ a₁) (hy : dist y R ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+b₁) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+b₂) < 2*δ)
    (hsep : 4*(δ/(l:ℝ)) ≤ dist (greenProjection S c) (greenProjection S R))
    {s₁ s₂ : Fin 2} (f₁ : TwoHoleTrialOrbital S x b₁ s₁ C)
    (f₂ : TwoHoleTrialOrbital S y b₂ s₂ C) :
    let u : FermionSpace S n := ⟨twoHoleSlice v k σ τ, hv.fermion k σ τ⟩
    let w := (createMode f₁.f (createMode f₂.f u)).val
    sectorMemH1 S w ∧ (sectorKin S w w).re = (sectorKin S u.val u.val).re +
      ((inner ℂ f₁.f (probeKinOp S f₁.f f₁.graph)).re +
        (inner ℂ f₂.f (probeKinOp S f₂.f f₂.graph)).re) * ‖u‖^2 := by
  intro u w
  obtain ⟨v₁,v₂⟩ := hv.packetVacancies k σ τ hx hy h₁ h₂
  have ds := disjoint_twoHolePacketSet hx hy h₁ h₂ hsep
  let u₂ := createMode f₂.f u
  have v₁' : VacantSpinHole (twoHolePacketSet S x b₁) u₂ :=
    v₁.createMode f₂.f (f₂.support.mono (fun p hp h => hp (fun h' => Set.disjoint_left.mp ds h h')))
  have h₂H := memH1_createMode f₂.f f₂.graph.memH1 u (hv.memH1 k σ τ)
  have n₂ : ‖u₂‖^2 = ‖u‖^2 := by
    simpa [u₂, f₂.unit] using norm_sq_createMode_of_hole u v₂ f₂.f f₂.support
  refine ⟨memH1_createMode f₁.f f₁.graph.memH1 u₂ h₂H, ?_⟩
  change (sectorKin S (createMode f₁.f u₂).val (createMode f₁.f u₂).val).re = _
  rw [kinetic_create_of_vacancy f₁.f f₁.graph u₂ u₂ h₂H h₂H v₁' f₁.support f₁.kinetic_support,
    show sectorKin S u₂.val u₂.val = _ from kinetic_create_of_vacancy f₂.f f₂.graph u u
      (hv.memH1 k σ τ) (hv.memH1 k σ τ) v₂ f₂.support f₂.kinetic_support]
  have mass {j : ℕ} (a : FermionSpace S j) : inner ℂ a.val a.val = ((‖a‖^2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [mass, mass, n₂, f₁.unit, f₂.unit]
  simp only [one_pow, Complex.ofReal_one, one_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

end ThermalCrystals.Ground
