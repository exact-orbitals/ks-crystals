module

public import ThermalCrystals.Ground.TwoHoleMask
public import ThermalCrystals.Ground.TwoHoleHeldForm
public import ThermalCrystals.Ground.TwoHoleOrbitalInsertion
public import ThermalCrystals.CountBall
public import ThermalCrystals.GreenLocalRepresentative

/-! # The balls of the two orbitals and the reduced two-hole exterior -/

@[expose] public noncomputable section
open Metric Set
namespace ThermalCrystals.Ground
open Interacting

private theorem toCoordCLM_sub_le (S : Lattice) (x y : Phys) (a : Fin 3) :
    ‖toCoordCLM S x a - toCoordCLM S y a‖ ≤ ‖toCoordCLM S‖ * dist x y := by
  have h := norm_le_pi_norm (toCoordCLM S (x-y)) a
  have hb := (toCoordCLM S).le_opNorm (x-y)
  have h' := h.trans hb
  rwa [map_sub, Pi.sub_apply, ← dist_eq_norm] at h'

/-- The torus projection is Lipschitz for physical displacement, with the physical-to-reduced
coordinate norm. This includes points on opposite sides of a chosen cell seam. -/
theorem dist_twoHoleProjection_le (S : Lattice) (x y : Phys) :
    dist (greenProjection S x) (greenProjection S y) ≤ ‖toCoordCLM S‖ * dist x y := by
  apply (dist_pi_le_iff (mul_nonneg (norm_nonneg (toCoordCLM S)) dist_nonneg)).mpr
  intro a
  change dist ((toCoordCLM S x a : ℝ) : UnitAddCircle) ((toCoordCLM S y a : ℝ) : UnitAddCircle) ≤ _
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ))).trans
    (toCoordCLM_sub_le S x y a)

/-- Distinct fixed physical centres have reduced separation at least a fixed positive
constant divided by the supercell scale, including across periodic seams. -/
theorem eventually_dist_twoHoleProjection_ge (Λ : Lattice) {c R : Phys} (h : c ≠ R) :
    ∃ d > (0:ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      d/(l:ℝ) ≤ dist (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) := by
  obtain ⟨a,ha⟩ : ∃ a : Fin 3, toCoordCLM Λ c a ≠ toCoordCLM Λ R a := by
    by_contra! he
    apply h
    exact (Function.LeftInverse.injective (g := fromCoord Λ) (fromCoord_toCoord Λ)) (funext he)
  let d := |toCoordCLM Λ c a - toCoordCLM Λ R a|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr ha)
  obtain ⟨L₀,hL⟩ := exists_nat_gt (2*d)
  refine ⟨d,hd,L₀,?_⟩
  intro l hl hl₀
  let S := Λ.supercell l hl
  have hpos : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hle : 2*d ≤ (l:ℝ) := hL.le.trans (by exact_mod_cast hl₀)
  have hcoord (z : Phys) : toCoordCLM S z a = (l:ℝ)⁻¹ * toCoordCLM Λ z a := by
    rw [show S = Λ.supercell l hl from rfl, toCoordCLM_supercell]
    rfl
  have hd' : |toCoordCLM S c a - toCoordCLM S R a| = d/(l:ℝ) := by
    rw [hcoord,hcoord, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]
  have half : |toCoordCLM S c a - toCoordCLM S R a| ≤ |(1:ℝ)|/2 := by
    rw [hd', abs_one, div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have eqdist : dist (greenProjection S c a) (greenProjection S R a) = d/(l:ℝ) := by
    change dist ((toCoordCLM S c a : ℝ) : UnitAddCircle) ((toCoordCLM S R a : ℝ) : UnitAddCircle) = _
    rw [dist_eq_norm, ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).2 half, hd']
  exact eqdist ▸ dist_le_pi_dist (greenProjection S c) (greenProjection S R) a

/-- A radial orbital of radius `b`, centered at a tag within `a` of the first
hole centre, is strictly inside its reduced box at radius `2 δ/l`. -/
theorem torusBall_subset_twoHoleBox {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l)
    {c x : Phys} {a b δ : ℝ} (hx : dist x c ≤ a) (hfit : ‖toCoordCLM Λ‖ * (a+b) < 2*δ) :
    torusBall (Λ.supercell l hl) x b ⊆
      ball (greenProjection (Λ.supercell l hl) c) (2*(δ/(l:ℝ))) := by
  rintro z ⟨u,hu,rfl⟩
  have hle := dist_twoHoleProjection_le (Λ.supercell l hl) u c
  rw [toCoordCLM_supercell_norm] at hle
  have hb : dist u x ≤ b := hu
  have hlp : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  apply lt_of_le_of_lt hle
  calc ‖toCoordCLM Λ‖ / (l:ℝ) * dist u c ≤ ‖toCoordCLM Λ‖ / (l:ℝ) * (a+b) :=
        mul_le_mul_of_nonneg_left ((dist_triangle u x c).trans (by linarith)) (by positivity)
       _ = (‖toCoordCLM Λ‖ * (a+b)) / (l:ℝ) := by ring
       _ < (2*δ) / (l:ℝ) := (div_lt_div_iff_of_pos_right hlp).2 hfit
       _ = 2 * (δ / (l:ℝ)) := by ring

/-- Every spectator on the common exterior avoids each ball of an orbital contained
in the corresponding reduced hole. -/
theorem twoHoleSupport_excludes_orbitals {Λ : Lattice} {l n : ℕ} (hl : 1 ≤ l)
    {c R x y : Phys} {a₁ a₂ b₁ b₂ δ : ℝ}
    (hx : dist x c ≤ a₁) (hy : dist y R ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+b₁) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+b₂) < 2*δ)
    {p : TwoColumnIndex n} (hp : p ∈ twoHoleSupport (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (δ/(l:ℝ)) n) (i : Fin n) :
    (p.2.2.2 i).1 ∉ torusBall (Λ.supercell l hl) x b₁ ∧
    (p.2.2.2 i).1 ∉ torusBall (Λ.supercell l hl) y b₂ := by
  constructor
  · intro h
    have hd := mem_ball.mp (torusBall_subset_twoHoleBox hl hx h₁ h)
    rw [dist_comm] at hd
    exact (not_lt_of_ge (hp i).1) hd
  · intro h
    have hd := mem_ball.mp (torusBall_subset_twoHoleBox hl hy h₂ h)
    rw [dist_comm] at hd
    exact (not_lt_of_ge (hp i).2) hd

section TwoPacketTrial

open MeasureTheory

variable {Λ : Lattice} {l n : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

/-- The spin-independent support of one radial orbital with spin. -/
def twoHoleOrbitalSupport (L : Lattice) (x : Phys) (b : ℝ) : Set (Cell × Fin 2) :=
  Prod.fst ⁻¹' torusBall L x b

/-- Separation of the reduced holes makes the translated orbitals disjoint for either spin. -/
theorem disjoint_twoHoleOrbitalSupport {c R x y : Phys} {a₁ a₂ b₁ b₂ δ : ℝ}
    (hx : dist x c ≤ a₁) (hy : dist y R ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+b₁) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+b₂) < 2*δ)
    (hsep : 4*(δ/(l:ℝ)) ≤ dist (greenProjection S c) (greenProjection S R)) :
    Disjoint (twoHoleOrbitalSupport S x b₁) (twoHoleOrbitalSupport S y b₂) := by
  refine Set.disjoint_left.mpr fun p hpx hpy => ?_
  have hx' := mem_ball.mp (torusBall_subset_twoHoleBox hl hx h₁ hpx)
  have hy' := mem_ball.mp (torusBall_subset_twoHoleBox hl hy h₂ hpy)
  have ht := dist_triangle (greenProjection S c) p.1 (greenProjection S R)
  rw [dist_comm (greenProjection S c) p.1] at ht
  linarith

/-- The trial criterion for both normalized fermionic creators follows from the common exterior
domain and the physical chart fit, simultaneously in every level and both held spins. -/
theorem TwoHoleFormDomain.orbitalVacancies {c R x y : Phys} {a₁ a₂ b₁ b₂ δ : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain (greenProjection S c) (greenProjection S R)
      (δ/(l:ℝ)) v) (k : ℕ) (σ τ : Fin 2)
    (hx : dist x c ≤ a₁) (hy : dist y R ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+b₁) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+b₂) < 2*δ) :
    let u : FermionSpace S n := ⟨twoHoleSlice v k σ τ, hv.fermion k σ τ⟩
    VacantSpinHole (twoHoleOrbitalSupport S x b₁) u ∧ VacantSpinHole (twoHoleOrbitalSupport S y b₂) u := by
  intro u
  constructor
  · filter_upwards [hv.slice_exterior k σ τ] with q hq h
    obtain ⟨i,hi⟩ := h
    exact hq fun hp => (twoHoleSupport_excludes_orbitals hl hx hy h₁ h₂ hp i).1 hi
  · filter_upwards [hv.slice_exterior k σ τ] with q hq h
    obtain ⟨i,hi⟩ := h
    exact hq fun hp => (twoHoleSupport_excludes_orbitals hl hx hy h₁ h₂ hp i).2 hi

/-- The isometry of the two creators on every exterior slice. -/
theorem TwoHoleFormDomain.norm_sq_orbitalInsertion {c R x y : Phys} {a₁ a₂ b₁ b₂ δ : ℝ}
    {v : ColumnSpace' S n} (hv : TwoHoleFormDomain (greenProjection S c) (greenProjection S R)
      (δ/(l:ℝ)) v) (k : ℕ) (σ τ : Fin 2)
    (hx : dist x c ≤ a₁) (hy : dist y R ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+b₁) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+b₂) < 2*δ)
    (hsep : 4*(δ/(l:ℝ)) ≤ dist (greenProjection S c) (greenProjection S R))
    (f₁ f₂ : OneMode S)
    (hf₁ : ∀ᵐ z ∂spaceSpinMeasure S, z ∉ twoHoleOrbitalSupport S x b₁ → f₁ z = 0)
    (hf₂ : ∀ᵐ z ∂spaceSpinMeasure S, z ∉ twoHoleOrbitalSupport S y b₂ → f₂ z = 0) :
    let u : FermionSpace S n := ⟨twoHoleSlice v k σ τ, hv.fermion k σ τ⟩
    ‖Spectator.createMode f₁ (Spectator.createMode f₂ u)‖^2 =
      ‖f₁‖^2 * (‖f₂‖^2 * ‖u‖^2) := by
  intro u
  obtain ⟨hv₁,hv₂⟩ := hv.orbitalVacancies k σ τ hx hy h₁ h₂
  exact norm_sq_twoHoleInsertion (disjoint_twoHoleOrbitalSupport hx hy h₁ h₂ hsep) u hv₁ hv₂ f₁ f₂ hf₁ hf₂

end TwoPacketTrial
end ThermalCrystals.Ground
