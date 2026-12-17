import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.TransportNuclearPotential

/-!
# Uniform geometry for an off-centre one-hole nuclear chart

The frozen chart condition applies to all periodic copies of each motif site. Away from the
projected hole centre, it therefore bounds every physical lift of the torus displacement,
not just the chosen displacement between the two representatives.
-/

noncomputable section

open Set Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private greenProjection_add greenProjection_eq_zero_iff from
  ThermalCrystals.GreenLocalRepresentative
open private greenLatticeVector_add greenLatticeVector_supercell from
  ThermalCrystals.Ground.TransportNuclearPotential

/-- Two representatives of the same supercell point give the same projected chart ball.
This is the complementary case to off-centre clearance and retains the full physical radius. -/
theorem oneHoleNuclear_projected_ball_eq_of_projection_eq (S : Lattice) {c R : Phys} (r : ℝ)
    (h : greenProjection S c = greenProjection S R) :
    radialCoreBall S c r = radialCoreBall S R r := by
  have subset (x y : Phys) (hxy : greenProjection S x = greenProjection S y) :
      radialCoreBall S x r ⊆ radialCoreBall S y r := by
    rintro θ ⟨z, hz, rfl⟩
    refine ⟨y + (z - x), ?_, ?_⟩
    · rw [mem_closedBall_iff_norm, add_sub_cancel_left]
      exact mem_closedBall_iff_norm.mp hz
    · change greenProjection S (y + (z - x)) = greenProjection S z
      rw [greenProjection_add, greenProjection_sub, ← hxy]
      abel
  exact (subset c R h).antisymm (subset R c h.symm)

private theorem oneHoleNuclear_supercell_period_is_primitive_vector {Λ : Lattice}
    {l : ℕ} (hl : 1 ≤ l) (m : Fin 3 → ℤ) :
    greenLatticeVector (Λ.supercell l hl) m =
      greenLatticeVector Λ (fun i => (l : ℤ) * m i) := by
  rw [greenLatticeVector_supercell]
  have h : (fun i => ((((l : ℤ) * m i : ℤ)) : ℝ)) =
      (l : ℝ) • (fun i => (m i : ℝ)) := by
    funext i
    simp
  simp only [greenLatticeVector, h, fromCoord, Matrix.mulVec_smul]
  rfl

/-- The same crystal nucleus shifted by a supercell lattice vector is still a nucleus of `M`. -/
private theorem oneHoleNuclear_shift_nucleus {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) (p : (_ : M.Site) × (Fin 3 → ℤ)) (m : Fin 3 → ℤ) :
    crystalNucleus M ⟨p.1, p.2 + (fun i => (l : ℤ) * m i)⟩ =
      crystalNucleus M p + greenLatticeVector (Λ.supercell l hl) m := by
  rw [oneHoleNuclear_supercell_period_is_primitive_vector hl m]
  change M.site p.1 + greenLatticeVector Λ (p.2 + fun i => (l : ℤ) * m i) =
    (M.site p.1 + greenLatticeVector Λ p.2) + greenLatticeVector Λ (fun i => (l : ℤ) * m i)
  rw [greenLatticeVector_add, add_assoc]

/-- Every torus lift of the displacement to an off-centre nucleus stays at least `4*ρ_c`
from the hole centre. Distinct physical representatives may project to the same centre,
so the separation hypothesis is stated on the supercell torus. -/
theorem oneHoleNuclear_offCentre_torus_clearance {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) {c : Phys} {ρ_c Z : ℝ} (hc : OneHoleCentre M c ρ_c Z)
    (p : (_ : M.Site) × (Fin 3 → ℤ))
    (hp : greenProjection (Λ.supercell l hl) (crystalNucleus M p) ≠
      greenProjection (Λ.supercell l hl) c) :
    TorusDistGe (Λ.supercell l hl) (4 * ρ_c)
      (greenProjection (Λ.supercell l hl) c - greenProjection (Λ.supercell l hl) (crystalNucleus M p)) := by
  intro v hv
  let S := Λ.supercell l hl
  let R := crystalNucleus M p
  have hperiod : greenProjection S (c - v - R) = 0 := by
    rw [greenProjection_sub, greenProjection_sub, hv]
    change greenProjection S c - (greenProjection S c - greenProjection S R) - greenProjection S R = 0
    abel
  obtain ⟨m, hm⟩ := (greenProjection_eq_zero_iff S (c - v - R)).mp hperiod
  let q : (_ : M.Site) × (Fin 3 → ℤ) := ⟨p.1, p.2 + (fun i => (l : ℤ) * m i)⟩
  have hq : crystalNucleus M q = c - v := by
    change crystalNucleus M ⟨p.1, p.2 + (fun i => (l : ℤ) * m i)⟩ = _
    rw [oneHoleNuclear_shift_nucleus M hl p m, hm]
    change R + (c - v - R) = c - v
    abel
  have hne : crystalNucleus M q ≠ c := by
    intro he
    have hcproj : greenProjection S (c - v) = greenProjection S c := congrArg _ (hq.symm.trans he)
    rw [greenProjection_sub, hv] at hcproj
    apply hp
    change greenProjection S R = greenProjection S c
    calc
      _ = greenProjection S c - (greenProjection S c - greenProjection S R) := by abel
      _ = _ := hcproj
  have hdist := (hc.separated q).resolve_left hne
  rw [hq, show c - (c - v) = v by abel] at hdist
  exact hdist

/-- A packet in the hole and the off-centre nuclear patch are disjoint after projection,
provided their radii add to less than the frozen clearance. The statement covers every
supercell translate of the nuclear chart without imposing a size cutoff on its representative. -/
theorem oneHoleNuclear_packet_patch_disjoint {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) {c : Phys} {ρ_c Z b r : ℝ} (hc : OneHoleCentre M c ρ_c Z)
    (p : (_ : M.Site) × (Fin 3 → ℤ))
    (hp : greenProjection (Λ.supercell l hl) (crystalNucleus M p) ≠
      greenProjection (Λ.supercell l hl) c) (hbr : b + r < 4 * ρ_c) :
    Disjoint (radialCoreBall (Λ.supercell l hl) c b)
      (radialCoreBall (Λ.supercell l hl) (crystalNucleus M p) r) := by
  let S := Λ.supercell l hl
  let R := crystalNucleus M p
  refine Set.disjoint_left.mpr ?_
  rintro θ ⟨x, hx, hxθ⟩ ⟨y, hy, hyθ⟩
  have heq : greenProjection S x = greenProjection S y := hxθ.trans hyθ.symm
  have hproj : greenProjection S ((c - x) + (y - R)) = greenProjection S c - greenProjection S R := by
    rw [greenProjection_add, greenProjection_sub, greenProjection_sub, heq]
    abel
  have hsep := oneHoleNuclear_offCentre_torus_clearance M hl hc p hp _ hproj
  have hx' : ‖c - x‖ ≤ b := by rwa [norm_sub_rev, ← dist_eq_norm]
  have hy' : ‖y - R‖ ≤ r := by rwa [← dist_eq_norm]
  exact (not_lt_of_ge (hsep.trans ((norm_add_le _ _).trans (add_le_add hx' hy')))) hbr

end ThermalCrystals.Ground
