import ThermalCrystals.Ground.TwoHoleGreenAverage

/-! # Nearest physical representatives for the supercell Green field -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace ThermalCrystals.Ground

open private greenFromCoord greenFromCoord_apply greenProjection_openQuotient greenProjection_supercell
  greenProjection_eq_zero_iff greenProjection_sub greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

/-- Physical Voronoi cell of the lattice origin, including the faces where the nearest
periodic representative is not unique. -/
def twoHoleVoronoi (Λ : Lattice) : Set Phys :=
  ⋂ m : Fin 3 → ℤ, {u | ‖u‖ ≤ ‖u - greenLatticeVector Λ m‖}

theorem isClosed_twoHoleVoronoi (Λ : Lattice) : IsClosed (twoHoleVoronoi Λ) :=
  isClosed_iInter fun _ => isClosed_le continuous_norm ((continuous_id.sub continuous_const).norm)

theorem twoHoleVoronoi_offPole (Λ : Lattice) {u : Phys} (hu : u ∈ twoHoleVoronoi Λ) (hne : u ≠ 0) :
    u ∈ greenOffPole Λ := by
  intro hp
  obtain ⟨m, hm⟩ := (greenProjection_eq_zero_iff Λ u).mp hp
  have h := Set.mem_iInter.mp hu m
  change ‖u‖ ≤ ‖u-greenLatticeVector Λ m‖ at h
  simp [hm, hne] at h

/-- A compact subset of the primitive punctured torus in physical coordinates. -/
theorem isCompact_twoHoleVoronoi_annulus (Λ : Lattice) (B δ : ℝ) :
    IsCompact ((closedBall (0:Phys) B ∩ twoHoleVoronoi Λ) \ ball 0 δ) :=
  ((isCompact_closedBall _ _).inter_right (isClosed_twoHoleVoronoi Λ)).diff isOpen_ball

private theorem bounded_lift (Λ : Lattice) (θ : Cell) :
    ∃ v : Phys, greenProjection Λ v = θ ∧ ‖v‖ ≤ ‖greenFromCoord Λ‖ := by
  let u (i : Fin 3) : ℝ := AddCircle.equivIoc 1 (-(1/2:ℝ)) (θ i)
  have hu : ‖u‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    have hb := (AddCircle.equivIoc 1 (-(1/2:ℝ)) (θ i)).property
    change -(1/2:ℝ) < u i ∧ u i ≤ -(1/2:ℝ)+1 at hb
    change |u i| ≤ 1
    rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  refine ⟨greenFromCoord Λ u, ?_, ((greenFromCoord Λ).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)⟩
  rw [greenFromCoord_apply]
  change toCell (toCoord Λ (fromCoord Λ u)) = θ
  rw [toCoord_fromCoord]
  funext i
  exact AddCircle.coe_equivIoc

/-- A minimum-length lift can be chosen in one fixed bounded subset of the primitive
Voronoi cell, uniformly for every reduced point and after any supercell dilation. -/
theorem twoHole_nearest_lifts (Λ : Lattice) :
    ∃ B ≥ (0:ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) (θ : Cell),
      ∃ u ∈ closedBall (0:Phys) B ∩ twoHoleVoronoi Λ,
        greenProjection Λ u = θ ∧ greenProjection (Λ.supercell l hl) ((l:ℝ) • u) = θ ∧
        TorusDistGe (Λ.supercell l hl) ‖(l:ℝ) • u‖ θ := by
  refine ⟨_, norm_nonneg (greenFromCoord Λ), ?_⟩
  intro l hl θ
  let K := closedBall (0:Phys) ‖greenFromCoord Λ‖ ∩ (greenProjection Λ) ⁻¹' {θ}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_singleton.preimage (greenProjection_openQuotient Λ).continuous)
  obtain ⟨v,hv,hvb⟩ := bounded_lift Λ θ
  have hn : K.Nonempty := ⟨v, mem_closedBall_zero_iff.mpr hvb, hv⟩
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hn continuous_norm.continuousOn
  have g : greenProjection Λ u = θ := hu.2
  have best (v : Phys) (hv : greenProjection Λ v = θ) : ‖u‖ ≤ ‖v‖ := by
    by_cases h : ‖v‖ ≤ ‖greenFromCoord Λ‖
    · exact hmin ⟨mem_closedBall_zero_iff.mpr h, hv⟩
    · exact (mem_closedBall_zero_iff.mp hu.1).trans (le_of_not_ge h)
  have cell : u ∈ twoHoleVoronoi Λ := by
    apply Set.mem_iInter.mpr
    intro m
    apply best
    rw [greenProjection_sub, (greenProjection_eq_zero_iff _ _).2 ⟨m, rfl⟩, sub_zero, g]
  have L : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  refine ⟨u, ⟨hu.1, cell⟩, g, ?_, ?_⟩
  · rwa [greenProjection_supercell, smul_smul, inv_mul_cancel₀ L.ne', one_smul]
  · intro w hw
    rw [greenProjection_supercell] at hw
    have h := best _ hw
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr L).le, ← div_eq_inv_mul, le_div_iff₀ L] at h
    simpa [norm_smul, Real.norm_of_nonneg L.le, mul_comm] using h

/-- Translating a nearest-lift bound by a small physical displacement erodes its
clearance by at most the length of the displacement. -/
theorem twoHole_clearance_near {S : Lattice} {x : Phys} {r : ℝ}
    (h : TorusDistGe S ‖x‖ (greenProjection S x)) (hr : r < ‖x‖) :
    ∀ᶠ y in 𝓝 x, TorusDistGe S r (greenProjection S y) := by
  filter_upwards [ball_mem_nhds x (sub_pos.mpr hr)] with y hy
  intro z hz
  have heq : greenProjection S (z-(y-x)) = greenProjection S x := by
    rw [greenProjection_sub, greenProjection_sub, hz]; abel
  have hnorm := h _ heq
  rw [mem_ball, dist_eq_norm] at hy
  linarith [norm_sub_le z (y-x)]

end ThermalCrystals.Ground
