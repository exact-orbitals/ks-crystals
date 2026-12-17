import ThermalCrystals.Ground.TwoHoleTailPhysicalJointRestrict
import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Uniform
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! Select the physical statement form and both families at one
radius. The trace and the projected price precede the late cell.
The charge bridges rewrite the two reduced site charges to the
fixed charges of the original lattice. -/

noncomputable section

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain

theorem physical_joint_uniform {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) {r₀ s₀ : ℝ}
    (centre : TwoHoleCentreData M c p_R r₀ s₀) (m₀ j₀ : ℕ) {qmax ε : ℝ}
    (hq : 0 ≤ qmax) (hε : 0 < ε) (he : ε < 1/4) :
    let R := crystalNucleus M p_R
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ r > (0:ℝ), r ≤ min r₀ 1 ∧ r ≤ s₀ ∧ ∃ ρ₀ > (0:ℝ), ∃ r_obs > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
    ∃ Cs ≥ (0:ℝ), ∃ L : ℕ, ∃ price ≥ (0:ℝ), ∃ Ctrace ≥ (0:ℝ),
    ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3),
      ∃ (green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
        (Qs : Γ.NormingExteriorForm (Nat.sub_add_cancel hn).symm green (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) ((δ/2)/(l:ℝ)) Cs),
        PhysicalJointOutput Qs.evaluation (fun k i p q z => Γ.twoHoleDepthSmoothMask c R δ i
          (Γ.twoHoleWeightMul η c R (centreCharge M c) (M.charge p_R.1) (r_obs+ρ) p q
            (Γ.twoHoleGaugedAngularTail hn c R (M.charge p_R.1) k z)))
          m₀ j₀ qmax ε r r price ∧
        TailPlateauT3 (fun z => Γ.twoHoleDepthSmoothMask c R δ 0
          (Γ.twoHoleAngularTail hn c R (m₀+1) z)) r r ((m₀:ℝ)+1-ε) Ctrace := by
  intro R
  let j := max 1 j₀
  obtain ⟨δ₀, pos, select⟩ := physical_retained_uniform_t3 M p_R centre.ne_centre.symm
    j m₀ (conormalDepth j m₀) (m₀+2+j) (le_max_left _ _) centre.r₀_pos centre.s₀_pos
    hq hε he le_rfl le_rfl
  refine ⟨δ₀, pos, ?_⟩
  intro δ hd narrow
  obtain ⟨Cs, cs, Ls, statement, r, hr, rx, sy, unit, ρ₀, hρ₀, r_obs, obs, profiles⟩ :=
    select δ hd narrow
  refine ⟨r, hr, le_min rx unit, sy, ρ₀, hρ₀, r_obs, obs, ?_⟩
  intro η ρ hη hρ
  obtain ⟨L, late, Eroot, hroot, Emax, _, Cmax, _, Amax, _, Ctrace, htrace, depths, trace⟩ :=
    profiles η hη hρ
  let price := max 1 Amax * physicalOutputCap Eroot Emax Cmax
  have budget : 0 ≤ physicalOutputCap Eroot Emax Cmax := hroot.trans (le_max_left _ _)
  have hp : 0 ≤ price := mul_nonneg (zero_le_one.trans (le_max_left _ _)) budget
  refine ⟨Cs, cs, L, price, hp, Ctrace, htrace, ?_⟩
  intro l hlL hl Γ hn
  obtain ⟨green⟩ := green_local_regular green_euclidean_regularity Γ.cell.green_eq
  obtain ⟨Qs⟩ := statement l hl (late.trans hlL) Γ (Nat.sub_add_cancel hn).symm green
  refine ⟨green, Qs, ?_, trace l hlL hl Γ hn green⟩
  have paid := Γ.physical_joint_payment hn green c R η hη (r_obs+ρ) hd cs Qs hlL hε he depths
  rw [← twoHoleSiteCharge_greenProjection M l hl c,
    ← twoHoleSiteCharge_greenProjection_nucleus M l hl p_R]
  exact PhysicalJointOutput.restrict paid (le_max_right 1 j₀)

end ThermalCrystals.Ground.GroundCell
