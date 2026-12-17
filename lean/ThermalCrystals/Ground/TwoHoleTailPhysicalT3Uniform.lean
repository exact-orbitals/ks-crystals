import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Selected
import ThermalCrystals.Ground.TwoHoleTailPhysicalPairedUniform

/-! Preserve all five depth profiles while attaching T3 at the
same radius, smear and cell threshold. Use an x allowance at least
one for the dilation, including when the requested allowance is zero. -/

noncomputable section
namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic ColumnEngine TransverseDomain

theorem physical_retained_uniform_t3 {Λ : Lattice} (M : NeutralMotif Λ)
    {c : Phys} (p_R : (_ : M.Site) × (Fin 3 → ℤ)) (hne : c ≠ crystalNucleus M p_R)
    (j₀ m₀ N K₂ : ℕ) (one : 1 ≤ j₀) {ε : ℝ}
    {r₀ s₀ qmax : ℝ} (hr₀ : 0 < r₀) (hs₀ : 0 < s₀) (hq : 0 ≤ qmax)
    (hε : 0 < ε) (he : ε < 1/4) (hK₂ : m₀+2+j₀ ≤ K₂) (depth : conormalDepth j₀ m₀ ≤ N) :
    let R := crystalNucleus M p_R
    let Ny := N+1+conormalDepth j₀ m₀
    let top := 2*(Ny+1+conormalDepth j₀ m₀)+4
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ Cs ≥ (0:ℝ), ∃ Ls : ℕ,
    (∀ l (hl : 1 ≤ l), Ls ≤ l → ∀ (Γ : GroundCell M l hl) {n : ℕ}
      (hN : M.q*l^3 = n+2) (gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
      Nonempty (Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c)
        (greenProjection (Λ.supercell l hl) R) ((δ/2)/(l:ℝ)) Cs)) ∧
    ∃ r > (0:ℝ), r ≤ r₀ ∧ r ≤ s₀ ∧ r ≤ 1 ∧ ∃ ρ₀ > (0:ℝ), ∃ r_obs > (0:ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ ρ₀ →
    ∃ L ≥ Ls, ∃ Eroot ≥ (0:ℝ), ∃ Emax ≥ (0:ℝ), ∃ Cmax ≥ (0:ℝ), ∃ Amax ≥ (0:ℝ),
    ∃ Ctrace ≥ (0:ℝ),
    (∀ i : ℕ, i ≤ 4 → ∃ P : PhysicalPairProfile top, ∃ Li : ℕ, ∃ E₀ E₁ Csecond : ℝ,
      Ls ≤ P.L ∧ P.L ≤ Li ∧ Li ≤ L ∧
      r ≤ P.t/(2*((top:ℝ)+2)) ∧ r ≤ P.scales.h₀ ∧
      0 ≤ E₀ ∧ E₀ ≤ Eroot ∧ 0 ≤ E₁ ∧ E₁ ≤ Emax ∧ 0 ≤ Csecond ∧ Csecond ≤ Cmax ∧ (1+Cs)*(2*P.D) ≤ Amax ∧
      PhysicalRetainedSections M c R η hη (r_obs+ρ) qmax (δ/(2:ℝ)^i) P j₀ m₀ ε E₀ E₁ Csecond Li) ∧
    ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
      (_ : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
      TailPlateauT3 (fun z => Γ.twoHoleDepthSmoothMask c R δ 0
        (Γ.twoHoleAngularTail hn c R (m₀+1) z)) r r ((m₀:ℝ)+1-ε) Ctrace := by
  intro R Ny top
  obtain ⟨δ₀, pos, select⟩ :=
    physical_retained_uniform M hne j₀ m₀ N K₂ hr₀ hs₀ hq hε he hK₂ depth
  refine ⟨δ₀, pos, ?_⟩
  intro δ hd narrow
  obtain ⟨Cs, cs, Ls, statement, r, hr, rx, sy, small, ρ₀, hρ₀, r_obs, obs, profiles⟩ :=
    select δ hd narrow
  refine ⟨Cs, cs, Ls, statement, r, hr, rx, sy, small, ρ₀, hρ₀, r_obs, obs, ?_⟩
  intro η ρ hη hρ
  obtain ⟨L, late, Eroot, hroot, Emax, hmax, Cmax, cmax, Amax, amax, allDepths⟩ :=
    profiles η hη hρ
  obtain ⟨A, ha, trace⟩ :=
    physical_t3_price_trace m₀ (M.charge p_R.1) hr he hroot hmax cmax
  refine ⟨L, late, Eroot, hroot, Emax, hmax, Cmax, cmax, Amax, amax, A, ha, allDepths, ?_⟩
  obtain ⟨P, Li, E₀, E₁, C, _, _, hi, core, inside, e₀, h₀, e₁, h₁, hc, ce, _, family⟩ :=
    allDepths 0 (Nat.zero_le _)
  rw [pow_zero, div_one] at family
  have budget : 1 ≤ top := by unfold top; omega
  intro l hlL hl Γ hn green
  exact Γ.physical_t3_of_retained hn green c p_R η hη (r_obs+ρ) hq hd budget one
    (hi.trans hlL) P hε he small core inside e₀ h₀ e₁ h₁ hc ce trace family

end ThermalCrystals.Ground.GroundCell
