import ThermalCrystals.Ground.TwoHoleTailPhysicalProfiledPaired

/-! One common plateau radius and common upper bounds for all five
output depths. The actual estimates retain each depth's own constants,
fine form and local graph. -/

noncomputable section

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

private theorem pair_maximum {A : Type} [LinearOrder A] (f : Fin 5 → A) :
    ∃ m, ∀ i, f i ≤ m := by
  obtain ⟨i, _, big⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i, fun j => big j (Finset.mem_univ _)⟩

private theorem pair_radius (f : Fin 5 → ℝ) (pos : ∀ i, 0 < f i)
    {r₀ s₀ : ℝ} (hr : 0 < r₀) (hs : 0 < s₀) :
    ∃ r > (0:ℝ), r ≤ r₀ ∧ r ≤ s₀ ∧ r ≤ 1 ∧ ∀ j, r ≤ f j := by
  obtain ⟨i, _, small⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let r := min (min r₀ s₀) (min 1 (f i))
  have left : r ≤ min r₀ s₀ := min_le_left _ _
  have right : r ≤ min 1 (f i) := min_le_right _ _
  exact ⟨r, lt_min (lt_min hr hs) (lt_min zero_lt_one (pos i)), left.trans (min_le_left _ _),
    left.trans (min_le_right _ _), right.trans (min_le_left _ _),
    fun j => (right.trans (min_le_right _ _)).trans (small j (Finset.mem_univ _))⟩

theorem physical_retained_uniform {Λ : Lattice} (M : NeutralMotif Λ)
    {c R : Phys} (hne : c ≠ R) (j₀ m₀ N K₂ : ℕ) {ε : ℝ}
    {r₀ s₀ qmax : ℝ} (hr₀ : 0 < r₀) (hs₀ : 0 < s₀) (hq : 0 ≤ qmax)
    (hε : 0 < ε) (he : ε < 1/4) (hK₂ : m₀+2+j₀ ≤ K₂) (depth : conormalDepth j₀ m₀ ≤ N) :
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
    ∀ i : ℕ, i ≤ 4 → ∃ P : PhysicalPairProfile top, ∃ Li : ℕ, ∃ E₀ E₁ Csecond : ℝ,
      Ls ≤ P.L ∧ P.L ≤ Li ∧ Li ≤ L ∧
      r ≤ P.t/(2*((top:ℝ)+2)) ∧ r ≤ P.scales.h₀ ∧
      0 ≤ E₀ ∧ E₀ ≤ Eroot ∧ 0 ≤ E₁ ∧ E₁ ≤ Emax ∧ 0 ≤ Csecond ∧ Csecond ≤ Cmax ∧ (1+Cs)*(2*P.D) ≤ Amax ∧
      PhysicalRetainedSections M c R η hη (r_obs+ρ) qmax (δ/(2:ℝ)^i) P j₀ m₀ ε E₀ E₁ Csecond Li := by
  classical
  intro Ny top
  obtain ⟨δ₀, hd₀, select⟩ := physical_paired_profiles M hne top
  refine ⟨δ₀, hd₀, ?_⟩
  intro δ hd small
  obtain ⟨Cs, hCs, Ls, statement, u, hu, cells⟩ := select δ hd small
  choose rad pos selectAt using fun i : Fin 5 => cells i.val (by omega)
  obtain ⟨r, hr, hr₁, hr₂, unit, core⟩ := pair_radius rad pos hr₀ hs₀
  let r_obs := u/4
  have obs : 0 < r_obs := by unfold r_obs; positivity
  refine ⟨Cs, hCs, Ls, statement, r, hr, hr₁, hr₂, unit, r_obs, obs, r_obs, obs, ?_⟩
  intro η ρ hη hρ
  have smear : ρ ≤ u := by unfold r_obs at hρ; linarith only [hρ, hu]
  have inside : r_obs + ρ < u := by unfold r_obs at hρ ⊢; linarith only [hρ, hu]
  have pick (i : Fin 5) : ∃ P : PhysicalPairProfile top, ∃ L : ℕ, ∃ E₀ E C : ℝ,
      Ls ≤ P.L ∧ P.L ≤ L ∧ r ≤ P.t/(2*((top:ℝ)+2)) ∧ r ≤ P.scales.h₀ ∧ 0 ≤ E₀ ∧ 0 ≤ E ∧ 0 ≤ C ∧
      PhysicalRetainedSections M c R η hη (r_obs+ρ) qmax (δ/(2:ℝ)^i.val) P j₀ m₀ ε E₀ E C L := by
    obtain ⟨P, late, rx, ry, data⟩ := selectAt i η hη smear qmax hq (r_obs+ρ) inside
    obtain ⟨L, large, E₀, hE₀, E, hE, C, hC, family⟩ :=
      physical_profiled_retained M c R η hη (r_obs+ρ) qmax (δ/(2:ℝ)^i.val) (by positivity)
        j₀ m₀ N K₂ hε he hK₂ depth P data
    exact ⟨P, L, E₀, E, C, late, large, (core i).trans rx, (core i).trans ry, hE₀, hE, hC, family⟩
  choose P L E₀ E C family using pick
  obtain ⟨cut, cutoff⟩ := pair_maximum L
  obtain ⟨Eroot, hE₀⟩ := pair_maximum E₀
  obtain ⟨Emax, hE⟩ := pair_maximum E
  obtain ⟨Cmax, hC⟩ := pair_maximum C
  obtain ⟨Amax, hA⟩ := pair_maximum (fun i => (1+Cs)*(2*(P i).D))
  refine ⟨max Ls cut, le_max_left _ _, max 0 Eroot, le_max_left _ _, max 0 Emax, le_max_left _ _,
    max 0 Cmax, le_max_left _ _, max 0 Amax, le_max_left _ _, ?_⟩
  intro i hi
  let j : Fin 5 := ⟨i, by omega⟩
  obtain ⟨late, large, rx, ry, e₀, e, hc, paid⟩ := family j
  exact ⟨P j, L j, E₀ j, E j, C j, late, large, (cutoff j).trans (le_max_right _ _),
    rx, ry, e₀, (hE₀ j).trans (le_max_right _ _), e, (hE j).trans (le_max_right _ _), hc,
    (hC j).trans (le_max_right _ _), (hA j).trans (le_max_right _ _), paid⟩

end ThermalCrystals.Ground.GroundCell
