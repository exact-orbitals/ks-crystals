import ThermalCrystals.Ground.OneHoleResidualAnnularComparison

/-! # Translating the fixed-cell graph by the limiting commutator

Only the base and increment need a uniform bound. The commutator
is subtracted again in the graph conclusion, with its original sign.
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary Transport GibbsNonvacuity

theorem translated_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : Set (H × H)} (closed : IsClosed G) (conv : Convex ℝ G)
    {u base inc corr : ℝ → H} {z w : H} {A B : ℝ}
    (hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 z))
    (hw : Tendsto corr (𝓝[>] (0:ℝ)) (𝓝 w))
    (row : ∀ᶠ s in 𝓝[>] (0:ℝ), (u s, base s - inc s - corr s) ∈ G)
    (ha : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖base s‖ ≤ A)
    (hb : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖inc s‖ ≤ B) :
    ∃ F, (z, F - w) ∈ G ∧ ‖F‖ ≤ A + B + 1 := by
  let p : H × H := (0,w)
  let T := (fun x : H × H => x - p) ⁻¹' G
  have ct : IsClosed T := closed.preimage (continuous_id.sub continuous_const)
  have vt : Convex ℝ T := by
    intro x hx y hy a b ha' hb' hab
    change a • x + b • y - p ∈ G
    have hit := conv (show x - p ∈ G from hx) (show y - p ∈ G from hy) ha' hb' hab
    have add : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub, show a • x - a • p + (b • y - b • p) =
      a • x + b • y - (a • p + b • p) by abel, add] at hit
    exact hit
  let v := fun s => base s - inc s - corr s + w
  have mem : ∀ᶠ s in 𝓝[>] (0:ℝ), (u s, v s) ∈ T := by
    filter_upwards [row] with s hs
    change (u s - 0, v s - w) ∈ G
    simpa only [v, sub_zero, add_sub_cancel_right] using hs
  have cap : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖v s‖ ≤ A + B + 1 := by
    filter_upwards [ha, hb, Metric.tendsto_nhds.mp hw 1 zero_lt_one] with s h₁ h₂ h₃
    rw [dist_eq_norm] at h₃
    rw [show v s = base s - inc s - (corr s - w) by dsimp [v]; abel]
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃.le)
  obtain ⟨F, hF, hnorm⟩ := exists_closed_graph_residual_of_tendsto vt ct mem hu cap
  change (z - 0, F - w) ∈ G at hF
  rw [sub_zero] at hF
  exact ⟨F, hF, hnorm⟩

/-- Construct the actual limit column before asking for a uniform bound.
The wider trace lies in the range of the same exterior graph. -/
theorem exists_commutator_limit (hJet : oneHole_trace_jet_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
      let S := Λ.supercell l hl
      let v := oneHoleMaskedTrace E c Z (δ/4) k a
      let m := oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ)
      ∃ w : ColumnSpace S (spectators M l),
        (∀ j σ, columnSlice w j σ = commutatorSlice (cellPoint S c) (δ/(l : ℝ)) v j σ) ∧
        Tendsto (fun s => ∫ X, oneHoleResidualAnnularTest k s X • m X)
          (𝓝[>] (0:ℝ)) (𝓝 w) := by
  obtain ⟨L, limit⟩ := commutator_limit hJet M c ρ_c Z δ hc hδ k
  obtain ⟨_, _, _, _, L', _, _, _, _, _, data⟩ :=
    hJet M c ρ_c Z (δ/4) hc (by positivity) k
  refine ⟨max L L', ?_⟩
  intro l hl hL E a S v m
  let n := spectators M l
  let r := (δ/4)/(l:ℝ)
  let z := cellPoint S c
  have hr : 0 < r := div_pos (by positivity) (Nat.cast_pos.mpr hl)
  have dom := (data l hl (le_of_max_le_right hL) E a).2.1
  have hv : v ∈ range (oneHoleExteriorEmbed S n z r) := by
    rw [range_oneHoleExteriorEmbed]
    refine ⟨dom.fermion, dom.memH1, dom.kin_summable, ?_⟩
    let f := oneHoleFreeCoeff E c Z (δ/4) k a
    filter_upwards [oneHoleSmoothMask_coe S n z r f] with p hp outside
    change oneHoleSmoothMask S n z r f p = 0
    rw [hp, oneHoleSmoothSymbol_eq_zero hr outside, Complex.ofReal_zero, zero_mul]
  obtain ⟨b, hb⟩ := hv
  obtain ⟨T, act⟩ := commutator_operator S n z r (δ/(l:ℝ))
  have read (j : ℕ) (σ : Fin 2) :
      columnSlice (T b) j σ = commutatorSlice z (δ/(l:ℝ)) v j σ := by rw [act, hb]
  exact ⟨T b, read, (limit l hl (le_of_max_le_left hL) E a (T b) read).2⟩

end ThermalCrystals.Ground.AnnularResidual
