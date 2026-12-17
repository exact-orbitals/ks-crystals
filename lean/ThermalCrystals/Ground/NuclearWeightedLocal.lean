import ThermalCrystals.Ground.NuclearModulusLocal

/-! A single modulus at the receiver centre for the weighted second traces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private selected_norm_modulus from ThermalCrystals.Ground.NuclearModulusLocal

private theorem gauge_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t C ε : ℝ} (u v : H) (h : ‖u‖ ≤ C) (he : ‖u-v‖ ≤ ε/2)
    (ht : ‖t-1‖*C < ε/2) : ‖t • u - v‖ ≤ ε := by
  rw [show t • u - v = (t-1) • u + (u-v) by rw [sub_smul,one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  exact (add_le_add ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ht.le)
    he).trans_eq (add_halves ε)

set_option maxHeartbeats 800000 in
theorem nuclearTrace_weighted (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    {ρ Z σ ζ δ r : ℝ} (hc : OneHoleCentre M c ρ Z)
    (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hδ : 0 < δ) (hσδ : 64 * σ ^ 2 ≤ 40 * δ ^ 2)
    (hr : 0 < r) (hρ : 2 * r ≤ ρ) (hcut : 2 * r ≤ oneHolePhysRadius Λ σ) (d : ℕ)
    (G : GroundSequence M) (two : ∀ j, 2 ≤ M.q * G.size j ^ 3)
    {b : ℝ} (hb : b ≤ 3 * r / 2)
    (hchart : ∀ᶠ j in atTop,
      let S := Λ.supercell (G.size j) (G.size_pos j)
      let R := crystalNucleus M p
      ‖toCoordCLM S‖ * b < 1 / 2 ∧ ‖toCoordCLM S‖ * b < δ / (G.size j : ℝ) ∧
      ∀ y : Phys, ‖y‖ < b →
        holeFactor (cellPoint S c) (σ / (G.size j : ℝ)) (cellPoint S (R+y)) = 1)
    (hb0 : 0 < b) :
    ∀ ε > (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ j in atTop, ∀ i : Fin (2*d+1),
      ∀ y ∈ ball (0 : Phys) a,
        let u := (G.ensemble j).twoHoleSecondTrace (two j) c (crystalNucleus M p) Z ζ δ d i
        ‖Real.exp (ζ * ‖y‖) • u y - u 0‖ ≤ ε := by
  intro ε hε
  obtain ⟨L, trace⟩ := secondTrace_of_nuclearJet jet h4 M c p hc hσ hζ hδ hσδ hr hρ hcut d
  obtain ⟨K, L', _, data⟩ := h4 M c ρ Z σ r hc hσ hr hρ hcut d
  obtain ⟨τ, hτ, close⟩ := selected_norm_modulus Λ K (half_pos hε)
  obtain ⟨C,hC,bound⟩ := spectatorPointValue_physical_sup Λ (t := 7/4) (by norm_num)
  let f := fun y : Phys => ‖Real.exp (ζ * ‖y‖) - 1‖ * (C * Real.sqrt K)
  have hf : Continuous f :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
      continuous_const).norm.mul continuous_const
  have h0 : f 0 < ε/2 := by simpa [f] using half_pos hε
  obtain ⟨a, ha, hsmall⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (gt_mem_nhds h0))
  refine ⟨min b (min τ a), lt_min hb0 (lt_min hτ ha), ?_⟩
  filter_upwards [hchart, G.size_tendsto.eventually_ge_atTop L,
    G.size_tendsto.eventually_ge_atTop L'] with j hj late late'
  intro i y hy u
  obtain ⟨yb,yta⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hy)
  obtain ⟨yt,ya⟩ := lt_min_iff.mp yta
  let S := Λ.supercell (G.size j) (G.size_pos j)
  let R := crystalNucleus M p
  let E := G.ensemble j
  let v := oneHoleMaskedTrace E c Z σ d i
  let hn := GroundCell.spectators_eq_succ (M := M) (l := G.size j) (two j)
  have h := data _ (G.size_pos j) late' E hn i p
  have heq := (trace _ (G.size_pos j) late E (two j) i hb hj.1 hj.2.1 hj.2.2).1
  have diff := close (G.size_pos j) hn hr R v h.1 h.2.1 y 0
    (by rw [dist_comm,dist_zero_right]; exact yt)
  have weighted := (summable_columnSpectatorCoeff_iff_s3aCutoff S hn hr (7/4) R v).mp h.1
  have normK := (mul_physicalSpectatorSobolevNormSq_columnSpectatorCoeff S hn hr
    (7/4) R v).ge.trans h.2.1
  have sup := (bound (G.size_pos j) _ weighted (R+y)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt normK) hC)
  have contract (x) : ‖E.twoHolePhysicalSmoothMask c R δ x‖ ≤ ‖x‖ :=
    ((E.twoHolePhysicalSmoothMask c R δ).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_twoHoleSmoothMask_le _ _ _ _ _))
  have hx : f y < ε/2 := hsmall (mem_ball_zero_iff.mpr ya)
  refine gauge_error (u y) (u 0) ?_ ?_ hx
  · unfold u
    rw [heq y (mem_ball_zero_iff.mpr yb)]
    exact (contract _).trans sup
  · unfold u
    rw [heq y (mem_ball_zero_iff.mpr yb), heq 0 (mem_ball_self hb0), ← map_sub]
    exact (contract _).trans diff

end ThermalCrystals.Ground
