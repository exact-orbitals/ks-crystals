import ThermalCrystals.Ground.HarmonicTangent.DenseTests

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

lemma pairForm_cauchy_of_family {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ} (hF : TangentData F ℓ)
    {σ : ℕ → ℕ} {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h)
    (hlim : ∀ N a b, ∃ L : ℂ, Tendsto
      (fun k => pairForm (F (σ k)) (testFamily N a) (testFamily N b)) atTop (𝓝 L)) :
    CauchySeq (fun k => pairForm (F (σ k)) φ h) := by
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨S, hS⟩ := hh.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨N, hN⟩ := exists_nat_ge (max R S)
  have hφN : tsupport φ ⊆ Metric.closedBall 0 (N : ℝ) := hR.trans
    (Metric.closedBall_subset_closedBall ((le_max_left _ _).trans hN))
  have hhN : tsupport h ⊆ Metric.closedBall 0 (N : ℝ) := hS.trans
    (Metric.closedBall_subset_closedBall ((le_max_right _ _).trans hN))
  obtain ⟨C₀, hC₀⟩ := pairForm_bound_of_grow hF (N : ℝ)
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (i : ℕ) (ψ χ : Space → ℂ) (hψ : IsTest ψ) (hχ : IsTest χ)
      (hψs : tsupport ψ ⊆ Metric.closedBall 0 (N : ℝ))
      (hχs : tsupport χ ⊆ Metric.closedBall 0 (N : ℝ)) :
      ‖pairForm (F i) ψ χ‖ ≤ C * (eLpNorm ψ 2 volume).toReal * (eLpNorm χ 2 volume).toReal := by
    exact (hC₀ i ψ χ hψ hχ hψs hχs).trans (by
      gcongr
      exact le_max_left _ _)
  have hfamsub (a : ℕ) : tsupport (φ - testFamily N a) ⊆ Metric.closedBall 0 (N : ℝ) :=
    (tsupport_sub _ _).trans (union_subset hφN (testFamily_support N a))
  have hfamsub' (b : ℕ) : tsupport (h - testFamily N b) ⊆ Metric.closedBall 0 (N : ℝ) :=
    (tsupport_sub _ _).trans (union_subset hhN (testFamily_support N b))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let Qφ := 32 * (C + 1) * ((eLpNorm h 2 volume).toReal + 1)
  let eφ := ε / Qφ
  have hQφ : 0 < Qφ := by dsimp [Qφ]; positivity
  have heφ : 0 < eφ := div_pos hε hQφ
  obtain ⟨a, ha⟩ := exists_testFamily_approx hφ N hφN heφ
  let Qh' := 32 * (C + 1) * ((eLpNorm (testFamily N a) 2 volume).toReal + 1)
  let eh := ε / Qh'
  have hQh : 0 < Qh' := by dsimp [Qh']; positivity
  have heh : 0 < eh := div_pos hε hQh
  obtain ⟨b, hb⟩ := exists_testFamily_approx hh N hhN heh
  obtain ⟨L, hL⟩ := hlim N a b
  have hev : ∀ᶠ k in atTop, dist (pairForm (F (σ k)) (testFamily N a) (testFamily N b)) L < ε / 4 :=
    (Metric.tendsto_nhds.mp hL) (ε / 4) (by positivity)
  obtain ⟨K, hK⟩ := hev.exists_forall_of_atTop
  have approx_le (i : ℕ) : dist (pairForm (F (σ i)) φ h)
      (pairForm (F (σ i)) (testFamily N a) (testFamily N b)) ≤
      C * (eLpNorm (φ - testFamily N a) 2 volume).toReal * (eLpNorm h 2 volume).toReal +
      C * (eLpNorm (testFamily N a) 2 volume).toReal *
        (eLpNorm (h - testFamily N b) 2 volume).toReal := by
    rw [dist_eq_norm]
    have hid : pairForm (F (σ i)) φ h - pairForm (F (σ i)) (testFamily N a) (testFamily N b) =
        pairForm (F (σ i)) (φ - testFamily N a) h +
        pairForm (F (σ i)) (testFamily N a) (h - testFamily N b) := by
      rw [pairForm_sub_left _ _ _ _ (integrable_test_smul hF _ hφ)
        (integrable_test_smul hF _ (testFamily_isTest N a)),
        pairForm_sub_right _ _ _ _ (integrable_test_smul hF _ hh)
        (integrable_test_smul hF _ (testFamily_isTest N b))]
      ring
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add
      (hbound _ _ _ (hφ.sub (testFamily_isTest N a)) hh (hfamsub a) hhN)
      (hbound _ _ _ (testFamily_isTest N a) (hh.sub (testFamily_isTest N b))
        (testFamily_support N a) (hfamsub' b)))
  refine ⟨K, fun m hm n hn => ?_⟩
  calc
    dist (pairForm (F (σ m)) φ h) (pairForm (F (σ n)) φ h) ≤
        dist (pairForm (F (σ m)) φ h)
          (pairForm (F (σ m)) (testFamily N a) (testFamily N b)) +
        dist (pairForm (F (σ m)) (testFamily N a) (testFamily N b))
          (pairForm (F (σ n)) (testFamily N a) (testFamily N b)) +
        dist (pairForm (F (σ n)) (testFamily N a) (testFamily N b))
          (pairForm (F (σ n)) φ h) := dist_triangle4 _ _ _ _
    _ < ε := by
      have hm' := hK m hm
      have hn' := hK n hn
      have hn'' : dist L (pairForm (F (σ n)) (testFamily N a) (testFamily N b)) < ε / 4 := by
        rwa [dist_comm]
      have hmid : dist (pairForm (F (σ m)) (testFamily N a) (testFamily N b))
          (pairForm (F (σ n)) (testFamily N a) (testFamily N b)) < ε / 2 :=
        (dist_triangle _ L _).trans_lt (add_lt_add hm' hn'') |>.trans_eq (by ring)
      have heφbound : C * (ε / Qφ) * (eLpNorm h 2 volume).toReal < ε / 32 := by
        rw [show C * (ε / Qφ) * (eLpNorm h 2 volume).toReal =
          (C * (eLpNorm h 2 volume).toReal * ε) / Qφ by ring]
        apply (div_lt_iff₀ hQφ).2
        dsimp [Qφ]
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm h 2 volume)]
      have hehbound : C * (eLpNorm (testFamily N a) 2 volume).toReal * (ε / Qh') < ε / 32 := by
        rw [show C * (eLpNorm (testFamily N a) 2 volume).toReal * (ε / Qh') =
          (C * (eLpNorm (testFamily N a) 2 volume).toReal * ε) / Qh' by ring]
        apply (div_lt_iff₀ hQh).2
        dsimp [Qh']
        nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (testFamily N a) 2 volume)]
      have ham : dist (pairForm (F (σ m)) φ h)
          (pairForm (F (σ m)) (testFamily N a) (testFamily N b)) < ε / 16 := by
        apply (approx_le m).trans_lt
        have hmono : C * (eLpNorm (φ - testFamily N a) 2 volume).toReal *
            (eLpNorm h 2 volume).toReal + C * (eLpNorm (testFamily N a) 2 volume).toReal *
            (eLpNorm (h - testFamily N b) 2 volume).toReal ≤
            C * eφ * (eLpNorm h 2 volume).toReal +
            C * (eLpNorm (testFamily N a) 2 volume).toReal * eh := by
          gcongr
        apply hmono.trans_lt
        dsimp [eφ, eh]
        linarith
      have han : dist (pairForm (F (σ n)) (testFamily N a) (testFamily N b))
          (pairForm (F (σ n)) φ h) < ε / 16 := by
        rw [dist_comm]
        apply (approx_le n).trans_lt
        have hmono : C * (eLpNorm (φ - testFamily N a) 2 volume).toReal *
            (eLpNorm h 2 volume).toReal + C * (eLpNorm (testFamily N a) 2 volume).toReal *
            (eLpNorm (h - testFamily N b) 2 volume).toReal ≤
            C * eφ * (eLpNorm h 2 volume).toReal +
            C * (eLpNorm (testFamily N a) 2 volume).toReal * eh := by
          gcongr
        apply hmono.trans_lt
        dsimp [eφ, eh]
        linarith
      linarith

lemma pairForm_tendsto_of_family {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ} (hF : TangentData F ℓ)
    {σ : ℕ → ℕ} {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h)
    (hlim : ∀ N a b, ∃ L : ℂ, Tendsto
      (fun k => pairForm (F (σ k)) (testFamily N a) (testFamily N b)) atTop (𝓝 L)) :
    Tendsto (fun k => pairForm (F (σ k)) φ h) atTop
      (𝓝 (limUnder atTop (fun k => pairForm (F (σ k)) φ h))) :=
  (pairForm_cauchy_of_family hF hφ hh hlim).tendsto_limUnder

theorem exists_tangent_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ} (hF : TangentData F ℓ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Λ : (Space → ℂ) → (Space → ℂ) → ℂ, IsTangentForm Λ ∧
      ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)) := by
  classical
  choose C hC using fun N : ℕ => pairForm_bound_of_grow hF (N : ℝ)
  let D : ℕ → ℝ := fun N => max (C N) 0
  have hD (N : ℕ) : 0 ≤ D N := le_max_right _ _
  have hbound (N : ℕ) (i : ℕ) (φ h : Space → ℂ) (hφ : IsTest φ) (hh : IsTest h)
      (hφs : tsupport φ ⊆ Metric.closedBall 0 (N : ℝ))
      (hhs : tsupport h ⊆ Metric.closedBall 0 (N : ℝ)) :
      ‖pairForm (F i) φ h‖ ≤ D N * (eLpNorm φ 2 volume).toReal * (eLpNorm h 2 volume).toReal :=
    (hC N i φ h hφ hh hφs hhs).trans (by
      gcongr
      exact le_max_left _ _)
  let J := ℕ × (ℕ × ℕ)
  let A : ℕ → J → ℂ := fun i j => pairForm (F i) (testFamily j.1 j.2.1) (testFamily j.1 j.2.2)
  let K : Set (J → ℂ) := Set.pi Set.univ (fun j => Metric.closedBall 0
    (D j.1 * (eLpNorm (testFamily j.1 j.2.1) 2 volume).toReal *
      (eLpNorm (testFamily j.1 j.2.2) 2 volume).toReal))
  have hmem : ∀ i, A i ∈ K := by
    intro i j _
    simpa [A, Metric.mem_closedBall, dist_zero_right] using
      hbound j.1 i (testFamily j.1 j.2.1) (testFamily j.1 j.2.2)
        (testFamily_isTest _ _) (testFamily_isTest _ _)
        (testFamily_support _ _) (testFamily_support _ _)
  have hK : IsSeqCompact K := (isCompact_univ_pi (fun j => isCompact_closedBall _ _)).isSeqCompact
  obtain ⟨L, hLK, σ, hσ, hLim⟩ := hK.subseq_of_frequently_in (Frequently.of_forall hmem)
  have hfamily (N a b : ℕ) : Tendsto
      (fun k => pairForm (F (σ k)) (testFamily N a) (testFamily N b)) atTop (𝓝 (L (N, a, b))) := by
    have h := (continuous_apply (N, a, b)).tendsto L |>.comp hLim
    exact h
  let Λ : (Space → ℂ) → (Space → ℂ) → ℂ := fun φ h =>
    if IsTest φ ∧ IsTest h then limUnder atTop (fun k => pairForm (F (σ k)) φ h) else 0
  have hΛ {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) :
      Λ φ h = limUnder atTop (fun k => pairForm (F (σ k)) φ h) := by simp [Λ, hφ, hh]
  have rawlim (φ h : Space → ℂ) (hφ : IsTest φ) (hh : IsTest h) :
      Tendsto (fun k => pairForm (F (σ k)) φ h) atTop
        (𝓝 (limUnder atTop (fun k => pairForm (F (σ k)) φ h))) :=
    pairForm_tendsto_of_family hF hφ hh (fun N a b => ⟨L (N, a, b), hfamily N a b⟩)
  have hlim (φ h : Space → ℂ) (hφ : IsTest φ) (hh : IsTest h) :
      Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)) := by
    rw [hΛ hφ hh]
    exact rawlim φ h hφ hh
  have hfamilyΛ (N a b : ℕ) : Λ (testFamily N a) (testFamily N b) = L (N, a, b) := by
    rw [hΛ (testFamily_isTest _ _) (testFamily_isTest _ _)]
    exact (hfamily N a b).limUnder_eq
  have htan : IsTangentForm Λ := by
    constructor
    · intro φ ψ h hφ hψ hh
      rw [hΛ (hφ.add hψ) hh, hΛ hφ hh, hΛ hψ hh]
      apply tendsto_nhds_unique (rawlim (φ + ψ) h (hφ.add hψ) hh)
      have hs := (rawlim φ h hφ hh).add (rawlim ψ h hψ hh)
      convert hs using 1
      ext k
      exact pairForm_add_left _ _ _ _ (integrable_test_smul hF _ hφ) (integrable_test_smul hF _ hψ)
    · intro c φ h hφ hh
      rw [hΛ (hφ.smul c) hh, hΛ hφ hh]
      apply tendsto_nhds_unique (rawlim (c • φ) h (hφ.smul c) hh)
      have hs := (rawlim φ h hφ hh).const_mul c
      convert hs using 1
      ext k
      exact pairForm_smul_left _ _ _ _
    · intro φ h hφ hh
      rw [hΛ hh hφ, hΛ hφ hh]
      apply tendsto_nhds_unique (rawlim h φ hh hφ)
      have hs := continuous_star.tendsto _ |>.comp (rawlim φ h hφ hh)
      convert hs using 1
      ext k
      exact pairForm_herm _ _ _
      simp
    · intro φ hφ
      rw [hΛ hφ hφ]
      have hl := rawlim φ φ hφ hφ
      constructor
      · apply tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp hl)
        convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
        ext k
        exact (pairForm_pos (F (σ k)) φ).1
      · apply isClosed_Ici.mem_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hl)
        exact Eventually.of_forall (fun k => (pairForm_pos (F (σ k)) φ).2)
    · intro R
      obtain ⟨C₀, hC₀⟩ := pairForm_bound_of_grow hF R
      refine ⟨max C₀ 0, fun φ h hφ hh hφs hhs => ?_⟩
      rw [hΛ hφ hh]
      have hl := rawlim φ h hφ hh
      apply le_of_tendsto' (continuous_norm.tendsto _ |>.comp hl)
      intro k
      exact (hC₀ (σ k) φ h hφ hh hφs hhs).trans (by
        gcongr
        exact le_max_left _ _)
  exact ⟨σ, hσ, Λ, htan, hlim⟩

end ThermalCrystals.Ground.HarmonicTangent
