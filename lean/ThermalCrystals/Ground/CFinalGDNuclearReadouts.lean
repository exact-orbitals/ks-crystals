import ThermalCrystals.Ground.CFinalRemoval
import ThermalCrystals.Ground.CFinalNuclei
import ThermalCrystals.Ground.CFinalContactDensity
import ThermalCrystals.Ground.MaskedJetBudgetInterface
import ThermalCrystals.Ground.CFinalCentreContact

/-!
# Nuclear readouts for the retained contradiction

Use the same masked column for the transport density, the removal modulus
and the absolute convergence needed by the second-trace readout.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary FieldWeightedJets

variable {Λ : Lattice}

/-- The finite family in the signed transport estimate can use zero cutoffs
outside the ball. Absolute summability is needed only inside it. -/
theorem cfinalGD_glued_near_contact (M : NeutralMotif Λ) (S : Lattice)
    {n m : ℕ} (hn : n = m + 1) (v : ColumnSpace S n)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hfit : Transport.ChartFits S r₀)
    (c : Phys) (r : ℝ)
    (hzs : ∀ p : (_ : M.Site) × (Fin 3 → ℤ), ‖crystalNucleus M p - c‖ ≤ r →
      Summable fun k => ‖Transport.columnSpectatorCoeff S hn
        (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) v k‖)
    (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : ‖crystalNucleus M p - c‖ ≤ r) :
    Transport.gluedColumnDensity S hn
        (fun q => if ‖crystalNucleus M q - c‖ ≤ r then
          Transport.nucleusCutoff S hr₀ (crystalNucleus M q) else fun _ => 0) v
        (Transport.cellPoint S (crystalNucleus M p)) =
      oneHolePromotedContact S hn hr₀ (crystalNucleus M p) v := by
  let χ (q : (_ : M.Site) × (Fin 3 → ℤ)) : Cell → ℝ :=
    if ‖crystalNucleus M q - c‖ ≤ r then
      Transport.nucleusCutoff S hr₀ (crystalNucleus M q) else fun _ => 0
  have hm (q) : Measurable (χ q) := by
    unfold χ
    split_ifs
    exacts [Transport.measurable_nucleusCutoff hr₀ S _, measurable_const]
  have hb (q) : ∃ B, ∀ θ, |χ q θ| ≤ B := by
    unfold χ
    split_ifs
    exacts [⟨1, Transport.abs_nucleusCutoff_le_one hr₀ S _⟩, ⟨0, fun _ => by simp⟩]
  have hz (q) : Summable fun k => ‖Transport.columnSpectatorCoeff S hn (χ q) v k‖ := by
    unfold χ
    split_ifs with hq
    · exact hzs q hq
    · simp only [Transport.columnSpectatorCoeff, Complex.ofReal_zero, zero_smul, smul_zero,
        integral_zero, norm_zero, summable_zero]
  have hmem : Transport.cellPoint S (crystalNucleus M p) ∈
      interior {θ | Transport.nucleusCutoff S hr₀ (crystalNucleus M p) θ = 1} := by
    have h := Transport.colTrace_chartBall_mem_interior S
      (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) (crystalNucleus M p) r₀
      (Transport.isOpen_cellPoint_image_ball S (crystalNucleus M p) (3 * r₀ / 2))
      (Transport.nucleusCutoff_eq_one_on_ball hr₀ hfit (crystalNucleus M p)) (fun y hy =>
        Transport.cellPoint_image_closedBall_subset_ball hr₀ S (crystalNucleus M p)
          ⟨crystalNucleus M p + y, by
            rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact hy, rfl⟩) 0
      (by simp [hr₀.le])
    simpa using h
  have he : χ p = Transport.nucleusCutoff S hr₀ (crystalNucleus M p) := if_pos hp
  have hmem' : Transport.cellPoint S (crystalNucleus M p) ∈ interior {θ | χ p θ = 1} := by
    rw [he]
    exact hmem
  have hglue := Transport.gluedColumnDensity_eq S hn χ v hm hb hz p hmem'
  rw [he] at hglue
  refine hglue.trans ?_
  have h1 : Transport.nucleusCutoff S hr₀ (crystalNucleus M p)
      (Transport.cellPoint S (crystalNucleus M p)) = 1 :=
    interior_subset hmem
  unfold Transport.columnPointDensity
  rw [Set.piecewise_eq_of_mem _ _ _ h1]
  unfold oneHolePromotedContact
  have hcoef : UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ (crystalNucleus M p) θ : ℂ) • singleSelection S hn v θ) =
      fun k => ((Real.sqrt n : ℝ) : ℂ) •
        Transport.columnSpectatorCoeff S hn
          (Transport.nucleusCutoff S hr₀ (crystalNucleus M p)) v k :=
    funext fun k => mFourierCoeff_s3aCutoff_singleSelection_eq S hn hr₀ _ v k
  rw [hcoef, spectatorPointTrace_const_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- The three places using (4). The transport constant and exponent precede
D. The thresholds and removal modulus can depend on its finite nuclear ball. -/
def CFinalGDNuclearReadouts (M : NeutralMotif Λ) (c : Phys) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (G : GroundSequence M)
    (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
    (z : ∀ j, ColumnSpace (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))) :
    Prop :=
  let S := fun j => Λ.supercell (G.size j) (G.size_pos j)
  ∃ C₂ β : ℝ, 0 < β ∧ ∀ D > (0 : ℝ),
    let s := nucleiBall M c (3 * D)
    (∀ᶠ j in atTop, ∃ density : Cell → ℝ,
      Transport.IsColumnDensity (S j) (normalizeColumn (z j)) density ∧
      Transport.NuclearHolder M (S j) c (3 * D) density C₂ β r₀ ∧
      ∀ p ∈ s, density (Transport.cellPoint (S j) (crystalNucleus M p)) =
        oneHolePromotedContact (S j) (hn j) hr₀ (crystalNucleus M p) (z j) / ‖z j‖ ^ 2) ∧
    ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ p ∈ s, crystalNucleus M p ≠ c →
        (∀ ρ > (0 : ℝ), ∀ᶠ j in atTop,
          oneHolePromotedContact (S j) (hn j) hr₀ (crystalNucleus M p) (z j) ≤
            twoHoleRetainedTrace (S j) (hn j) hr₀ c (crystalNucleus M p) ρ (G.size j) (z j) +
              ω ρ) ∧
        ∀ᶠ j in atTop, Summable fun k => ‖UnitAddTorus.mFourierCoeff
          (fun θ => (s3aNuclearCutoff (S j) hr₀ (crystalNucleus M p) θ : ℂ) •
            singleSelection (S j) (hn j) (z j) θ) k‖

/-- Any fixed physical order above 3/2 works along this sequence.
Only the bound and exponent are uniform in the site. -/
theorem cfinalGD_nuclearReadouts_of_sitewise_split
    (M : NeutralMotif Λ) (c : Phys) (Z : ℝ) {δ r₀ : ℝ}
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (k : ℕ) (G : GroundSequence M)
    (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
    (a : ℕ → Fin (2 * k + 1)) {κ : ℝ} (hκ : 0 < κ)
    (hfloor : ∀ j, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)‖)
    {t K : ℝ} (ht : 3 / 2 < t) (hK : 0 ≤ K)
    (hsite : ∀ p : (_ : M.Site) × (Fin 3 → ℤ), ∀ᶠ j in atTop,
      OneHoleNuclearFractionalSplitBound (Λ.supercell (G.size j) (G.size_pos j))
        (hn j) hr₀ t (crystalNucleus M p) K
          (oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j))) :
    CFinalGDNuclearReadouts M c hr₀ G hn
      (fun j => oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)) := by
  classical
  let z := fun j => oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)
  let β := min 1 ((t - 3 / 2) / 2)
  have hβ : 0 < β := lt_min one_pos (half_pos (sub_pos.mpr ht))
  have hβt : β < t - 3 / 2 := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr ht))
  obtain ⟨C, _, hnear⟩ :=
    Transport.colTrace_transport_premises_nucleusCutoff_near Λ ht hβ (min_le_left _ _) hβt
  obtain ⟨L, hfit⟩ := Transport.chartFits_supercell Λ r₀
  unfold CFinalGDNuclearReadouts
  intro S
  refine ⟨C * (K / κ ^ 2), β, hβ, ?_⟩
  intro D _ s
  constructor
  · have hall : ∀ᶠ j in atTop, ∀ p : {p // p ∈ s},
        OneHoleNuclearFractionalSplitBound (S j) (hn j) hr₀ t (crystalNucleus M p.1) K (z j) :=
      eventually_all.2 (fun p => hsite p.1)
    filter_upwards [G.size_tendsto.eventually_ge_atTop L, hall] with j hj hsites
    let v := normalizeColumn (z j)
    have hfitj : Transport.ChartFits (S j) r₀ := hfit _ (G.size_pos j) hj
    have hinv : (‖z j‖⁻¹) ^ 2 * K ≤ K / κ ^ 2 := by
      rw [div_eq_inv_mul, inv_pow]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hκ 2) (pow_le_pow_left₀ hκ.le (hfloor j) 2)) hK
    have hv (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : ‖crystalNucleus M p - c‖ ≤ 3 * D) :
        OneHoleNuclearFractionalSplitBound (S j) (hn j) hr₀ t (crystalNucleus M p)
          (K / κ ^ 2) v :=
      ((hsites ⟨p, mem_nucleiBall.mpr hp⟩).real_smul ‖z j‖⁻¹).mono_K hinv
    have hsum (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : ‖crystalNucleus M p - c‖ ≤ 3 * D) :=
      (summable_columnSpectatorCoeff_iff_s3aCutoff (S j) (hn j) hr₀ t
        (crystalNucleus M p) v).mpr (hv p hp).1.1
    have hsym : Transport.ColumnSpectatorSymm (S j) v :=
      Transport.columnSpectatorSymm_smul _
        (columnSpectatorAntisymm_oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j))
    obtain ⟨hdens, hhold⟩ := hnear M (G.size_pos j) (hn j) v hr₀ (K / κ ^ 2) c
      (3 * D) hfitj hsym hsum (fun p hp =>
        (mul_physicalSpectatorSobolevNormSq_columnSpectatorCoeff (S j) (hn j) hr₀ t
          (crystalNucleus M p) v).le.trans (hv p hp).1.2)
    refine ⟨_, hdens, hhold, fun p hp => ?_⟩
    refine (cfinalGD_glued_near_contact M (S j) (hn j) v hr₀ hfitj c (3 * D)
      (fun q hq => Transport.colTrace_summable_norm_of_physical (S j) ht _ (hsum q hq))
      p (mem_nucleiBall.mp hp)).trans ?_
    unfold v normalizeColumn
    rw [oneHolePromotedContact_real_smul, inv_pow, div_eq_inv_mul]
  · obtain ⟨ω, hω, hrem⟩ := oneHole_removal_sequence_modulus_of_fractionalSplit Λ hr₀
      (oneHolePhysRadius_pos Λ hδ) ht G.size_pos G.size_tendsto hn c z
      (cfinal_removal_symm M c Z δ k G a) (cfinal_removal_hole M c Z hδ k G a)
      s (fun p => crystalNucleus M p) (fun p _ => ⟨K, hK, hsite p⟩)
    refine ⟨ω, hω, fun p hp _ => ⟨fun ρ hρ => (hrem p hp ρ hρ).mono fun _ h => h.1, ?_⟩⟩
    filter_upwards [hsite p] with j hj
    exact summable_spectator_coefficient_norm ht _
      ((summable_physicalFourierWeight_iff (S j) t _).mp hj.1.1)

/-- The frozen statement supplies all three readouts on the original
surviving sequence, with no extra nuclear or mask hypothesis. -/
theorem cfinalGD_nuclearReadouts_of_h4
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ r₀ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (h2ρ : 2 * r₀ ≤ ρ_c) (h2δ : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    (G : GroundSequence M)
    (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
    (a : ℕ → Fin (2 * k + 1)) {κ : ℝ} (hκ : 0 < κ)
    (hfloor : ∀ j, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)‖) :
    CFinalGDNuclearReadouts M c hr₀ G hn
      (fun j => oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)) := by
  obtain ⟨K, hK, hsite⟩ := cfinal_fractionalSplit_of_nuclearChart h4 M c hc hδ hr₀ h2ρ h2δ k G hn a
  exact cfinalGD_nuclearReadouts_of_sitewise_split M c Z hδ hr₀ k G hn a hκ hfloor
    (t := 7 / 4) (by norm_num) hK hsite

/-- Signed transport and the removal contradiction consume only the readouts.
Return the absolute convergence needed on the same site by the axis proof. -/
theorem cfinalGD_retainedFailure_of_nuclearReadouts
    (htrace : oneHole_harmonic_trace_asymptotics_statement)
    (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ r₀ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (h2δ : 2 * r₀ ≤ oneHolePhysRadius Λ δ) (k : ℕ)
    (G : GroundSequence M)
    (hn : ∀ j, spectators M (G.size j) = (spectators M (G.size j) - 1) + 1)
    (a : ℕ → Fin (2 * k + 1)) {κ : ℝ} (hκ : 0 < κ)
    (hfloor : ∀ j, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)‖)
    (η : NeutralSmear) (r_η : ℝ) (hη : GreenSmear r_η η.profile) (CP : ℝ)
    (hbud : ∀ D : ℝ, 0 ≤ D → ∀ᶠ j in atTop,
      Transport.TransportBudgets M η r_η (G.ensemble j) c D CP
        (normalizeColumn (oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j))))
    (hRead : CFinalGDNuclearReadouts M c hr₀ G hn
      (fun j => oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j))) :
    let S := fun j => Λ.supercell (G.size j) (G.size_pos j)
    let z := fun j => oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)
    ∃ p : (_ : M.Site) × (Fin 3 → ℤ), crystalNucleus M p ≠ c ∧
      (∀ᶠ j in atTop, Summable fun i => ‖UnitAddTorus.mFourierCoeff
        (fun θ => (s3aNuclearCutoff (S j) hr₀ (crystalNucleus M p) θ : ℂ) •
          singleSelection (S j) (hn j) (z j) θ) i‖) ∧
      ∃ ρ > (0 : ℝ), ¬ Tendsto (fun j =>
        twoHoleRetainedTrace (S j) (hn j) hr₀ c (crystalNucleus M p) ρ (G.size j) (z j))
          atTop (𝓝 0) := by
  classical
  intro S z
  obtain ⟨C₂, β, hβ, hrows⟩ := hRead
  obtain ⟨_, _, C_Q, _, L₁, -, -, -, hCQ, -, hHT⟩ := htrace M c ρ_c Z δ hc hδ k
  let b := oneHolePhysRadius Λ δ
  have hb : 0 < b := oneHolePhysRadius_pos Λ hδ
  obtain ⟨Cb, L₂, hlow⟩ := Transport.oneHoleLowerAt_physical M c (b / 2) (by positivity)
  obtain ⟨cstar, hcs, D₀, hST⟩ := Transport.signed_transport M η r_η hη b (C_Q / κ ^ 2) Cb CP
    C₂ β r₀ hb hβ hr₀
  let D := max D₀ 1
  have hD : 0 < D := one_pos.trans_le (le_max_right _ _)
  obtain ⟨L₃, hfit⟩ := Transport.chartFits_supercell Λ (4 * D)
  obtain ⟨hdensity, ω, hω, hsite⟩ := hrows D hD
  let s := (nucleiBall M c (3 * D)).filter fun p => crystalNucleus M p ≠ c
  let u (j : ℕ) (p : (_ : M.Site) × (Fin 3 → ℤ)) :=
    oneHolePromotedContact (S j) (hn j) hr₀ (crystalNucleus M p) (z j)
  let v (j : ℕ) (p : (_ : M.Site) × (Fin 3 → ℤ)) (ρ : ℝ) :=
    twoHoleRetainedTrace (S j) (hn j) hr₀ c (crystalNucleus M p) ρ (G.size j) (z j)
  have htr : ∃ c₀ > (0 : ℝ), ∀ᶠ j in atTop,
      c₀ ≤ ∑ p ∈ s, M.charge p.1 * (u j p / ‖z j‖ ^ 2) := by
    refine ⟨cstar * D ^ 3, by positivity, ?_⟩
    filter_upwards [G.size_tendsto.eventually_ge_atTop L₁, G.size_tendsto.eventually_ge_atTop L₂,
      G.size_tendsto.eventually_ge_atTop L₃, hbud D hD.le, hdensity] with j hj₁ hj₂ hj₃ hjb hj
    obtain ⟨ρ, hdens, hhold, he⟩ := hj
    obtain ⟨-, hdom, hform, -⟩ := hHT (G.size j) (G.size_pos j) hj₁ (G.ensemble j) (a j)
    have hzne : z j ≠ 0 := norm_pos_iff.mp (hκ.trans_le (hfloor j))
    have hmain := hST D (le_max_left _ _) (G.size j) (G.size_pos j) (G.ensemble j) c
      (normalizeColumn (z j)) ρ (hfit _ (G.size_pos j) hj₃)
      (spectatorFormDomain_normalizeColumn hdom) (norm_normalizeColumn hzne)
      (jetHasHole_normalizeColumn (hasHole_oneHoleMaskedTrace (G.ensemble j) c Z hδ k (a j)))
      (jetHoleForm_normalizeColumn_le hCQ hκ (hfloor j) ((le_abs_self _).trans hform))
      (hlow (G.size j) (G.size_pos j) hj₂ (G.ensemble j)) hjb hdens hhold
    rw [ballNuclearSum_eq_sum_nucleiBall] at hmain
    refine hmain.trans (le_of_eq ?_)
    unfold s
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    change M.charge p.1 * ρ (Transport.cellPoint (S j) (crystalNucleus M p)) = _
    rw [he p hp]
    split_ifs with hpc
    · rfl
    · rw [not_not.mp hpc, oneHolePromotedContact_centre_eq_zero _ (hn j) hr₀ h2δ c _
        (hasHole_oneHoleMaskedTrace (G.ensemble j) c Z hδ k (a j))]
      simp
  have hfail : ∃ p ∈ s, ∃ ρ > (0 : ℝ), ¬ Tendsto (fun j => v j p ρ) atTop (𝓝 0) := by
    by_contra hall
    push Not at hall
    refine contact_contradiction_modulus s (fun p => M.charge p.1) (fun p _ => (M.charge_pos _).le)
      u v (fun j => ‖z j‖) hκ hfloor
      (fun j p _ => oneHolePromotedContact_nonneg _ (hn j) hr₀ _ _) hall ⟨ω, hω, ?_⟩ htr
    intro p hp
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
    exact (hsite p hmem hne).1
  obtain ⟨p, hp, hfailed⟩ := hfail
  obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
  exact ⟨p, hne, (hsite p hmem hne).2, hfailed⟩

end ThermalCrystals.Ground
