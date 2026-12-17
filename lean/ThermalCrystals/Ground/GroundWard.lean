import ThermalCrystals.Ground.GroundTaggedHessian
import ThermalCrystals.Ground.PositiveTargetInverse
import ThermalCrystals.SignedWardLimit
import ThermalCrystals.GibbsTrialCoulomb

/-!
# The ground Ward equation, the same-witness remainder and the `T = 0` composition

The finite-cell estimates give
`H_L = Δ d_L + 4 V d_L` bounded in strong `L³` uniformly in the supercell, and along the
specified subsequence the limit density `d` has `H_d = Δ d + 4 V d ∈ L³`. "Readout for any
fixed one-body witness": at zero temperature one reads `u - Δd/(4d) ∈ L³` directly from the
weakly compact residual of fixed-target cooling, so `v + V = (v - Δd/(4d)) + H_d/(4d) ∈ L³`
for the same witness.

* `GroundSignedWardEstimates M V`: the ground twin of the finite-cell signed Ward estimate
  (the `physical` input of
  `gibbsWardPassage_of_eventual_signed_and_spectator`): a uniform density ceiling and a
  strong-`L³` remainder `R` with `Δ d_L = R - 4 V d_L`, for every ground ensemble at every large
  size.
* `ground_signed_ward_limit`: from it, every continuous limit density of a converging physical
  ground sequence satisfies the signed Ward equation in strong `L³`. The limit passage is the
  state-agnostic `signed_ward_subseq`.
* `ground_nuclear_remainder`: the same-witness remainder (ground form of
  `WardLimit.nuclearRemainder`).
* `zero_temperature_limit_local_of_witness`: `zero_temperature_limit_local` with the pair
  `hinverse`, `hremainder` replaced by one same-witness premise. This is exactly how the
  assembly uses them: `hremainder` is only applied to the witness of `hinverse`.
* `zero_temperature_limit_physical_of_ground_estimates`: the zero-temperature statement for a physical ground
  sequence with `hu_h2`, `hinverse` and `hremainder` all discharged. Its premises:
  `KatoFormBound`, contact, the cooling bound and the three ground
  estimates `GroundCountExpMoment`, `GroundTaggedShellTransfer`, `GroundSignedWardEstimates`.
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-! ## Elementary facts -/

theorem isLaplacian_congr_ae {L : Lattice} {ρ ρ' g g' : Cell → ℝ} (hρ : ρ =ᵐ[μcell] ρ')
    (hg : g =ᵐ[μcell] g') (h : IsLaplacian L ρ g) : IsLaplacian L ρ' g' := by
  refine ⟨h.1.congr hρ, h.2.1.congr hg, fun n => ?_⟩
  have e1 : coeff (fun θ => (g' θ : ℂ)) n = coeff (fun θ => (g θ : ℂ)) n := by
    unfold coeff
    exact integral_congr_ae (hg.mono fun x hx => by simp only [hx])
  have e2 : coeff (fun θ => (ρ' θ : ℂ)) n = coeff (fun θ => (ρ θ : ℂ)) n := by
    unfold coeff
    exact integral_congr_ae (hρ.mono fun x hx => by simp only [hx])
  rw [e1, e2, h.2.2 n]

/-- Two continuous functions with the same integrals against every continuous test are equal. -/
theorem eq_of_continuous_tests {n d : Cell → ℝ} (hn : Continuous n) (hd : Continuous d)
    (h : ∀ f : C(Cell, ℝ), (∫ x, f x * n x ∂μcell) = ∫ x, f x * d x ∂μcell) : n = d := by
  have : Measure.IsOpenPosMeasure μcell := isOpenPosMeasure_μcell
  have : IsFiniteMeasure μcell := by unfold μcell; infer_instance
  let e : C(Cell, ℝ) := ⟨fun x => n x - d x, hn.sub hd⟩
  have ie (u : Cell → ℝ) (hu : Continuous u) : Integrable (fun x => e x * u x) μcell :=
    (e.continuous.mul hu).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ x, (n x - d x)^2 ∂μcell) = 0 := by
    have h0 := h e
    have : (∫ x, (n x - d x)^2 ∂μcell) = (∫ x, e x * n x ∂μcell) - ∫ x, e x * d x ∂μcell := by
      rw [← integral_sub (ie n hn) (ie d hd)]
      congr 1; funext x; simp only [e, ContinuousMap.coe_mk]; ring
    rw [this, h0, sub_self]
  have hint : Integrable (fun x => (n x - d x)^2) μcell :=
    ((hn.sub hd).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).1 hz
  have hc := (Continuous.ae_eq_iff_eq μcell ((hn.sub hd).pow 2) continuous_const).1 hae
  funext x
  have h : (n x - d x)^2 = 0 := congrFun hc x
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

/-! ## The ground signed Ward estimate and its limit -/

/-- **Ground signed Ward estimate (open).** Ground twin of the finite-cell signed Ward estimate (the
`physical` input of `gibbsWardPassage_of_eventual_signed_and_spectator`): for all large sizes
every ground ensemble has its folded density below one ceiling `U`, and
`Δ d_L = R - 4 V d_L` with a remainder `R` bounded in strong `L³` by one constant `K`. -/
def GroundSignedWardEstimates (M : NeutralMotif Λ) (V : Cell → ℝ) : Prop :=
  ∃ U K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    (∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) ∧
    ∃ R : Cell → ℝ, MemLp R 3 μcell ∧ eLpNorm R 3 μcell ≤ ENNReal.ofReal K ∧
      IsLaplacian Λ E.primitiveDensity (fun x => R x - 4 * V x * E.primitiveDensity x)

/-- **Ground Ward limit.** Along a converging physical ground sequence, every continuous
density representing the limit measure satisfies the signed Ward equation in strong `L³`. -/
theorem ground_signed_ward_limit {M : NeutralMotif Λ} (G : GroundSequence M)
    {ν : Measure Cell} (hconv : G.Converges ν) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (hest : GroundSignedWardEstimates M V) {n : Cell → ℝ} (hn : Continuous n)
    (htest : ∀ f : C(Cell, ℝ), Λ.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) :
    ∃ g, IsLaplacian Λ n g ∧ MemLp g 2 μcell ∧ MemLp (fun x => g x + 4 * V x * n x) 3 μcell := by
  obtain ⟨U, K, hev⟩ := hest
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (G.size_tendsto.eventually_ge_atTop L₀)
  let idx : ℕ → ℕ := fun k => J + k
  have hidx : Tendsto idx atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k J) tendsto_id
  have cell (k : ℕ) := hL₀ (G.size (idx k)) (hJ (idx k) (by simp [idx])) (G.size_pos (idx k))
    (G.ensemble (idx k))
  let R (k : ℕ) := Classical.choose (cell k).2
  have hR (k : ℕ) := Classical.choose_spec (cell k).2
  let ds (k : ℕ) := G.density (idx k)
  have hae (k : ℕ) : (G.ensemble (idx k)).primitiveDensity =ᵐ[μcell] ds k :=
    GroundCell.IsDensity.ae_eq_primitiveDensity (G.isDensity (idx k))
  have meas (k : ℕ) : AEStronglyMeasurable (ds k) μcell :=
    (G.isDensity (idx k)).1.aestronglyMeasurable
  have bounds (k : ℕ) : ∀ᵐ x ∂μcell, 0 ≤ ds k x ∧ ds k x ≤ U := by
    filter_upwards [(cell k).1, hae k] with x hx he
    exact ⟨(G.isDensity (idx k)).2.1 x, he ▸ hx⟩
  have eqn (k : ℕ) : IsLaplacian Λ (ds k) (fun x => R k x - 4 * V x * ds k x) := by
    apply isLaplacian_congr_ae (hae k) _ (hR k).2.2
    filter_upwards [hae k] with x hx
    simp only [hx, R]
  obtain ⟨σ, d, g, hσ, -, lap, hg, hcub, -, wk, -⟩ := signed_ward_subseq Λ hV ds R le_rfl meas bounds
    (fun k => (hR k).1) (fun k => (hR k).2.1) eqn
  -- identify `d` with `n` by continuous tests
  have hnd : n = d := by
    apply eq_of_continuous_tests hn d.continuous
    intro f
    have h1 : Tendsto (fun k => Λ.vol * (∫ x, f x * ds (σ k) x ∂μcell)) atTop (𝓝 (∫ x, f x ∂ν)) :=
      (G.weak hconv f).comp (hidx.comp hσ.tendsto_atTop)
    have hf2 : MemLp (fun x => f x) 2 μcell := by
      have : IsFiniteMeasure μcell := by unfold μcell; infer_instance
      exact f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 := (wk (fun x => f x) hf2).const_mul Λ.vol
    have h2' : Tendsto (fun k => Λ.vol * (∫ x, f x * ds (σ k) x ∂μcell)) atTop
        (𝓝 (Λ.vol * ∫ x, f x * d x ∂μcell)) := by
      simpa only [mul_comm (f _)] using h2
    have := tendsto_nhds_unique h1 h2'
    have hv := (vol_pos Λ).ne'
    rw [← htest f] at this
    exact mul_left_cancel₀ hv this
  subst hnd
  exact ⟨g, lap, hg, hcub⟩

/-- **Same-witness remainder** (ground form of `WardLimit.nuclearRemainder`). If the limit
density `n` has a floor, satisfies the signed Ward equation with Laplacian `g`, and the
witness `v` has cubic residual `v - g/(4n)`, then `v + V ∈ L³`. -/
theorem ground_nuclear_remainder {n g v V : Cell → ℝ} (hn : Continuous n)
    (hfloor : ∃ c > (0 : ℝ), ∀ x, c ≤ n x)
    (hward : MemLp (fun x => g x + 4 * V x * n x) 3 μcell)
    (hres : MemLp (fun x => v x - g x / (4 * n x)) 3 μcell) :
    MemLp (fun x => v x + V x) 3 μcell := by
  obtain ⟨m, hm, hmin⟩ := hfloor
  have hpos (x) : 0 < n x := hm.trans_le (hmin x)
  have hinf : MemLp (fun x => (4 * n x)⁻¹) ∞ μcell := by
    apply memLp_top_of_bound (C := (4*m)⁻¹)
    · exact ((continuous_const.mul hn).inv₀ fun x =>
        (mul_pos (by norm_num) (hpos x)).ne').aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        have hx : 0 < 4 * n x := mul_pos (by norm_num) (hpos x)
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
        exact (inv_le_inv₀ hx (mul_pos (by norm_num) hm)).2 (by linarith [hmin x])
  apply (hres.add (hward.fun_mul (r := 3) hinf)).ae_eq
  apply ae_of_all
  intro x
  change (v x - g x / (4 * n x)) + (g x + 4 * V x * n x) * (4 * n x)⁻¹ = v x + V x
  field_simp [(hpos x).ne']
  ring

/-! ## The composition with a same-witness inverse -/

/-- `zero_temperature_limit_local` with `hinverse` and `hremainder` replaced by one premise:
each admissible limit target has an `L²` ground witness whose remainder `v + V` is cubic.
The proof is that of `zero_temperature_limit_local`, which applies `hremainder` only to the
witness of `hinverse`. -/
theorem zero_temperature_limit_local_of_witness (A : Lattice) (q : ℝ) (ν : Measure Cell)
    [IsFiniteMeasure ν]
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    (u : ℕ → Cell → ℝ)
    (hu_cont : ∀ j, Continuous (u j))
    (hu_nonneg : ∀ j x, 0 ≤ u j x)
    (hu_mass : ∀ j, A.vol * (∫ x, u j x ∂μcell) = q)
    (hu_h2 : ∃ C : ℝ, ∀ j, eLpNorm (u j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian A (u j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C)
    (hweak : ∀ f : C(Cell, ℝ),
      Tendsto (fun j => A.vol * (∫ x, f x * u j x ∂μcell)) atTop (𝓝 (∫ x, f x ∂ν)))
    (sites : Set Cell)
    (hnuc : ∃ a > (0 : ℝ), ∀ᶠ j in atTop, ∀ x ∈ sites, a ≤ u j x)
    (hint : ∀ x ∉ sites, ∃ b > (0 : ℝ), ∀ᶠ j in atTop, b ≤ u j x)
    (V : Cell → ℝ) (hVweak : WeakCellL3 V) (hVstrong : ¬ MemLp V 3 μcell)
    (hwitness : ∀ n : Cell → ℝ, Continuous n → InW2p A 2 n →
      (∃ c > (0 : ℝ), ∀ x, c ≤ n x) → A.vol * (∫ x, n x ∂μcell) = q →
      (∀ f : C(Cell, ℝ), A.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) →
      ∃ (v : Cell → ℝ) (μ : ℝ) (G : GroundOccupation A v μ q),
        MemLp v 2 μcell ∧ G.density =ᵐ[μcell] n ∧ MemLp (fun x => v x + V x) 3 μcell) :
    ∃ (n v : Cell → ℝ) (μ : ℝ) (G : GroundOccupation A v μ q),
      Continuous n ∧ InW2p A 2 n ∧ A.vol * (∫ x, n x ∂μcell) = q ∧
      (∀ f : C(Cell, ℝ), A.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) ∧
      TendstoUniformly u n atTop ∧ (∃ c > (0 : ℝ), ∀ x, c ≤ n x) ∧
      G.density =ᵐ[μcell] n ∧ Kato A v ∧ MemLp (fun x => v x + V x) 3 μcell ∧
      WeakCellL3 v ∧
      (∀ {w μ'}, (W : GroundOccupation A w μ' q) → Kato A w →
        W.density =ᵐ[μcell] n → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c) ∧
      ¬ ∃ (w : Cell → ℝ) (μ' : ℝ) (W : GroundOccupation A w μ' q),
        MemLp w 3 μcell ∧ W.density =ᵐ[μcell] n := by
  obtain ⟨n, hcont, hh2, hm, htest, hu, hfloor⟩ :=
    ground_limit_positive A q ν u hu_cont hu_nonneg hu_mass hu_h2 hweak sites hnuc hint
  obtain ⟨v, μ, G, hv, hn, hr⟩ := hwitness n hcont hh2 hfloor hm htest
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hkato := kato_of_memLp A (s := 2) (by norm_num) (h2 ▸ hv)
  obtain ⟨c₀, hc₀, hc₀n⟩ := hfloor
  have hpos : ∀ x, 0 < n x := fun x => hc₀.trans_le (hc₀n x)
  have huniq : ∀ {w μ'}, (W : GroundOccupation A w μ' q) → Kato A w →
      W.density =ᵐ[μcell] n → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c :=
    fun W hw hW => target_local_gauge A hInput G W hv hw hcont hpos hn hW
  obtain ⟨hw, hexcl⟩ := G.weakCellL3_and_no_strong hn hkato hVweak hVstrong hr
    (fun W _ hw hW => huniq W hw (hW.trans hn))
  exact ⟨n, v, μ, G, hcont, hh2, hm, htest, hu, ⟨c₀, hc₀, hc₀n⟩, hn, hkato, hr, hw,
    @huniq, hexcl⟩

/-! ## `hu_h2` of a physical ground sequence from the uniform bound -/

/-- Each ground cell has an `H²` density, with its own constant. -/
theorem GroundCell.density_h2 {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    {u : Cell → ℝ} (hu : E.IsDensity u) :
    ∃ C : ℝ, eLpNorm u 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian Λ u g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C := by
  obtain ⟨U, K, reg⟩ := ground_folded_density_of_hessian Λ M (∑' t, E.tagHessianCost t)
  obtain ⟨D, g, hD, hDU, lap, hg, hgK⟩ := reg E E.tagHessianCost_summable le_rfl
  have : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have huD : u = D := hu.unique (E.isDensity_of_ae_eq D.continuous hD)
  subst huD
  refine ⟨max U K, ?_, g, isLaplacian_of_ae_eq hD lap, ?_⟩
  · have hb := eLpNorm_le_of_ae_bound (p := 2) (μ := μcell) (C := max U K)
      (f := ⇑D) D.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs (D x)).trans_le ((hDU x).trans (le_max_left _ _)))
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hb
  · rw [← ofReal_lpNorm hg]
    exact ENNReal.ofReal_le_ofReal (hgK.trans (le_max_right _ _))

/-- The `hu_h2` premise of the `T = 0` assembly for any physical ground sequence, from
`GroundUniformH2`: finitely many small sizes use their own constants. -/
theorem GroundSequence.h2_of_uniform {M : NeutralMotif Λ} (G : GroundSequence M)
    (hH2 : GroundUniformH2 M) :
    ∃ C : ℝ, ∀ j, eLpNorm (G.density j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian Λ (G.density j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, L₀, hC₀⟩ := hH2
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (G.size_tendsto.eventually_ge_atTop L₀)
  let Cj (j : ℕ) := Classical.choose ((G.ensemble j).density_h2 (G.isDensity j))
  have hCj (j : ℕ) := Classical.choose_spec ((G.ensemble j).density_h2 (G.isDensity j))
  let C := max C₀ ((Finset.range (J+1)).sup' ⟨0, by simp⟩ Cj ⊔ 0)
  have hmono {a b : ℝ} (h : a ≤ b) : ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal h
  refine ⟨C, fun j => ?_⟩
  by_cases hj : J ≤ j
  · obtain ⟨h1, g, hl, h2⟩ := hC₀ _ (G.size_pos j) (hJ j hj) (G.ensemble j) _ (G.isDensity j)
    exact ⟨h1.trans (hmono (le_max_left _ _)), g, hl, h2.trans (hmono (le_max_left _ _))⟩
  · push Not at hj
    have hle : Cj j ≤ C := by
      refine le_trans ?_ (le_max_right _ _)
      exact le_trans (Finset.le_sup' Cj (Finset.mem_range.mpr (by omega))) le_sup_left
    obtain ⟨h1, g, hl, h2⟩ := hCj j
    exact ⟨h1.trans (hmono hle), g, hl, h2.trans (hmono hle)⟩

/-! ## The `T = 0` composition with the ground estimates -/

/-- **The zero-temperature statement from the ground estimates.** For a physical ground sequence converging to
`ν`, the full conclusion of `zero_temperature_limit_physical_nuclear` holds, with:

* `hu_h2` discharged from `GroundCountExpMoment` and `GroundTaggedShellTransfer`;
* `hinverse` discharged from the fixed-target cooling bound `hcool`;
* `hremainder` discharged from `GroundSignedWardEstimates` for the nuclear potential,
  by the ground Ward limit and the same-witness residual of the cooling inverse.

Premises: `KatoFormBound`, contact, the cooling bound and the
three ground estimates. -/
theorem zero_temperature_limit_physical_of_ground_estimates (M : NeutralMotif Λ)
    (G : GroundSequence M) (ν : Measure Cell) [IsFiniteMeasure ν] (hconv : G.Converges ν)
    (hInput : ∀ U : Phys → ℝ, ThermalCrystals.Inputs.KatoFormBound 3 U)
    (hcontact : GroundContact M)
    (moment : GroundCountExpMoment M) (transfer : GroundTaggedShellTransfer M)
    {green : Cell → ℝ} (hgreen : IsPeriodicGreen Λ green)
    (hcool : ∀ n : Cell → ℝ, Continuous n → InW2p Λ 2 n →
      (∃ c > (0 : ℝ), ∀ x, c ≤ n x) → Λ.vol * (∫ x, n x ∂μcell) = M.q →
      ∀ g, IsLaplacian Λ n g → MemLp g 2 μcell → FixedTargetCoolingBound Λ n g)
    (hward : GroundSignedWardEstimates M (PhysicalBoundary.nuclear Λ M green)) :
    ∃ (n v : Cell → ℝ) (μ : ℝ) (O : GroundOccupation Λ v μ M.q),
      Continuous n ∧ InW2p Λ 2 n ∧ Λ.vol * (∫ x, n x ∂μcell) = M.q ∧
      (∀ f : C(Cell, ℝ), Λ.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) ∧
      TendstoUniformly G.density n atTop ∧ (∃ c > (0 : ℝ), ∀ x, c ≤ n x) ∧
      O.density =ᵐ[μcell] n ∧ Kato Λ v ∧
      MemLp (fun x => v x + PhysicalBoundary.nuclear Λ M green x) 3 μcell ∧
      WeakCellL3 v ∧
      (∀ {w μ'}, (W : GroundOccupation Λ w μ' M.q) → Kato Λ w →
        W.density =ᵐ[μcell] n → ∃ c : ℝ, w =ᵐ[μcell] fun x => v x + c) ∧
      ¬ ∃ (w : Cell → ℝ) (μ' : ℝ) (W : GroundOccupation Λ w μ' M.q),
        MemLp w 3 μcell ∧ W.density =ᵐ[μcell] n := by
  obtain ⟨hVweak, hVstrong⟩ := nuclear_ground_weak_not_strong M hgreen
  have hV2 := nuclear_l2 Λ M (periodicGreen_memLp_two hgreen)
  have hu_h2 := G.h2_of_uniform (groundUniformH2_of_moment_and_transfer M moment transfer)
  obtain ⟨hnuc, hint⟩ := floors_of_contact M G hcontact
  apply zero_temperature_limit_local_of_witness Λ M.q ν hInput G.density
    (fun j => (G.isDensity j).1) (fun j => (G.isDensity j).2.1) (fun j => (G.isDensity j).mass)
    hu_h2 (G.weak hconv) (motifSites M) hnuc hint _ hVweak hVstrong
  intro n hn hw2 hfloor hmass htest
  obtain ⟨g, lap, hg, hcub⟩ := ground_signed_ward_limit G hconv hV2 hward hn htest
  obtain ⟨v, μ, O, hv, hO, hres⟩ := positive_target_ground_inverse_of_cooling_bound Λ hn hfloor
    hmass lap hg (hcool n hn hw2 hfloor hmass g lap hg)
  exact ⟨v, μ, O, hv, hO, ground_nuclear_remainder hn hfloor hcub hres⟩

end ThermalCrystals.Ground
