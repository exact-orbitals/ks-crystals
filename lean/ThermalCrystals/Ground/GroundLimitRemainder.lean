module

public import ThermalCrystals.Ground.GroundEstimates

/-!
# The density of a ground-state limit

Every limit of a ground sequence has a continuous density `d`, and `Δd + 4 V d` lies in `L³`,
where `V` is the nuclear potential. If at each point the densities of the sequence are eventually
bounded below by a positive constant, then `d` has a positive lower bound.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

/-- Two continuous functions with the same integrals against every continuous function are equal.
-/
theorem eq_of_continuous_tests {n d : Cell → ℝ} (hn : Continuous n) (hd : Continuous d)
    (h : ∀ f : C(Cell, ℝ), (∫ x, f x * n x ∂μcell) = ∫ x, f x * d x ∂μcell) : n = d := by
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

/-- **The regular part of the Laplacian.** A limit of a ground sequence has a continuous density
`d` with a Laplacian `g` in `L²` such that `g + 4 V d` lies in `L³`. -/
theorem GroundSequence.Converges.regular_density {M : NeutralMotif Λ} {G : GroundSequence M}
    {ν : Measure Cell} [IsFiniteMeasure ν] (hν : G.Converges ν) {green : Cell → ℝ}
    (hgreen : IsPeriodicGreen Λ green) :
    ∃ (d : C(Cell, ℝ)) (g : Cell → ℝ), (∀ x, 0 ≤ d x) ∧
      ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x)) ∧
      IsLaplacian Λ d g ∧ MemLp g 2 μcell ∧
      MemLp (fun x => g x + 4 * nuclear Λ M green x * d x) 3 μcell := by
  have green2 := periodicGreen_memLp_two hgreen
  obtain ⟨U, K, est⟩ := (ground_basicEstimates M).regular_density one_pos hgreen green2
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (G.size_tendsto.eventually est)
  let E (j : ℕ) := (G.ensemble (j + J)).toStateMixture
  have tail (j : ℕ) := hJ (j + J) (Nat.le_add_left J j) (G.size_pos _) (E j) ⟨_, rfl⟩ Finset.univ
  choose R cubic cap eqn using fun j => (tail j).2
  obtain ⟨d, g, rep, bounds, lap, hg, signed⟩ := regular_density_limit Λ (nuclear_l2 Λ M green2)
    (fun j => ((E j).measurable_spinDensity Finset.univ).aestronglyMeasurable)
    (fun j => (tail j).1.mono fun x hx => ⟨ENNReal.toReal_nonneg, hx⟩) cubic cap eqn
    (fun h => ((hν h).comp (tendsto_add_atTop_nat J)).congr fun j => by
      rw [← (E j).spinDensity_test Finset.univ h, (E j).spinMeasure_univ]; rfl)
  exact ⟨d, g, bounds, rep, lap, hg, signed⟩

/-- The density of a ground limit has the total charge of the nuclei per primitive cell. -/
theorem GroundSequence.Converges.mass {M : NeutralMotif Λ} {G : GroundSequence M}
    {ν : Measure Cell} (hν : G.Converges ν) {d : Cell → ℝ} (hd : Continuous d)
    (hd0 : ∀ x, 0 ≤ d x) (rep : ν = (cellMeasure Λ).withDensity fun x => ENNReal.ofReal (d x)) :
    Λ.vol * (∫ x, d x ∂μcell) = M.q := by
  have lim := G.weak hν 1
  rw [rep, ← physDensityMeasure_eq, integral_physDensityMeasure Λ hd hd0] at lim
  simp only [ContinuousMap.one_apply, one_mul, (G.isDensity _).mass] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

/-- **The lower bound of a ground limit.** If at every point the densities of the sequence are
bounded below by a positive constant from some index on, then the density of the limit has a
positive lower bound. -/
theorem GroundSequence.Converges.positive {M : NeutralMotif Λ} {G : GroundSequence M}
    {ν : Measure Cell} (hν : G.Converges ν) {d : Cell → ℝ} (hd : Continuous d)
    (hd0 : ∀ x, 0 ≤ d x) (rep : ν = (cellMeasure Λ).withDensity fun x => ENNReal.ofReal (d x))
    (floor : ∀ x, ∃ b > (0 : ℝ), ∀ᶠ j in atTop, b ≤ G.density j x) :
    ∃ c > (0 : ℝ), ∀ x, c ≤ d x := by
  obtain ⟨φ, n, hφ, hn, lim⟩ := G.exists_uniform_subsequence
  obtain rfl : n = d := eq_of_continuous_tests hn hd fun f =>
    mul_left_cancel₀ (vol_pos Λ).ne' <| tendsto_nhds_unique
      (tendsto_phys_test_of_tendstoUniformly Λ (fun j => (G.isDensity (φ j)).1) hn lim f)
      (((G.weak hν f).comp hφ.tendsto_atTop).trans_eq <| by
        rw [rep, ← physDensityMeasure_eq, integral_physDensityMeasure Λ hd hd0])
  have pos (x : Cell) : 0 < n x := by
    obtain ⟨b, hb, h⟩ := floor x
    exact hb.trans_le (ge_of_tendsto (lim.tendsto_at x) (hφ.tendsto_atTop.eventually h))
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hn.continuousOn
  exact ⟨n x, pos x, fun y => isMinOn_iff.mp hx y (mem_univ y)⟩

/-- **The singular part of the potential.** Let `n` have a positive lower bound, and let both
`g + 4 V n` and `v - g/(4n)` lie in `L³`. Then `v + V` lies in `L³`. -/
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

end ThermalCrystals.Ground
