import ThermalCrystals.PhysicalSpectatorFloorAssembly
import ThermalCrystals.PhysicalSpectatorTestAdjoint
import ThermalCrystals.PhysicalSpectatorCutoffH2
import ThermalCrystals.PhysicalSpectatorChart
import ThermalCrystals.Inputs.SpectatorInterpolation
import ThermalCrystals.NewtonShellLaw

/-! # The high-transfer tail from the volume-uniform graph estimate

This file proves `CollarDampedHighTransferTail` from one hypothesis,
`CollarDampedGraphEstimate`, and the published three-dimensional
Gagliardo–Nirenberg inequality `SpectatorInterpolation`. The hypothesis is
the graph estimate (1)
for the actual damped thermal probe, with the concrete local operator
`h_K = −Δ/2 + v_K`, `v_K` a finite sum of bare Coulomb poles, acting on smooth
tests in the physical chart.

The proved steps are:

* the adjoint step `transfer_adjoint_tests` with the cutoff properties
  `canonical_highTransfer_cutoff` of the actual canonical energies;
* the transfer of `F = T* P_E T w` and of its right-hand side to the physical
  chart (`PhysicalSpectatorChart`), where they satisfy the distributional
  equation `(−Δ/2 + v_K) F_s = G_s`;
* the interior H² estimate with Coulomb singularities
  (`AdjointCoulomb.adjoint_cutoff_h2`, from the trunk's `adjoint_interior_h2`
  argument);
* Gagliardo–Nirenberg and the uniform readout against every mollifier inside
  the plateau window.
-/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped InnerProductSpace ENNReal ContDiff Laplacian ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator ClampedCopies AdjointCoulomb BlobBudget

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)

/-! ## The concrete local operator on complex chart tests -/

/-- The local Schrödinger operator `h_K φ = −Δφ/2 + v φ` on complex tests,
with `v` a finite sum of bare Coulomb poles. -/
def coulombTest {m : ℕ} (a : Fin m → ℝ) (Rn : Fin m → Phys) (φ : Phys → ℂ) : Phys → ℂ :=
  fun x => -(1/2 : ℂ) * Δ φ x + (finiteCoulomb a Rn x : ℂ) * φ x

/-- Smooth complex tests with compact support in the open physical ball. -/
def chartTests (ρ : ℝ) : Submodule ℂ (Phys → ℂ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball 0 ρ}
  add_mem' := by
    rintro φ ψ ⟨h1, c1, s1⟩ ⟨h2, c2, s2⟩
    exact ⟨h1.add h2, c1.add c2, (tsupport_add φ ψ).trans (union_subset s1 s2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := by
    rintro c φ ⟨h1, c1, s1⟩
    exact ⟨h1.const_smul c, c1.smul_left, (tsupport_smul_subset_right (fun _ : Phys => c) φ).trans s1⟩

theorem laplacian_complex_test {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (Δ φ) ∧ HasCompactSupport (Δ φ) ∧ tsupport (Δ φ) ⊆ tsupport φ := by
  let b := stdOrthonormalBasis ℝ Phys
  have he : Δ φ = fun x => ∑ i, iteratedFDeriv ℝ 2 φ x ![b i, b i] :=
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis φ
  have hcont : Continuous (fun x => iteratedFDeriv ℝ 2 φ x) :=
    hφ.continuous_iteratedFDeriv (by simp)
  have hsupp : tsupport (Δ φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hn
    apply hx
    have hz : iteratedFDeriv ℝ 2 φ x = 0 := by
      exact image_eq_zero_of_notMem_tsupport
        (fun h => hn ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := φ) 2) h))
    rw [he]
    simp [hz]
  refine ⟨?_, ?_, hsupp⟩
  · rw [he]
    exact continuous_finsetSum _ fun i _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phys) ℂ ![b i, b i]).continuous.comp hcont
  · exact HasCompactSupport.of_support_subset_isCompact hc.isCompact
      ((subset_tsupport _).trans hsupp)

theorem coulombTest_add {m : ℕ} (a : Fin m → ℝ) (Rn : Fin m → Phys) {φ ψ : Phys → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    coulombTest a Rn (φ + ψ) = coulombTest a Rn φ + coulombTest a Rn ψ := by
  funext x
  simp only [coulombTest, Pi.add_apply]
  rw [(hφ.contDiffAt.of_le (by simp)).laplacian_add (hψ.contDiffAt.of_le (by simp))]
  ring

theorem coulombTest_smul {m : ℕ} (a : Fin m → ℝ) (Rn : Fin m → Phys) (c : ℂ) {φ : Phys → ℂ}
    (hφ : ContDiff ℝ ∞ φ) :
    coulombTest a Rn (c • φ) = c • coulombTest a Rn φ := by
  funext x
  simp only [coulombTest, Pi.smul_apply, smul_eq_mul]
  rw [InnerProductSpace.laplacian_smul c (hφ.contDiffAt.of_le (by simp))]
  simp only [smul_eq_mul]
  ring

/-- On a real test the complex operator is the real `hamiltonianTest`. -/
theorem coulombTest_ofReal {m : ℕ} (a : Fin m → ℝ) (Rn : Fin m → Phys) {φ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Phys) :
    coulombTest a Rn (fun y => (φ y : ℂ)) x = (hamiltonianTest (finiteCoulomb a Rn) φ x : ℂ) := by
  have hl : Δ (fun y => (φ y : ℂ)) x = (Δ φ x : ℂ) := by
    have h := (hφ.contDiffAt (x := x)).of_le (by simp) |>.laplacian_CLM_comp_left
      (l := Complex.ofRealCLM)
    simpa [Function.comp_def] using h
  simp only [coulombTest, hamiltonianTest, hl]
  push_cast
  ring

theorem test_memLp {φ : Phys → ℂ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (U : Set Phys) :
    MemLp φ 2 (volume.restrict U) :=
  (hφ.memLp_of_hasCompactSupport hc).restrict U

theorem coulombTest_memLp {m : ℕ} (a : Fin m → ℝ) (Rn : Fin m → Phys) {A : ℝ}
    {φ : Phys → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (coulombTest a Rn φ) 2 (volume.restrict (closedBall 0 A)) := by
  obtain ⟨hΔ, hΔc, _⟩ := laplacian_complex_test hφ hc
  have h1 : MemLp (fun x => -(1/2 : ℂ) * Δ φ x) 2 (volume.restrict (closedBall 0 A)) :=
    test_memLp (continuous_const.mul hΔ) (hΔc.mul_left) _
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hc
  have hv : MemLp (finiteCoulomb a Rn) 2 (volume.restrict (closedBall (0:Phys) A)) :=
    (finiteCoulomb_memLp_ball a Rn 0 (r := |A| + 1) (by positivity)).mono_measure
      (Measure.restrict_mono_set _ (closedBall_subset_ball (by
        linarith [le_abs_self A])))
  have hvc : MemLp (fun x => ((Mφ : ℂ) * (finiteCoulomb a Rn x : ℂ))) 2
      (volume.restrict (closedBall (0:Phys) A)) :=
    (hv.ofReal).const_mul (Mφ : ℂ)
  have h2 : MemLp (fun x => (finiteCoulomb a Rn x : ℂ) * φ x) 2
      (volume.restrict (closedBall (0:Phys) A)) := by
    refine hvc.of_le ((hv.ofReal.aestronglyMeasurable).mul
      (hφ.continuous.aestronglyMeasurable)) (ae_of_all _ fun x => ?_)
    have hM : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ x)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hMφ x) (abs_nonneg _)
  exact h1.add h2

/-! ## The actual probes in the chart -/

theorem collarProbe_chart (S : Lattice) {R : ℝ} (hR : 0 < R) (fit : 4*R < greenInjectivityRadius S)
    (s : Fin 2) :
    collarProbe S hR s = chartMode S (4*R) s (fun y => (collarBump hR y : ℂ)) := by
  have hA : (0:ℝ) ≤ 4*R := by positivity
  obtain ⟨_, _, _, eval⟩ := chartSection_spec S hA fit
  have supp : tsupport (collarBump hR : Phys → ℝ) ⊆ closedBall 0 (4*R) :=
    (collarBump_support hR).trans (closedBall_subset_closedBall (by linarith))
  have hg : MemLp (fun y => (collarBump hR y : ℂ)) 2 (volume.restrict (closedBall (0:Phys) (4*R))) :=
    test_memLp (Complex.continuous_ofReal.comp (collarBump hR).continuous)
    ((collarBump hR).hasCompactSupport.comp_left Complex.ofReal_zero) (closedBall (0:Phys) (4*R))
  apply Lp.ext
  filter_upwards [collarProbe_ae S hR s, chartMode_ae S hA fit s hg] with t h1 h2
  rw [h1, h2]
  unfold chartFun
  split_ifs with hs
  · change ((periodizedSmear S (collarBump hR) t.1 : ℝ) : ℂ) = _
    rw [eval _ supp t.1]
    by_cases hx : chartSection S (4*R) t.1 ∈ closedBall (0:Phys) (4*R)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (supp h))]
      simp
  · rfl

theorem mollifierProbe_chart (S : Lattice) {R : ℝ} (hR : 0 < R)
    (fit : 4*R < greenInjectivityRadius S) {η : Phys → ℝ} (hη : FloorMollifier η) (x : Phys)
    {r : ℝ} (hr : 0 < r) (loc : ‖x‖ + r ≤ R) (s : Fin 2) :
    amplitudeMode S (spinProbeAmplitude S hη x hr s * spinProbeAmplitude S hη x hr s) =
      chartMode S (4*R) s (fun y => (floorMollifierAt η r (x - y) : ℂ)) := by
  have hA : (0:ℝ) ≤ 4*R := by positivity
  obtain ⟨_, right, left, eval⟩ := chartSection_spec S hA fit
  let m := floorMollifierAt η r
  have mc : Continuous m := hη.continuousAtScale r
  have suppm : tsupport m ⊆ closedBall 0 (4*R) := by
    apply closure_minimal _ isClosed_closedBall
    intro u hu
    have hm : -u ∈ Function.support (fun y => floorMollifierAt η r (0-y)) := by
      simpa only [Function.mem_support, zero_sub, neg_neg] using hu
    have := ball_subset_closedBall (hη.supportAtScale hr 0 hm)
    rw [mem_closedBall, dist_zero_right, norm_neg] at this
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_nonneg x]
  have suppx (y : Phys) (hy : m (x - y) ≠ 0) : ‖x - y‖ ≤ r := by
    have := ball_subset_closedBall (hη.supportAtScale hr x hy)
    rwa [mem_closedBall, dist_comm, dist_eq_norm] at this
  have hcx : HasCompactSupport (fun y => (m (x - y) : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
    intro y hy
    have : m (x - y) ≠ 0 := by simpa using hy
    exact ball_subset_closedBall (hη.supportAtScale hr x this)
  have hg : MemLp (fun y => (floorMollifierAt η r (x - y) : ℂ)) 2
      (volume.restrict (closedBall (0:Phys) (4*R))) :=
    test_memLp (Complex.continuous_ofReal.comp (mc.comp (continuous_const.sub continuous_id)))
      hcx (closedBall (0:Phys) (4*R))
  have hrfit : r < greenInjectivityRadius S := by linarith [norm_nonneg x]
  have hx' : toCell (toCoord S x) = greenProjection S x := rfl
  have shift (z : Phys) : greenProjection S x - greenProjection S z = greenProjection S (x - z) := by
    have := projection_sum S (x - z) z
    rw [sub_add_cancel] at this
    rw [this]; abel
  have inB (z : Phys) (hz : ‖x - z‖ ≤ r) : z ∈ closedBall (0:Phys) (4*R) ∧ x - z ∈ closedBall (0:Phys) (4*R) := by
    constructor
    · rw [mem_closedBall, dist_zero_right]
      have := norm_sub_le x (x - z)
      rw [sub_sub_cancel] at this
      linarith [norm_nonneg x]
    · rw [mem_closedBall, dist_zero_right]; linarith [norm_nonneg x]
  have value (θ : Cell) : densityReadoutTest S hη x hr θ =
      (closedBall (0:Phys) (4*R)).indicator (fun y => m (x - y)) (chartSection S (4*R) θ) := by
    by_cases hne : densityReadoutTest S hη x hr θ = 0
    · rw [hne]
      by_cases hin : chartSection S (4*R) θ ∈ closedBall (0:Phys) (4*R)
      · rw [Set.indicator_of_mem hin]
        by_contra hm
        have hyθ := right θ
        generalize hy : chartSection S (4*R) θ = y at hin hyθ hm
        subst hyθ
        have hxy := suppx y (Ne.symm hm)
        have hval : densityReadoutTest S hη x hr (greenProjection S y) = m (x - y) := by
          change periodizedSmear S m (toCell (toCoord S x) - greenProjection S y) = _
          rw [hx', eval m suppm, shift, left _ (inB y hxy).2]
        exact hm (hne ▸ hval)
      · rw [Set.indicator_of_notMem hin]
    · obtain ⟨z, hz, rfl⟩ := collar_readout_support S hη x hr hrfit θ hne
      have hxz : ‖x - z‖ ≤ r := by
        rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.mp hz
      obtain ⟨hz4, hxz4⟩ := inB z hxz
      rw [left z hz4, Set.indicator_of_mem hz4]
      change periodizedSmear S m (toCell (toCoord S x) - greenProjection S z) = _
      rw [hx', eval m suppm, shift, left _ hxz4]
  apply Lp.ext
  filter_upwards [amplitude_ae S (spinProbeAmplitude S hη x hr s * spinProbeAmplitude S hη x hr s),
    chartMode_ae S hA fit s hg] with t h1 h2
  rw [h1, h2]
  have sq := spinProbeAmplitude_sq S hη x hr s t
  change (((spinProbeAmplitude S hη x hr s t) * (spinProbeAmplitude S hη x hr s t) : ℝ) : ℂ) = _
  rw [← pow_two, sq]
  unfold chartFun
  split_ifs with hs
  · rw [value t.1]
    by_cases hin : chartSection S (4*R) t.1 ∈ closedBall (0:Phys) (4*R)
    · simp [Set.indicator_of_mem hin, m]
    · simp [Set.indicator_of_notMem hin]
  · simp

/-! ## The hypothesis: the volume-uniform graph estimate (1) -/

/-- **The graph estimate (1).**
For every collar radius `R`, damping strength `ε` and donor kinetic bound `Kd`
there are a finite set of bare Coulomb poles (the local nuclear singularities
`v_K`) and one constant `C` with the following property, eventually in the
supercell size. For every Gibbs cell (full or fixed spin trace), every lift
realizing the collar damping, and every unit one-spin donor `u` supported in
the window with kinetic graph bound `Kd`, every smooth complex test `φ` with
compact support in `ball 0 (3R)`, placed in the donor's spin row by the chart
embedding, is mapped by the actual damped thermal probe `T` into the domain of
the canonical commutator `ℒ`, and

`‖ℒ T φ − T (h_K φ)‖ ≤ C ‖φ‖`,  `h_K = −Δ/2 + v_K`.

Its proof needs the residual computation for
`B_f = a†(f) J a(u)` against the actual Coulomb graph, the spectator kinetic
commutator of the quartic damping, the near Coulomb Hardy terms and the remote
smeared-field oscillation. -/
def CollarDampedGraphEstimate (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (Kd : ℝ),
    ∃ (m : ℕ) (a : Fin m → ℝ) (Rn : Fin m → Phys) (C : ℝ), 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (pos : Cell → Phys) (hp : Measurable pos),
      (∀ θ, collarBump (mul_pos two_pos hR) (pos θ) =
        collarField (Λ.supercell l hl) (mul_pos two_pos hR) θ) →
      ∀ (s : Fin 2) (u : Mode (Λ.supercell l hl)) (hu : ‖u‖ = 1), modeSpin s u →
      (∀ᵐ t ∂spaceSpinMeasure (Λ.supercell l hl),
        t.1 ∉ greenProjection (Λ.supercell l hl) '' closedBall 0 R → u t = 0) →
      (∃ g : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) u),
        ‖probeKinOp (Λ.supercell l hl) u g‖ ≤ Kd) →
      ∀ φ : Phys → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (3*R) →
        ∃ hD : B.dampedThermalProbe u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
            (chartMode (Λ.supercell l hl) (4*R) s φ) ∈ liouvillianDomain B.levels.energy,
          ‖physicalLiouvillian B.levels.energy ⟨_, hD⟩ -
              B.dampedThermalProbe u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
                (chartMode (Λ.supercell l hl) (4*R) s (coulombTest a Rn φ))‖ ≤
            C * ‖chartMode (Λ.supercell l hl) (4*R) s φ‖

theorem eventually_chart_fits (Λ : Lattice) {R : ℝ} :
    ∀ᶠ l : ℕ in atTop, ∀ hl : 1 ≤ l, 4*R < greenInjectivityRadius (Λ.supercell l hl) := by
  have hr := (greenInjectivityRadius_spec Λ).1
  obtain ⟨N, hN⟩ := exists_nat_gt (4*R/greenInjectivityRadius Λ)
  filter_upwards [eventually_ge_atTop N] with l hl
  intro pos
  rw [window_supercell_injectivity]
  exact (div_lt_iff₀ hr).mp (hN.trans_le (Nat.cast_le.mpr hl))

/-! ## The tail -/

/-- **The high-transfer tail from the graph estimate.** The interior H² step
with Coulomb singularities is proved (`adjoint_cutoff_h2`); the only inputs
are the graph estimate (1) and the published Gagliardo–Nirenberg
inequality `SpectatorInterpolation`. -/
theorem collarDampedHighTransferTail_of_graphEstimate {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hGN : SpectatorInterpolation) (graph : CollarDampedGraphEstimate Λ M β) :
    CollarDampedHighTransferTail Λ M β := by
  intro R hR ε hε0 Kd η hη
  have hε : 0 ≤ ε := hε0.le
  obtain ⟨m, a, Rn, C, hC, hgraph⟩ := graph R hR ε hε0 Kd
  have hA : (0:ℝ) ≤ 4*R := by positivity
  obtain ⟨ψ, hψ, hcψ, hsψ, hoψ, Dψ, hDψ, hbψ, Tell, hTell, hell⟩ :=
    adjoint_cutoff_h2 a Rn 0 R (2*R) (3*R) hR (by positivity)
      (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith))
  obtain ⟨K, hK, hGNb⟩ := hGN.bound
  let b : Phys → ℂ := fun y => (collarBump hR y : ℂ)
  have hbs : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp (collarBump hR).contDiff
  have hbc : HasCompactSupport b :=
    (collarBump hR).hasCompactSupport.comp_left Complex.ofReal_zero
  have hbt : tsupport b ⊆ ball 0 (3*R) :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans
      ((collarBump_support hR).trans (closedBall_subset_ball (by linarith)))
  let nb := (eLpNorm b 2 (volume.restrict (closedBall (0:Phys) (4*R)))).toReal
  let nhb := (eLpNorm (coulombTest a Rn b) 2 (volume.restrict (closedBall (0:Phys) (4*R)))).toReal
  let Cw := nhb + C * nb
  have hCw : 0 ≤ Cw := by positivity
  let Cr := Cw * (1 + C)
  have hCr : 0 ≤ Cr := by positivity
  let D := K * (Dψ * Cw) ^ (1/4:ℝ) * (Tell * (Cw + Cr)) ^ (3/4:ℝ)
  refine ⟨D, ?_⟩
  filter_upwards [hgraph, eventually_chart_fits Λ (R := R)] with l hgl fitl hl B pos hp hpos s u hu
    hus hsupp hkin x r hr hloc E hE
  let S := Λ.supercell l hl
  have fit : 4*R < greenInjectivityRadius S := fitl hl
  let T := B.dampedThermalProbe u hu hε (collarBump (mul_pos two_pos hR)).continuous.measurable hp
  have hT : ‖T‖ ≤ 1 := B.dampedThermalProbe_norm_le _ _ _ _ _
  have est := hgl hl B pos hp hpos s u hu hus hsupp hkin
  -- the chart tests and the two linear maps
  let V := chartTests (3*R)
  have memB (φ : V) : MemLp (φ : Phys → ℂ) 2 (volume.restrict (closedBall (0:Phys) (4*R))) :=
    test_memLp φ.2.1.continuous φ.2.2.1 _
  have memH (φ : V) :
      MemLp (coulombTest a Rn φ) 2 (volume.restrict (closedBall (0:Phys) (4*R))) :=
    coulombTest_memLp a Rn φ.2.1 φ.2.2.1
  let ιV : V →ₗ[ℂ] Mode S :=
    { toFun := fun φ => chartMode S (4*R) s φ
      map_add' := fun φ ψ => chartMode_add S hA fit s (memB φ) (memB ψ)
      map_smul' := fun c φ => chartMode_smul S hA fit s c (memB φ) }
  let hV : V →ₗ[ℂ] Mode S :=
    { toFun := fun φ => chartMode S (4*R) s (coulombTest a Rn φ)
      map_add' := fun φ ψ => by
        change chartMode S (4*R) s (coulombTest a Rn ((φ : Phys → ℂ) + ψ)) = _
        rw [coulombTest_add a Rn φ.2.1 ψ.2.1]
        exact chartMode_add S hA fit s (memH φ) (memH ψ)
      map_smul' := fun c φ => by
        change chartMode S (4*R) s (coulombTest a Rn (c • (φ : Phys → ℂ))) = _
        rw [coulombTest_smul a Rn c φ.2.1]
        exact chartMode_smul S hA fit s c (memH φ) }
  have hTD (φ : V) : T (ιV φ) ∈ liouvillianDomain B.levels.energy :=
    (est φ φ.2.1 φ.2.2.1 φ.2.2.2).1
  have hdef (φ : V) : ‖physicalLiouvillian B.levels.energy ⟨T (ιV φ), hTD φ⟩ - T (hV φ)‖ ≤
      C * ‖ιV φ‖ := (est φ φ.2.1 φ.2.2.1 φ.2.2.2).2
  -- the plateau
  have hmb : MemLp b 2 (volume.restrict (closedBall (0:Phys) (4*R))) :=
    test_memLp hbs.continuous hbc _
  have hmhb := coulombTest_memLp (A := 4*R) a Rn hbs hbc
  obtain ⟨hwD, hwb⟩ := est b hbs hbc hbt
  have hwCw : ‖physicalLiouvillian B.levels.energy ⟨T (chartMode S (4*R) s b), hwD⟩‖ ≤ Cw := by
    have h1 := norm_le_insert' (physicalLiouvillian B.levels.energy ⟨T (chartMode S (4*R) s b), hwD⟩)
      (T (chartMode S (4*R) s (coulombTest a Rn b)))
    have h2 : ‖T (chartMode S (4*R) s (coulombTest a Rn b))‖ ≤ nhb := by
      refine (T.le_opNorm _).trans ?_
      rw [chartMode_norm S hA fit s hmhb]
      exact (mul_le_mul_of_nonneg_right hT ENNReal.toReal_nonneg).trans_eq (one_mul _)
    rw [chartMode_norm S hA fit s hmb] at hwb
    linarith
  -- the adjoint step
  have hE0 : 0 < E := by linarith
  obtain ⟨hF, rhs, hrhs, hpair⟩ := transfer_adjoint_tests (liouvillianDomain B.levels.energy)
    (physicalLiouvillian B.levels.energy) (physicalLiouvillian_symmetric B.levels.energy)
    ιV hV T hTD hC hE hdef (chartMode S (4*R) s b) hwD hwCw (highTransfer B.levels.energy E)
    (canonical_highTransfer_cutoff B.levels hE0)
  set F := T.adjoint (highTransfer B.levels.energy E (T (chartMode S (4*R) s b))) with hFdef
  have hFn : ‖F‖ ≤ Cw / E :=
    hF.trans (by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_right hT (by positivity)).trans_eq (one_mul _))
  have hrn : ‖rhs‖ ≤ Cr :=
    hrhs.trans (mul_le_mul_of_nonneg_left (by linarith) hCw)
  -- chart pullbacks
  let Fs : Phys → ℂ := fun y => F (greenProjection S y, s)
  let Gs : Phys → ℂ := fun y => rhs (greenProjection S y, s)
  obtain ⟨hFs, hFsn⟩ := chart_pull_memLp S hA fit s F
  obtain ⟨hGs, hGsn⟩ := chart_pull_memLp S hA fit s rhs
  have sub3 : ball (0:Phys) (3*R) ⊆ closedBall 0 (4*R) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have mono3 : volume.restrict (ball (0:Phys) (3*R)) ≤ volume.restrict (closedBall (0:Phys) (4*R)) :=
    Measure.restrict_mono_set _ sub3
  have hFs3 : MemLp Fs 2 (volume.restrict (ball (0:Phys) (3*R))) := hFs.mono_measure mono3
  have hGs3 : MemLp Gs 2 (volume.restrict (ball (0:Phys) (3*R))) := hGs.mono_measure mono3
  have nF : ‖hFs3.toLp Fs‖ ≤ Cw / E := by
    rw [Lp.norm_toLp]
    refine le_trans ?_ hFn
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top F)
      ((eLpNorm_mono_measure _ mono3).trans hFsn)
  have nG : ‖hGs3.toLp Gs‖ ≤ Cr := by
    rw [Lp.norm_toLp]
    refine le_trans ?_ hrn
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top rhs)
      ((eLpNorm_mono_measure _ mono3).trans hGsn)
  -- the distributional equation in the chart
  have outside (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsφ : tsupport φ ⊆ ball 0 (3*R))
      (y : Phys) (hy : y ∉ closedBall (0:Phys) (4*R)) :
      φ y = 0 ∧ hamiltonianTest (finiteCoulomb a Rn) φ y = 0 := by
    have hy' : y ∉ tsupport φ := fun h => hy (sub3 (hsφ h))
    have h0 := image_eq_zero_of_notMem_tsupport hy'
    have hΔ : Δ φ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy' (tsupport_laplacian_subset hφ h))
    refine ⟨h0, ?_⟩
    simp [hamiltonianTest, h0, hΔ]
  have heq : HasHamiltonianOn (finiteCoulomb a Rn) Fs Gs (ball (0:Phys) (3*R)) := by
    apply HasHamiltonianOn.of_test_operator a Rn isOpen_ball hFs3 hGs3
    intro φ hφ hc hsφ
    have hφc : (fun y => (φ y : ℂ)) ∈ V :=
      ⟨Complex.ofRealCLM.contDiff.comp hφ, hc.comp_left Complex.ofReal_zero,
        (tsupport_comp_subset Complex.ofReal_zero _).trans hsφ⟩
    have hp := hpair ⟨_, hφc⟩
    change inner ℂ (chartMode S (4*R) s (coulombTest a Rn (fun y => (φ y : ℂ)))) F =
      inner ℂ (chartMode S (4*R) s (fun y => (φ y : ℂ))) rhs at hp
    rw [chartMode_inner S hA fit s (memH ⟨_, hφc⟩), chartMode_inner S hA fit s (memB ⟨_, hφc⟩)] at hp
    have l1 : (∫ y, hamiltonianTest (finiteCoulomb a Rn) φ y • Fs y) =
        ∫ y in closedBall (0:Phys) (4*R),
          conj (coulombTest a Rn (fun y => (φ y : ℂ)) y) * F (greenProjection S y, s) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0:Phys) (4*R))
        (fun y hy => by simp [(outside φ hφ hsφ y hy).2])]
      apply setIntegral_congr_fun measurableSet_closedBall
      intro y _
      simp only [coulombTest_ofReal a Rn hφ y, Complex.conj_ofReal, Complex.real_smul, Fs]
    have l2 : (∫ y, φ y • Gs y) =
        ∫ y in closedBall (0:Phys) (4*R), conj ((φ y : ℂ)) * rhs (greenProjection S y, s) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0:Phys) (4*R))
        (fun y hy => by simp [(outside φ hφ hsφ y hy).1])]
      apply setIntegral_congr_fun measurableSet_closedBall
      intro y _
      simp only [Complex.conj_ofReal, Complex.real_smul, Gs]
    rw [l1, l2]
    exact hp
  -- interior H² with Coulomb singularities
  obtain ⟨d, hd⟩ := hell Fs Gs hFs3 hGs3 heq
  let g : Phys → ℂ := fun y => (ψ y : ℂ) * Fs y
  have hg2 : MemH2On g univ := ⟨d⟩
  have hh2 : h2NormOn g univ ≤ Tell * (Cw + Cr) :=
    (h2NormOn_le d).trans (hd.trans (mul_le_mul_of_nonneg_left
      (add_le_add (nF.trans (div_le_self hCw hE)) nG) hTell.le))
  -- the L² norm of the cut-off readout decays
  have hgL : ‖hg2.memLp.toLp g‖ ≤ Dψ * (Cw / E) := by
    rw [Lp.norm_toLp, Measure.restrict_univ]
    have hind : g = (ball (0:Phys) (3*R)).indicator g := by
      funext y
      by_cases hy : y ∈ ball (0:Phys) (3*R)
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        simp [g, image_eq_zero_of_notMem_tsupport (fun h => hy (hsψ h))]
    have e1 : eLpNorm g 2 volume = eLpNorm g 2 (volume.restrict (ball (0:Phys) (3*R))) := by
      conv_lhs => rw [hind]
      exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet
    have e2 : eLpNorm g 2 (volume.restrict (ball (0:Phys) (3*R))) ≤
        ENNReal.ofReal Dψ * eLpNorm Fs 2 (volume.restrict (ball (0:Phys) (3*R))) := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Complex.continuous_ofReal.comp hψ.continuous).aestronglyMeasurable.mul
          hFs3.aestronglyMeasurable)
      refine ae_of_all _ fun y => ?_
      show ‖(ψ y : ℂ) * Fs y‖ ≤ Dψ * ‖Fs y‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbψ y) (norm_nonneg _)
    rw [e1]
    have hfin : eLpNorm Fs 2 (volume.restrict (ball (0:Phys) (3*R))) ≠ ⊤ := hFs3.eLpNorm_ne_top
    calc (eLpNorm g 2 (volume.restrict (ball (0:Phys) (3*R)))).toReal
        ≤ (ENNReal.ofReal Dψ * eLpNorm Fs 2 (volume.restrict (ball (0:Phys) (3*R)))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) e2
      _ = Dψ * ‖hFs3.toLp Fs‖ := by
          rw [Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hDψ.le]
      _ ≤ Dψ * (Cw / E) := mul_le_mul_of_nonneg_left nF hDψ.le
  -- Gagliardo–Nirenberg
  have hgn := hGNb g hg2
  have hE14 : 0 < E ^ (-(1/4:ℝ)) := Real.rpow_pos_of_pos hE0 _
  have hDnn : 0 ≤ D := by positivity
  let Sv := D * E ^ (-(1/4:ℝ))
  have hSv : 0 ≤ Sv := by positivity
  have hval : K * ‖hg2.memLp.toLp g‖ ^ (1/4:ℝ) * h2NormOn g univ ^ (3/4:ℝ) ≤ Sv := by
    have hl := Real.rpow_le_rpow (norm_nonneg _) hgL (by norm_num : (0:ℝ) ≤ 1/4)
    have hh := Real.rpow_le_rpow (h2NormOn_nonneg hg2) hh2 (by norm_num : (0:ℝ) ≤ 3/4)
    calc K * ‖hg2.memLp.toLp g‖ ^ (1/4:ℝ) * h2NormOn g univ ^ (3/4:ℝ)
        ≤ K * (Dψ * (Cw / E)) ^ (1/4:ℝ) * (Tell * (Cw + Cr)) ^ (3/4:ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl hK.le) hh
            (Real.rpow_nonneg (h2NormOn_nonneg hg2) _) (by positivity)
      _ = Sv := by
          have e : Dψ * (Cw / E) = (Dψ * Cw) * E⁻¹ := by ring
          rw [e, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hE0.le,
            ← Real.rpow_neg hE0.le]
          simp only [Sv, D]
          ring
  have hgae : ∀ᵐ y ∂volume, ‖g y‖ ≤ Sv := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
    have he := hy.trans (eLpNormEssSup_le_eLpNorm_top.trans
      (hgn.trans (ENNReal.ofReal_le_ofReal hval)))
    simpa [ENNReal.toReal_ofReal hSv] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  -- the readout against the actual mollifier probe
  let mm := floorMollifierAt η r
  let mx : Phys → ℂ := fun y => (mm (x - y) : ℂ)
  have hmc : Continuous (fun y => mm (x - y)) :=
    (hη.continuousAtScale r).comp (continuous_const.sub continuous_id)
  have suppx (y : Phys) (hy : mm (x - y) ≠ 0) : ‖y‖ ≤ R := by
    have h := hη.supportAtScale hr x hy
    rw [mem_ball, dist_eq_norm] at h
    have := norm_sub_le (y - x) (-x)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    linarith
  have hmcs : HasCompactSupport (fun y => mm (x - y)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) R)
      (fun y hy => mem_closedBall_zero_iff.mpr (suppx y hy))
  have hmint : Integrable (fun y => mm (x - y)) volume := hmc.integrable_of_hasCompactSupport hmcs
  have hmx : MemLp mx 2 (volume.restrict (closedBall (0:Phys) (4*R))) :=
    test_memLp (Complex.continuous_ofReal.comp hmc) (hmcs.comp_left Complex.ofReal_zero) _
  rw [collarProbe_chart S hR fit s, mollifierProbe_chart S hR fit hη x hr hloc s,
    ← ContinuousLinearMap.adjoint_inner_right, chartMode_inner S hA fit s hmx]
  change ‖∫ y in closedBall (0:Phys) (4*R), conj (mx y) * Fs y‖ ≤ Sv
  have zero_out : ∀ y, y ∉ closedBall (0:Phys) (4*R) → conj (mx y) * Fs y = 0 := by
    intro y hy
    have : mm (x - y) = 0 := by
      by_contra hne
      exact hy (mem_closedBall_zero_iff.mpr ((suppx y hne).trans (by linarith)))
    simp [mx, this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero_out]
  calc ‖∫ y, conj (mx y) * Fs y‖ ≤ ∫ y, Sv * mm (x - y) := by
        refine norm_integral_le_of_norm_le (hmint.const_mul Sv) ?_
        filter_upwards [hgae] with y hy
        have hnn : 0 ≤ mm (x - y) := hη.nonnegAtScale hr _
        rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        by_cases hm : mm (x - y) = 0
        · rw [hm]; simp
        · have hψ1 : ψ y = 1 := hoψ y (mem_closedBall_zero_iff.mpr (suppx y hm))
          have : g y = Fs y := by simp [g, hψ1]
          rw [this] at hy
          rw [mul_comm Sv]
          exact mul_le_mul_of_nonneg_left hy hnn
    _ = Sv := by rw [integral_const_mul, hη.massAtScale hr x, mul_one]

/-- **The warm positive density floor from the graph estimate.** With
`NewtonEnclosedMassLaw` discharged by `newtonEnclosedMassLaw`, the readouts
`EventualSpectatorReadouts` of the actual Gibbs cells follow from the open
graph estimate (1) and the published Gagliardo–Nirenberg inequality. -/
theorem eventualSpectatorReadouts_of_graphEstimate {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hGN : SpectatorInterpolation) (graph : CollarDampedGraphEstimate Λ M β) :
    EventualSpectatorReadouts Λ M β :=
  eventualSpectatorReadouts_of_highTransferTail M hβ newtonEnclosedMassLaw
    (collarDampedHighTransferTail_of_graphEstimate M hGN graph)

/-! ## Narrowing (1) to the pathwise residual of the transfer kets -/

/-- The transfer ket `B_f ψ_j` of the actual damped probe at the canonical
eigenstate `ψ_j`. The thermal probe `T f` is the Hilbert–Schmidt column of
these kets with the square-root Gibbs weight of the input. -/
def GibbsCell.dampedTransferKet {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (u : Mode (Λ.supercell l hl)) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys}
    (hp : Measurable pos) (f : Mode (Λ.supercell l hl)) (j : ℕ) :
    SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) :=
  (allProbeColumn (Λ.supercell l hl) u hu
    (fun n => sectorDamping (Λ.supercell l hl) n hε hh hp) (B.fermionKet j) f).val

theorem GibbsCell.dampedTransferKet_cost {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ}
    {hl : 1 ≤ l} (B : GibbsCell M β l hl) (u : Mode (Λ.supercell l hl)) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys}
    (hp : Measurable pos) (f : Mode (Λ.supercell l hl)) :
    Summable fun j => canonicalGibbs B.levels j * ‖B.dampedTransferKet u hu hε hh hp f j‖^2 := by
  have bound (j : ℕ) : canonicalGibbs B.levels j * ‖B.dampedTransferKet u hu hε hh hp f j‖^2 ≤
      canonicalGibbs B.levels j * ‖f‖^2 := by
    apply mul_le_mul_of_nonneg_left _ (canonicalGibbs_pos _ _).le
    apply pow_le_pow_left₀ (norm_nonneg _)
    have normψ : ‖B.fermionKet j‖ = 1 := B.ortho.norm_eq_one j
    have := allProbeColumn_le (Λ.supercell l hl) u hu
      (fun n => sectorDamping (Λ.supercell l hl) n hε hh hp)
      (fun n => sectorDamping_norm_le _ n hε hh hp) (B.fermionKet j) f
    rw [normψ, mul_one] at this
    exact this
  exact Summable.of_nonneg_of_le (fun j => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _))
    bound ((canonicalGibbs_summable B.levels).mul_right _)

theorem GibbsCell.dampedThermalProbe_column {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ}
    {hl : 1 ≤ l} (B : GibbsCell M β l hl) (u : Mode (Λ.supercell l hl)) (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys}
    (hp : Measurable pos) (f : Mode (Λ.supercell l hl)) :
    B.dampedThermalProbe u hu hε hh hp f =
      B.thermalColumn (B.dampedTransferKet u hu hε hh hp f)
        (B.dampedTransferKet_cost u hu hε hh hp f) := rfl

/-- **The pathwise residual estimate.** The data of
`CollarDampedGraphEstimate`, but stated for the transfer kets
`v_j = B_φ ψ_j` themselves: each lies in the many-body kinetic H² domain, its
residual `r_j = (H − E_j) v_j` against the actual Coulomb Hamiltonian is
Gibbs-square-summable, and the residual differs from the transfer kets
`B_{h_K φ} ψ_j` of the local operator by at most `C ‖φ‖` in the Gibbs-weighted
square sum. -/
def CollarDampedResidualEstimate (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (Kd : ℝ),
    ∃ (m : ℕ) (a : Fin m → ℝ) (Rn : Fin m → Phys) (C : ℝ), 0 ≤ C ∧
    ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl)
      (pos : Cell → Phys) (hp : Measurable pos),
      (∀ θ, collarBump (mul_pos two_pos hR) (pos θ) =
        collarField (Λ.supercell l hl) (mul_pos two_pos hR) θ) →
      ∀ (s : Fin 2) (u : Mode (Λ.supercell l hl)) (hu : ‖u‖ = 1), modeSpin s u →
      (∀ᵐ t ∂spaceSpinMeasure (Λ.supercell l hl),
        t.1 ∉ greenProjection (Λ.supercell l hl) '' closedBall 0 R → u t = 0) →
      (∃ g : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) u),
        ‖probeKinOp (Λ.supercell l hl) u g‖ ≤ Kd) →
      ∀ φ : Phys → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (3*R) →
        ∃ r : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3),
          Summable (fun j => canonicalGibbs B.levels j * ‖r j‖^2) ∧
          (∀ j, ∃ graph : sectorMemH2 (Λ.supercell l hl)
              (B.dampedTransferKet u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
                (chartMode (Λ.supercell l hl) (4*R) s φ) j),
            ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
              ((B.levels.energy j : ℂ) •
                  B.dampedTransferKet u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
                    (chartMode (Λ.supercell l hl) (4*R) s φ) j + r j : SpaceSpinL2 _ _) x =
                sectorKinOp _ _ graph x + (coulomb M l hl B.green x : ℂ) *
                  B.dampedTransferKet u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
                    (chartMode (Λ.supercell l hl) (4*R) s φ) j x) ∧
          (∑' j, canonicalGibbs B.levels j *
            ‖r j - B.dampedTransferKet u hu hε.le (collarBump (mul_pos two_pos hR)).continuous.measurable hp
                (chartMode (Λ.supercell l hl) (4*R) s (coulombTest a Rn φ)) j‖^2) ≤
            (C * ‖chartMode (Λ.supercell l hl) (4*R) s φ‖)^2

/-- The pathwise residual estimate gives the Hilbert–Schmidt graph estimate (1),
through `thermalColumn_graph_defect`. -/
theorem collarDampedGraphEstimate_of_residual {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (res : CollarDampedResidualEstimate Λ M β) : CollarDampedGraphEstimate Λ M β := by
  intro R hR ε hε0 Kd
  have hε : 0 ≤ ε := hε0.le
  obtain ⟨m, a, Rn, C, hC, hres⟩ := res R hR ε hε0 Kd
  refine ⟨m, a, Rn, C, hC, ?_⟩
  filter_upwards [hres] with l hl' hl B pos hp hpos s u hu hus hsupp hkin φ hφ hc hsφ
  obtain ⟨r, hr, graph, bound⟩ := hl' hl B pos hp hpos s u hu hus hsupp hkin φ hφ hc hsφ
  let hb := (collarBump (mul_pos two_pos hR)).continuous.measurable
  let f := chartMode (Λ.supercell l hl) (4*R) s φ
  let fh := chartMode (Λ.supercell l hl) (4*R) s (coulombTest a Rn φ)
  obtain ⟨hg, hdef⟩ := B.thermalColumn_graph_defect (B.dampedTransferKet u hu hε hb hp f) r
    (B.dampedTransferKet u hu hε hb hp fh) (B.dampedTransferKet_cost u hu hε hb hp f) hr
    (B.dampedTransferKet_cost u hu hε hb hp fh) (fun j => (graph j).choose)
    (fun j => (graph j).choose_spec)
  refine ⟨hg, ?_⟩
  rw [B.dampedThermalProbe_column u hu hε hb hp fh]
  have hsq := hdef.trans bound
  have hnn : 0 ≤ C * ‖f‖ := mul_nonneg hC (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn (by norm_num : (2:ℕ) ≠ 0)).1 hsq

/-- **The warm positive density floor from the pathwise residual estimate.** -/
theorem eventualSpectatorReadouts_of_residualEstimate {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hGN : SpectatorInterpolation) (res : CollarDampedResidualEstimate Λ M β) :
    EventualSpectatorReadouts Λ M β :=
  eventualSpectatorReadouts_of_graphEstimate M hβ hGN (collarDampedGraphEstimate_of_residual M res)

end ThermalCrystals.PhysicalBoundary
