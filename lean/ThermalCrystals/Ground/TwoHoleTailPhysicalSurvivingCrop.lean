import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientGate
import ThermalCrystals.Ground.TwoHoleTailYShiftKernel
import ThermalCrystals.Ground.TwoHoleTailPhysicalChartNorming

/-! A zero shift by the next radial cutoff keeps the inner gate
fixed. Both shifted spectator supports survive inside the chart. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ConormalInteriorStep

local notation "μ" => (volume : Measure Phys)

private theorem zero_shift_fixed {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (ρ : Phys → ℝ) (m : MemLp (fun y => (ρ y : ℂ)) ⊤ μ)
    (v : Lp K 2 μ) (flat : ∀ᵐ y ∂μ, v y ≠ 0 → ρ y = 1) :
    cutShift _ m 0 v = v := by
  apply Lp.ext
  filter_upwards [cutShift_ae _ m 0 v, flat] with y hy hp
  rw [hy, add_zero]
  by_cases hz : v y = 0
  · rw [hz, smul_zero]
  · rw [hp hz, Complex.ofReal_one, one_smul]

private theorem radial_zero_fixed {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ)
    (m : MemLp (fun y => (rootRadialCut h₀ (j+1) y : ℂ)) ⊤ μ)
    (v : Lp K 2 μ) (w : Phys → K) (read : ∀ᵐ y ∂μ, v y = rootRadialCut h₀ j y • w y) :
    cutShift _ m 0 v = v := by
  apply zero_shift_fixed (rootRadialCut h₀ (j+1)) m v
  filter_upwards [read] with y hy hn
  have nz : rootRadialCut h₀ j y ≠ 0 := by
    intro hz
    exact hn (hy.trans (by rw [hz, zero_smul]))
  apply radial_pad_plateau hh₀ j 0 (by simpa using hh₀) y
  simpa only [neg_zero, add_zero] using nz

private theorem radial_zero_norm {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (h₀ : ℝ) (j : ℕ) (m : MemLp (fun y => (rootRadialCut h₀ j y : ℂ)) ⊤ μ)
    (v : Lp Q 2 μ) : ‖cutShift _ m 0 v‖ ≤ ‖v‖ := by
  have unit (y : Phys) : |rootRadialCut h₀ j y| ≤ 1 := by
    unfold rootRadialCut variableRadialCut
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  simpa only [one_mul] using norm_cutShift_le (rootRadialCut h₀ j) unit 0 m v

private theorem radial_zero_survive {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {b : ℝ} (hb : 0 < b) (ρ : Phys → ℝ) (sub : ∀ y, ρ y ≠ 0 → ‖y‖ ≤ b/4)
    (η : Phys → ℝ) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (small : ‖h‖ + ‖k‖ < b/32)
    (m : MemLp (fun y => (ρ y : ℂ)) ⊤ μ) (v : Lp Q 2 μ) :
    ∀ᵐ y ∂μ, cutShift _ m 0 v y ≠ 0 → y ∈ ball (0:Phys) (31*b/32) ∧
      y+k ∈ ball (0:Phys) (31*b/32) ∧ η y = 1 ∧ η (y+h) = 1 ∧ η (y+k) = 1 := by
  filter_upwards [cutShift_ae _ m 0 v] with y hy hn
  have nz : ρ y ≠ 0 := by
    intro hz
    exact hn (hy.trans (by rw [hz, Complex.ofReal_zero, zero_smul]))
  have sy := sub y nz
  have sh : ‖y+h‖ < b/2 := (norm_add_le _ _).trans_lt (by linarith [norm_nonneg k])
  have sk : ‖y+k‖ < b/2 := (norm_add_le _ _).trans_lt (by linarith [norm_nonneg h])
  exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith),
    flat (mem_ball_zero_iff.mpr (by linarith)), flat (mem_ball_zero_iff.mpr sh),
    flat (mem_ball_zero_iff.mpr sk)⟩

private theorem crop_chart_norm {F K : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : F →L[ℂ] Lp K 2 μ) (injL : Function.Injective L) (z : graph L) :
    ‖(chart L injL).spectator z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [chart_norming L injL z]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E)

theorem physical_surviving_crop {b h₀ : ℝ} (hb : 0 < b) (hh₀ : 0 < h₀)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) (j : ℕ) (hj : j+1 ≤ top)
    (η : Phys → ℝ) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (small : ‖h‖ + ‖k‖ < b/32)
    (mY : MeasurableSet (ball (0:Phys) b)) (J : (supportedChart E inj mY).Mask)
    (T : K →L[ℂ] K) (read : ∀ v, ∀ᵐ y ∂μ, J.value v y = rootRadialCut h₀ j y • T (v y)) :
    let G := supportedChart E inj mY
    let ρ := rootRadialCut h₀ (j+1)
    let V := ball (0:Phys) (31*b/32)
    ∃ off : ∀ y ∉ ball (0:Phys) b, ρ y = 0,
      let P := graphShift E mY ρ (radial_pad_smooth hh₀ (j+1)).1
        (radial_pad_smooth hh₀ (j+1)).2 off 0
      (∀ f, P (J.full f) = J.full f) ∧
      (∀ f, ‖(G.spectator (P f)).val‖ ≤ ‖f‖) ∧
      ∀ f, ∀ᵐ y ∂μ, (G.spectator (P f)).val y ≠ 0 → y ∈ V ∧ y+k ∈ V ∧
        η y = 1 ∧ η (y+h) = 1 ∧ η (y+k) = 1 := by
  intro G ρ V
  have sub (y : Phys) (hy : ρ y ≠ 0) : ‖y‖ ≤ b/4 :=
    mem_closedBall_zero_iff.mp (physical_radial_root_support hh₀ room (j+1) hj (subset_tsupport ρ hy))
  have off (y : Phys) (hy : y ∉ ball (0:Phys) b) : ρ y = 0 := by
    by_contra hn
    exact hy (mem_ball_zero_iff.mpr (by linarith [sub y hn]))
  refine ⟨off, ?_⟩
  intro P
  let sm := (radial_pad_smooth hh₀ (j+1)).1
  let cp := (radial_pad_smooth hh₀ (j+1)).2
  let m := cutMul ρ sm cp
  have spec (f : graph (embed E mY)) :
      (G.spectator (P f)).val = cutShift _ m 0 (G.spectator f).val :=
    congrArg (fun z : supported Q mY => z.val) (graphShift_spectator E mY ρ sm cp off 0 inj f)
  refine ⟨?_, ?_, ?_⟩
  · intro f
    apply (G.embed_inj.comp G.spec_inj)
    change G.kinetic (P (J.full f)) = G.kinetic (J.full f)
    have kin : G.kinetic (P (J.full f)) = cutShift _ m 0 (G.kinetic (J.full f)) :=
      graphShift_kinetic E mY ρ sm cp off 0 inj (J.full f)
    refine kin.trans ?_
    rw [J.kinetic]
    exact radial_zero_fixed hh₀ j m (J.value (G.kinetic f))
      (fun y => T (G.kinetic f y)) (read (G.kinetic f))
  · intro f
    rw [spec f]
    refine (radial_zero_norm h₀ (j+1) m (G.spectator f).val).trans ?_
    change ‖G.spectator f‖ ≤ ‖f‖
    exact crop_chart_norm (embed E mY) (embed_injective E inj mY) f
  · intro f
    rw [spec f]
    exact radial_zero_survive hb ρ sub η flat h k small m (G.spectator f).val

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
