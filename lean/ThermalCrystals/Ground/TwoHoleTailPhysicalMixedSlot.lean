import ThermalCrystals.Ground.TwoHoleTailPhysicalRungSlice
import ThermalCrystals.Ground.TwoHoleTailPhysicalThreeReads
import ThermalCrystals.Ground.TwoHoleTailPhysicalGatedCut

/-! Pay the mixed drift at one legal slot from the three finite
first-y families of Cr. The test column is arbitrary, so the bound
also holds for the actual finite Cij without using its energy. -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

/-- Keep the raw finite column visible. The expression in wide is
the column of the quotient family with this exact shift sequence. -/
abbrev PhysicalMixedSlot {F A K : Type} [NormedAddCommGroup F]
    [ipF : InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (G : AngularChartDomain F A (Lp K 2 μ) 3) (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ)
    (j₀ m₀ N j : ℕ) (ε δ E₁ : ℝ) (step : ℕ → ℝ) (S : Phys → F →L[ℂ] F)
    (T R : F →L[ℂ] F) (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (c d : ℝ) : Prop :=
  ∀ {Ncol : ℕ} (Cr : ConormalChartColumns G.kinetic Ncol),
    (∀ (i : Fin 3) (m : ℕ),
      let h := step m • EuclideanSpace.single i (1:ℝ)
      PhysicalWiderRoot G J χ (fun w => (step m)⁻¹ •
        ((S h).compLp (Cr.column w) - Cr.column w)) j₀ m₀ (N+1) ε δ E₁) →
    ∀ (w : List ConormalGenerator) (st : ConormalStage), w.length ≤ j₀ → st.slot ≤ m₀+2 →
      0 ≤ st.lemA ε → ∀ u : Lp F 2 μ,
      ∃ V : Fin 3 → Lp F 2 μ, (∀ i, ‖V i‖^2 ≤ E₁) ∧ ∀ᵐ x ∂μ,
        let f := angularTail st.lemK u x
        let v := angularTail st.lemK (Cr.column w) x
        let slotWeight := angularWeight (st.lemA ε) δ ‖x‖ * χ j ‖x‖
        let p := slotWeight^2 • (J j).full ((J j).full f)
        ‖(c*d) • (B p (T v) - B (R p) v)‖ ≤
          32 * ‖slotWeight • (J j).full f‖ * Real.sqrt (∑ i, ‖V i x‖^2)

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] (E : Q →L[ℂ] K) (inj : Function.Injective E)
    {b : ℝ} (mY : MeasurableSet (ball (0:Phys) b))

local instance mixedSlotGraphIP (E : Q →L[ℂ] K) {Y : Set Phys} (mY : MeasurableSet Y) :
    InnerProductSpace ℂ ↥(graph (embed E mY)) :=
  instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
    (Q := ↥(supported Q mY)) (K := K) (embed E mY)

local notation "G₀" => (supportedChart E inj mY)

theorem physical_mixed_slot {h₀ : ℝ} (hh₀ : 0 < h₀) (width : h₀ ≤ b/32)
    {top : ℕ} (room : (2*(top:ℝ)+2)*h₀ ≤ b/4) {j₀ m₀ N : ℕ} (depth : 2*N+3 ≤ top)
    (j : ℕ) (hj : j ≤ 2*N+2)
    (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (off : ∀ y ∉ ball (0:Phys) b, η y = 0) (flat : EqOn η (fun _ => 1) (ball (0:Phys) (b/2)))
    (h k : Phys) (small : ‖h‖+‖k‖ < h₀) (ok : ∀ y ∉ ball (0:Phys) b, η (y-k) = 0)
    (T W L : K →L[ℂ] K) (fac : T.adjoint = T ∧ (∀ v, L (W v) = T v) ∧ ‖L‖ ≤ 1)
    (c d : ℝ) (hs : |c| * ‖h‖ ≤ 1) (ks : |d| * ‖k‖ ≤ 1)
    (J : ℕ → (G₀).Mask)
    (read : ∀ v, ∀ᵐ y ∂μ, (J j).value v y = rootRadialCut h₀ j y • T (v y))
    (wideRead : ∀ v, ∀ᵐ y ∂μ, (J (j+1)).value v y = rootRadialCut h₀ (j+1) y • W (v y))
    {χ : ℕ → ℝ → ℝ} {t c₀ ε δ E₁ : ℝ} (cuts : PhysicalRootCutoffs top t c₀ χ)
    (hδ : 0 < δ) (step : ℕ → ℝ) (nz : ∀ m, step m ≠ 0)
    (unit : ∀ m, |step m| ≤ 1) (lim : Tendsto step atTop (𝓝 0)) :
    let S := graphShift E mY η sm cp off
    let R := graphShift E mY _ (contDiff_shift sm k) (hasCompactSupport_shift cp k) ok (-k)
    let B := driftForm E inj mY η h (contDiff_shift sm h) (hasCompactSupport_shift cp h)
    PhysicalMixedSlot
      (ipF := instInnerProductSpaceComplexSubtypeJetMemSubmoduleGraph
        (Q := ↥(supported Q mY)) (K := K) (embed E mY))
      G₀ J χ j₀ m₀ N j ε δ E₁ step S (S k) R B c d := by
  intro S R B
  let G : AngularChartDomain (graph (embed E mY)) (supported Q mY) (Lp K 2 μ) 3 := G₀
  letI : TopologicalSpace.SeparableSpace ↥(supported Q mY) :=
    separable_of_embedding (embed E mY) (embed_injective E inj mY)
  letI : TopologicalSpace.SeparableSpace ↥(graph (embed E mY)) :=
    @separable_of_embedding ↥(graph (embed E mY)) (Lp K 2 μ) _ (mixedSlotGraphIP E mY) _ _ _ _ _
      G.kinetic (G.embed_inj.comp G.spec_inj)
  unfold PhysicalMixedSlot
  intro Ncol Cr wide w st hw hst ha u
  let ipG := mixedSlotGraphIP E mY
  let col := @ConormalChartColumns.column _ _ _ ipG _ _ _ _ Cr w
  let axis : Fin 3 → ℕ → Phys := fun i m => step m • EuclideanSpace.single i (1:ℝ)
  let M := fun i m => cutShift (B := K) _ (cutMul η sm cp) (axis i m)
  have inside (y : Phys) (hy : rootRadialCut h₀ (j+1) y ≠ 0) : η y = 1 := by
    have sy := physical_radial_root_support hh₀ room (j+1) (by omega) (subset_tsupport _ hy)
    exact flat (closedBall_subset_ball (by linarith only [hh₀, width] : b/4 < b/2) sy)
  have mem := (cuts.smooth (j+1)).continuous.memLp_top_of_hasCompactSupport (cuts.compact (j+1)) μ
  have one (r : ℝ) : |χ (j+1) r| ≤ 1 :=
    (abs_of_nonneg (cuts.pos _ _)).trans_le (cuts.unit _ _)
  have weak (i : Fin 3) :
      WeakTo (fun m => (yQuot i (step m)).compLp (G.kinetic.compLp col))
        ((G.dy i).compLp col) :=
    chart_yQuot_weakTo_full (E := embed E mY) (embed_injective E inj mY) col i step nz unit lim
  have reads := physical_three_wider_reads G Cr J χ step
    (fun i m => S (axis i m)) M
    (fun i m => graphShift_kinetic E mY η sm cp off (axis i m) inj)
    (chart_norming (embed E mY) (embed_injective E inj mY)) (N := N) (j₀ := j₀) (m₀ := m₀)
    (E₁ := E₁) (ε := ε) hδ wide j hj w hw st hst ha mem (cuts.meas _) one W
    (rootRadialCut h₀ (j+1)) wideRead
    (fun i m => physical_inner_cut_read (J (j+1)).value (rootRadialCut h₀ (j+1)) η
      (cutMul η sm cp) W wideRead inside i (step m))
    weak
  let V : Fin 3 → Lp (graph (embed E mY)) 2 μ := reads.choose
  have bound := reads.choose_spec.1
  have values := reads.choose_spec.2
  have payAt := physical_double_rung_slice E inj mY hh₀ width room j (by omega)
    η sm cp off flat h k small ok T W L fac c d hs ks (J j) read cuts
  let tail := @angularTail _ _ ipG _ st.lemK
  let f : Phys → ↥(graph (embed E mY)) := fun x => (tail u).1 x
  let v : Phys → ↥(graph (embed E mY)) := fun x => (tail col).1 x
  let slices (i : Fin 3) : Phys → ↥(graph (embed E mY)) := fun x => (V i).1 x
  refine ⟨V, bound, values.mono ?_⟩
  intro x hx
  have slice := payAt x (st.lemA ε) hδ (f x) (v x) (fun i => slices i x) (by
    intro i
    filter_upwards [hx i] with z hz
    change (G₀).kinetic (slices i x) z =
      (angularWeight (st.lemA ε) δ ‖x‖ * χ (j+1) ‖x‖) •
        (rootRadialCut h₀ (j+1) z • W ((G₀).dy i (v x) z))
    refine Eq.trans ?_ (Eq.trans hz ?_)
    · rfl
    · rfl)
  exact slice

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
