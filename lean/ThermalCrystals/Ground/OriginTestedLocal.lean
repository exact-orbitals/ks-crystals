import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.SelectedOriginLocal3
import ThermalCrystals.Ground.TestedLowerAxis
import ThermalCrystals.Ground.TheoremJSecondTraceLebesgue

/-! Read the continuous representative at the axis via the product-ball limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport ThinTrace AxisBootstrap

private theorem read_average {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {F : Chart d → H} (A : H →L[ℝ] ℂ)
    {b L : ℝ} {y : Phys} {g : Chart d → ℂ} {v : H}
    (hf : IntegrableOn F (ball 0 b)) (hy : ‖y‖ < L) (fit : L ≤ b)
    (hg : ContinuousOn g (ball 0 L))
    (rep : (fun z => A (F z)) =ᵐ[volume.restrict (ball 0 L)] g)
    (lim : Tendsto (fun t : ℝ => ⨍ z in ball ((0 : PartialWaveSpace d),y) t, F z)
      (𝓝[>] 0) (𝓝 v)) : g (0,y) = A v := by
  have inside : ((0,y) : Chart d) ∈ ball 0 L := by
    rw [mem_ball_zero_iff,Prod.norm_def,norm_zero,max_lt_iff]
    exact ⟨(norm_nonneg _).trans_lt hy,hy⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp isOpen_ball _ inside
  have hs := tendsto_setAverage_ball_of_ae_eq (μ := (volume : Measure (Chart d)))
    (f := fun z => A (F z)) (g := g) (x := (0,y)) hr
    ((ae_restrict_iff' measurableSet_ball).mp (ae_restrict_of_ae_restrict_of_subset sub rep))
    (hg.mono sub)
  refine tendsto_nhds_unique hs ((A.continuous.continuousAt.tendsto.comp lim).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have it := hf.mono_set ((ball_subset_ball ht.2.le).trans (sub.trans (ball_subset_ball fit)))
  change A (⨍ z in ball ((0 : PartialWaveSpace d),y) t, F z) =
    ⨍ z in ball ((0 : PartialWaveSpace d),y) t, A (F z)
  rw [setAverage_eq,setAverage_eq,map_smul,← A.integral_comp_comm it]

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K₂" => ColumnSpace' S (M.q*l^3-2)

/-- The test is fixed at 2s. Its trace pairing therefore ignores the inner mask at s. -/
theorem physical_axis_eq (hN : 2 ≤ M.q*l^3) (c R : Phys) (Z ζ : ℝ)
    {s b L : ℝ} (hs : 0 < s) {d : ℕ} (a : Fin (2*d+1)) (ξ : K₂)
    (fixed : E.twoHolePhysicalSmoothMask c R (2*s) ξ = ξ) (u : Chart d → ℂ)
    (cont : ContinuousOn u (ball 0 L))
    (rep : u =ᵐ[volume.restrict (ball 0 L)] E.twoHoleTestedScalar hN c R d a ξ)
    (fit : L ≤ b) (hint : IntegrableOn (fun z =>
      E.twoHolePhysicalSmoothMask c R s (E.twoHoleLiftedMode hN c R Z ζ d a z)) (ball 0 b))
    {y : Phys} (hy : ‖y‖ < L)
    (lim : Tendsto (fun t : ℝ => ⨍ z in ball ((0 : PartialWaveSpace d),y) t,
      E.twoHolePhysicalSmoothMask c R s (E.twoHoleLiftedMode hN c R Z ζ d a z))
      (𝓝[>] 0) (𝓝 (Real.exp (ζ * ‖y‖) • E.twoHoleSecondTrace hN c R Z ζ s d a y))) :
    u (0,y) = inner ℂ ξ
      (E.twoHolePhysicalSmoothMask c R (2*s) (E.twoHoleSecondTrace hN c R Z ζ s d a y)) := by
  have pos : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have fs : E.twoHolePhysicalSmoothMask c R s ξ = ξ := by
    have h := twoHoleSmoothMask_comp_of_two_le' S (M.q*l^3-2) (cellPoint S c) (cellPoint S R)
      (div_pos hs pos) (show 2 * (s / (l:ℝ)) ≤ 2*s/(l:ℝ) by rw [mul_div_assoc]) ξ
    change E.twoHolePhysicalSmoothMask c R s (E.twoHolePhysicalSmoothMask c R (2*s) ξ) =
      E.twoHolePhysicalSmoothMask c R (2*s) ξ at h
    rwa [fixed] at h
  have drop (w : ℝ) (hw : E.twoHolePhysicalSmoothMask c R w ξ = ξ) (v : K₂) :
      inner ℂ ξ (E.twoHolePhysicalSmoothMask c R w v) = inner ℂ ξ v := by
    have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleSmoothMask S (M.q*l^3-2) (cellPoint S c) (cellPoint S R)
        (w/(l:ℝ))) ξ v
    change inner ℂ (E.twoHolePhysicalSmoothMask c R w ξ) v =
      inner ℂ ξ (E.twoHolePhysicalSmoothMask c R w v) at h
    exact h.symm.trans (congrArg (fun t : K₂ => inner ℂ t v) hw)
  let A := (innerSL ℂ ξ).restrictScalars ℝ
  let g := fun z : Chart d => Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖) • u z
  have hg : ContinuousOn g (ball 0 L) := by
    have cw : Continuous (fun z : Chart d => Real.exp (twoHoleKappa Z d * ‖z.1‖ + ζ * ‖z.2‖)) :=
      by fun_prop
    exact cw.continuousOn.smul cont
  have read := read_average (d := d) A hint hy fit hg (by
    filter_upwards [rep] with z hz
    dsimp only [g,twoHoleLiftedMode]
    rw [hz]
    change inner ℂ ξ (E.twoHolePhysicalSmoothMask c R s _) = _
    rw [drop s fs]
    exact map_smul A _ _) lim
  rw [map_smul] at read
  simp only [g,norm_zero,mul_zero,zero_add] at read
  rw [drop _ fixed]
  exact (smul_right_injective ℂ (Real.exp_pos (ζ * ‖y‖)).ne') read

end GroundCell

private theorem tested_axis_chart (jet : oneHole_trace_jet_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c R : Phys) {ρ Z σ ζ s : ℝ}
    (hc : OneHoleCentre M c ρ Z) (hσ : 0 < σ) (hζ : 0 ≤ ζ) (hs : 0 < s)
    (hσs : 64 * σ ^ 2 ≤ 40 * s ^ 2) (d : ℕ) :
    ∃ N : ℕ, ∀ l (hl : 1 ≤ l), N ≤ l →
      ∀ (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (a : Fin (2*d+1)) {b : ℝ},
      let S := Λ.supercell l hl
      let z := oneHoleMaskedTrace E c Z σ d a
      let P := selA S (GroundCell.spectators_eq_succ hn) (E.twoHolePhysicalSmoothMask c R s)
      let v := E.twoHoleSecondTrace hn c R Z ζ s d a
      ‖toCoordCLM S‖ * b < 1 / 2 → ‖toCoordCLM S‖ * b < s / (l : ℝ) →
      (∀ y : Phys, ‖y‖ < b →
        holeFactor (cellPoint S c) (σ / (l : ℝ)) (cellPoint S (R + y)) = 1) →
      ContinuousOn v (ball 0 b) →
      (v =ᵐ[volume.restrict (ball 0 b)] fun y => P z (cellPoint S (R + y))) →
      ∀ ξ, E.twoHolePhysicalSmoothMask c R (2*s) ξ = ξ →
      ∀ (L : ℝ), L ≤ b → ∀ u : Chart d → ℂ, ContinuousOn u (ball 0 L) →
      u =ᵐ[volume.restrict (ball 0 L)] E.twoHoleTestedScalar hn c R d a ξ →
      ∀ y : Phys, ‖y‖ < L → u (0,y) = inner ℂ ξ (E.twoHolePhysicalSmoothMask c R (2*s) (v y)) := by
  obtain ⟨N,data⟩ := maskedJet_remainder jet M c hc hσ d
  refine ⟨N,?_⟩
  intro l hl late E hn a b S z P v hfit hcell hh cv ae ξ fixed L fit u cont rep y hy
  let f := oneHoleMaskedLiftedProfile E c Z σ d a
  let V := fun (x : PartialWaveSpace d) (w : Phys) =>
    Real.exp (ζ * ‖w‖) • P (f x) (cellPoint S (R + w))
  have cw : Continuous (fun w : Phys => Real.exp (ζ * ‖w‖)) := by fun_prop
  have cg : ContinuousOn (fun w => Real.exp (ζ * ‖w‖) • v w) (ball 0 b) :=
    cw.continuousOn.smul cv
  have hint := E.integrableOn_selection_mode hn c R Z ζ s hfit d a
  refine E.physical_axis_eq hn c R Z ζ hs (d := d) a ξ fixed u cont rep fit hint hy ?_
  have rows := E.selectedSmallRows hn c R hζ hs hfit hcell (d := d) f z v
    (data l hl late E a) ae.symm
  refine pointwise_average (d := d) (V := V) hint cg ?_ rows
    (mem_ball_zero_iff.mpr (hy.trans_le fit))
  intro w t _ sub
  exact E.ae_selection_integral hn c R Z ζ σ s hζ hσ hσs hfit hh d a measurableSet_ball sub

namespace CFinalGDRetained
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

abbrev axisVector (s : ℝ) {d : ℕ} (a : Fin (2*d+1)) (j : ℕ) (y : Phys) :=
  let E := T.seq.ensemble j
  E.twoHolePhysicalSmoothMask c R (2*s)
    (E.twoHoleSecondTrace (T.two j) c R Z (M.charge T.p.1) s d a y)

/-- A single chart works for every scalar representative and every tested vector.
The two-hole scalar used by Theorem J is ungauged. -/
theorem tested_axis_cap (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement) {s : ℝ} (hs : 0 < s) (d : ℕ) :
    ∃ b > (0 : ℝ), ∀ᶠ j in atTop, ∀ (a : Fin (2*d+1)) (ξ : T.TestColumn j),
      (T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s) ξ = ξ →
      ∀ (L : ℝ), L ≤ b → ∀ u : Chart d → ℂ, ContinuousOn u (ball 0 L) →
      u =ᵐ[volume.restrict (ball 0 L)] (T.seq.ensemble j).twoHoleTestedScalar
        (T.two j) c R d a ξ →
      ∀ y : Phys, ‖y‖ < L → u (0,y) = inner ℂ ξ (T.axisVector s (d := d) a j y) := by
  obtain ⟨σ,hσ,_,hσs,r,hr,hρ,hcut,b,hb,hbr,chart⟩ :=
    nuclearTrace_cap T.seq c R T.pair.ne_centre.symm T.centre.radius_pos hs hs
  have hζ := (M.charge_pos T.p.1).le
  obtain ⟨N,trace⟩ := secondTrace_of_nuclearJet jet h4 M c T.p T.centre hσ
    hζ hs hσs hr hρ hcut d
  obtain ⟨N',applyRead⟩ := tested_axis_chart jet M c R T.centre hσ hζ hs hσs d
  refine ⟨b,hb,?_⟩
  filter_upwards [chart,T.seq.size_tendsto.eventually_ge_atTop N,
    T.seq.size_tendsto.eventually_ge_atTop N'] with j hj late late'
  intro a
  let E := T.seq.ensemble j
  obtain ⟨eq,hc,ae⟩ := trace _ (T.seq.size_pos j) late E (T.two j) a hbr hj.1 hj.2.1 hj.2.2
  exact applyRead _ (T.seq.size_pos j) late' E (T.two j) a hj.1 hj.2.1 hj.2.2
    (hc.continuousOn.congr eq) ae

end CFinalGDRetained
end ThermalCrystals.Ground
