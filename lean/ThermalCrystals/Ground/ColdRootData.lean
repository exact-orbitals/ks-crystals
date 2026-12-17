import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.ColdCountSource
import ThermalCrystals.Ground.ColdPhysicalLaw
import ThermalCrystals.Ground.TwoHoleTheoremMFinalChart
import ThermalCrystals.Ground.G1RetainedTail
import ThermalCrystals.Ground.TwoHoleLiftBase

/-! # Geometry and external source at every retained degree

Use the test chart at δ/2 for the multiplier. The depth-three source
at δ uses a separate tail at δ/4. It works for every Green representative,
including one subsequently selected by the tail of the kinetic mode.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GateKinetic GroundCell

variable {Λ : Lattice}

private theorem windowOfChart {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : 2 ≤ M.q*l^3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {c R : Phys} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (chart : TheoremMTestChart E hN (Nat.sub_add_cancel hN).symm g c R (δ/2) L) :
    Nonempty (RootWindow E hN g c R δ L) := by
  refine ⟨⟨hδ, hL, chart.inj, ?_, chart.cut, chart.left, chart.right, chart.cont,
    ⟨chart.Bd, chart.inc⟩, ⟨chart.Bs, chart.selected⟩⟩⟩
  simpa only [cellPoint_sub_phys] using chart.sep0

/-- One raw source for all W₁ observations at the retained tail radius.
The same cell supplies the generating tail at δ/4 for the wide
mode. Its radius o is fixed before the smear. The caller chooses
g before the raw jet and the weight after it. -/
theorem physicalRootDataAt (h2B : twoHole_conormal_tail_2B_statement)
    (M : NeutralMotif Λ) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    {r₀ s₀ : ℝ} (hc : TwoHoleCentreData M c p r₀ s₀) (m : ℕ)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    let R := crystalNucleus M p
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ t : ℝ, 0 < t ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ o : ℝ, 0 < o ∧
    ∃ rB : ℝ, 0 < rB ∧ ∃ sB : ℝ, 0 < sB ∧
    ∀ L : ℝ, 0 < L → L ≤ t →
    ∀ (μ : NeutralSmear) {ρ : ℝ}, GreenSmear ρ μ.profile → ρ ≤ ρ₀ →
    ∃ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∃ Csh CB : ℝ, 0 ≤ CB ∧
    ∀ l ≥ N, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3),
      TwoHoleTailCell M c R (centreCharge M c) (centreCharge M R)
        m (m+1) 1 (ε/2) (δ/4) rB sB o μ ρ Csh CB l hl E hN ∧
      ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
      Nonempty (RootWindow E hN g c R δ L) ∧
      ∀ d ≤ m, ∀ i : Fin (2*d+1), ∃ Y, DegreeExternal E hN g c R δ L d i Y ∧
        mixedJetNormSq Y (d+1) 2 ≤ D^2 ∧
        ∀ w : TwoHoleWeightW1, ∃ T : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys →
            ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2),
          IsMixedSobolevJet (d+1) 2 T ∧ mixedJetNormSq T (d+1) 2 ≤ D^2 ∧
          (fun z => E.twoHolePhysicalSmoothMask c R (2*δ)
            (E.twoHolePhysicalSmoothMask c R δ (E.twoHoleWeightW1Mul μ c R (centreCharge M c) (centreCharge M R)
              (o+ρ) w (Y [] [] z)))) =ᵐ[volume.restrict (ball (0 : PartialWaveSpace d × Phys) L)] T [] [] := by
  intro R
  obtain ⟨d₀, hd₀, data⟩ := twoHole_lifted_sources_G1_retained_of_2B h2B M c p r₀ s₀ hc m ε he he'
  obtain ⟨b, hb, chart⟩ := theoremM_test_chart M c p hc
  refine ⟨min d₀ b, lt_min hd₀ hb, ?_⟩
  intro δ hδ small
  obtain ⟨sd, sb⟩ := le_min_iff.mp small
  obtain ⟨r, hr, _, s, hs, _, rB, hrB, sB, hsB, ρ₀, hρ₀, o, ho, rows⟩ :=
    data δ hδ sd
  obtain ⟨a, ha, test⟩ := chart (δ/2) (half_pos hδ) ((half_le_self hδ.le).trans sb)
  refine ⟨min a (min r s), lt_min ha (lt_min hr hs), ρ₀, hρ₀, o, ho,
    rB, hr.trans_le hrB, sB, hs.trans_le hsB, ?_⟩
  intro L hL smallL μ ρ hμ hρ
  obtain ⟨la, ls⟩ := le_min_iff.mp smallL
  obtain ⟨lr, ls'⟩ := le_min_iff.mp ls
  obtain ⟨N, geom⟩ := test L hL la
  obtain ⟨Csh, _, CB, hCB, P, D, hD, family⟩ := rows μ hμ hρ
  refine ⟨max N P, D, hD, Csh, CB, hCB, ?_⟩
  intro l late hl E hN
  obtain ⟨n, q⟩ := max_le_iff.mp late
  have charge : centreCharge M R = M.charge p.1 := centreCharge_crystalNucleus M p
  refine ⟨?_, ?_⟩
  · rw [charge]
    exact (family l q hl E hN).1
  intro g
  obtain ⟨w⟩ := geom l n hl E hN (Nat.sub_add_cancel hN).symm g
  refine ⟨windowOfChart hδ hL w, ?_⟩
  intro d hd i
  obtain ⟨Y, jet, cap, radial, value⟩ := (family l q hl E hN).2 g d hd i .one 3 le_rfl
  refine ⟨Y, ⟨μ, o+ρ, r, s, D, lr, ls', ?_⟩, cap, ?_⟩
  · rw [charge]
    exact ⟨jet, cap, radial, value⟩
  intro weight
  obtain ⟨T, jt, ct, _, vt⟩ := (family l q hl E hN).2 g d hd i weight 2 (by decide)
  refine ⟨T, jt, ct, ?_⟩
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [value, vt] with z raw weighted hz
  obtain ⟨hx, hy⟩ := mem_chart_of_mem_ball (d := d) lr ls' hz
  simp only [raw hx hy, weighted hx hy, twoHoleDepthSmoothMask, E.twoHoleWeightW1Mul_one,
    ContinuousLinearMap.id_apply, show 8*δ/(2:ℝ)^3 = δ by ring,
    show 8*δ/(2:ℝ)^2 = 2*δ by ring, charge]
  have drop := physicalWeightAbsorb E μ hμ c R (centreCharge M c) (M.charge p.1) (o+ρ) hδ weight
  exact (DFunLike.congr_fun drop _).trans
    (E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl _)

end ThermalCrystals.Ground.ColdGain
