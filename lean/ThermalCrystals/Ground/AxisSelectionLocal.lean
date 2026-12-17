import ThermalCrystals.Ground.ThinKSelectionLocal
import ThermalCrystals.Ground.RetainedDataLocal
import ThermalCrystals.Ground.OneHoleResidualAnnularRecover

/-! Failure of the retained readout forces nonvanishing on the physical axis. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private retained_readout from ThermalCrystals.Ground.RetainedDataLocal

namespace CFinalGDRetained

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)

local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The retained readout forces a nonvanishing physical axis, with both
cutoffs controlled by one-hole inputs on the original sequence. -/
theorem axis_not_tendsto_of_nuclearJet (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement) :
    ∃ sMax > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ sMax → ¬ Tendsto (T.axis s) atTop (𝓝 0) := by
  obtain ⟨Lsum, coeff⟩ := selected_summable_of_nuclear h4 M c T.centre T.δ_pos
    T.cut_pos T.cut_chart T.cut_hole (T.q + 1)
  obtain ⟨Lcut, cut⟩ := chartFits_supercell Λ T.rcut
  refine ⟨T.ρ / 64, div_pos T.ρ_pos (by norm_num), ?_⟩
  intro s hs hsmall hzero
  have hsρ : 64 * s ≤ T.ρ := by linarith
  obtain ⟨σ, hσ, pad, hσs, r, hr, hρc, hcut, b, hb, hbr, chart⟩ :=
    nuclearTrace_cap T.seq c R T.pair.ne_centre.symm T.centre.radius_pos hs T.δ_pos
  obtain ⟨Lrec, recover⟩ := AnnularResidual.recover_trace jet M c T.ρ_c Z T.centre
    hσ pad (T.q + 1)
  obtain ⟨Laxis, trace⟩ := secondTrace_of_nuclearJet jet h4 M c T.p T.centre
    hσ T.pair.secondCharge_pos.le hs hσs hr hρc hcut (T.q + 1)
  let a := min b (3*T.rcut/2)
  have ha : 0 < a := lt_min hb (by have := T.cut_pos; positivity)
  have hab : a ≤ b := min_le_left _ _
  have hsq : Tendsto (fun j => (T.axis s j) ^ 2) atTop (𝓝 0) := by simpa using hzero.pow 2
  apply T.failed
  refine squeeze_zero' (Eventually.of_forall fun j => twoHoleRetainedTrace_nonneg _ (T.hn j)
    T.cut_pos c R T.ρ (T.seq.size j)
    (oneHoleMaskedTrace (T.seq.ensemble j) c Z T.δ (T.q + 1) (T.a j))) ?_ hsq
  filter_upwards [chart, T.seq.size_tendsto.eventually_ge_atTop Lsum,
    T.seq.size_tendsto.eventually_ge_atTop Lcut, T.seq.size_tendsto.eventually_ge_atTop Lrec,
    T.seq.size_tendsto.eventually_ge_atTop Laxis] with j hj jsum jcut jrec jaxis
  let E := T.seq.ensemble j
  let S := Λ.supercell (T.seq.size j) (T.seq.size_pos j)
  let z := oneHoleMaskedTrace E c Z σ (T.q + 1) (T.a j)
  let w := oneHoleMaskedTrace E c Z T.δ (T.q + 1) (T.a j)
  let u := E.twoHoleSecondTrace (T.two j) c R Z (M.charge T.p.1) s (T.q + 1) (T.a j)
  obtain ⟨fit, cell, gate⟩ := hj
  obtain ⟨eq, cont, ae⟩ := trace _ (T.seq.size_pos j) jaxis E (T.two j) (T.a j) hbr fit cell gate
  have hc : ContinuousOn u (ball 0 b) := cont.continuousOn.congr (fun _ hy => eq _ hy)
  obtain ⟨heq, hsum⟩ := retained_readout S (T.hn j)
    (GroundCell.spectators_eq_succ (M := M) (l := T.seq.size j) (T.two j)) T.cut_pos c R
    T.ρ (T.seq.size j) w (coeff _ (T.seq.size_pos j) jsum E (T.hn j) (T.a j) T.p)
  have fit' : ‖toCoordCLM S‖ * a < 1 / 2 :=
    (mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans_lt fit
  exact heq.trans_le (E.retainedTrace_le_selection (T.two j) c R hs hsρ T.δ z w
    (recover _ (T.seq.size_pos j) jrec E (T.a j))
    T.cut_pos (cut _ (T.seq.size_pos j) jcut) hsum ha (min_le_right _ _) fit' u
    (hc.mono (ball_subset_ball hab))
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hab) ae.symm))

end CFinalGDRetained
end ThermalCrystals.Ground
