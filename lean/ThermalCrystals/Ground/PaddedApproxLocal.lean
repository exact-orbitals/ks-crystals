import ThermalCrystals.Ground.ThinKSelectionLocal
import ThermalCrystals.Ground.NuclearWeightedLocal
import ThermalCrystals.Ground.PaddedKernel
import ThermalCrystals.Ground.PaddedRowsLocal
import ThermalCrystals.Ground.PaddedAverage

/-! One common physical smear for all components at a fixed degree. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl

set_option maxHeartbeats 800000 in
theorem paddedSmear_error (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3) (c R : Phys)
    (Z : ℝ) {ζ σ δ b u h t C : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 < σ) (hδ : 0 < δ)
    (hσδ : 64 * σ ^ 2 ≤ 40 * δ ^ 2) (d : ℕ) (i : Fin (2*d+1))
    (fit : ‖toCoordCLM S‖ * b < 1 / 2) (cell : ‖toCoordCLM S‖ * b < δ / (l : ℝ))
    (gate : ∀ y : Phys, ‖y‖ < b →
      holeFactor (cellPoint S c) (σ / (l : ℝ)) (cellPoint S (R+y)) = 1)
    (hu : 0 < u) (hh : 0 < h) (huh : u ≤ h) (hhb : h ≤ b) (ht : 0 < t) (hC : 0 ≤ C)
    (size : (Real.exp (ζ*b)^2 * C)*u^3 ≤ t^2 * volume.real (ball (0 : Phys) h)) :
    let z := oneHoleMaskedTrace E c Z σ d i
    let f := oneHoleMaskedLiftedProfile E c Z σ d i
    let v := E.twoHoleSecondTrace hN c R Z ζ δ d i
    let A := E.twoHolePhysicalSmoothMask c R δ
    (v =ᵐ[volume.restrict (ball (0 : Phys) b)] fun y =>
      selA S (spectators_eq_succ hN) A z (cellPoint S (R+y))) →
    (∀ y ∈ ball (0 : Phys) h, ‖Real.exp (ζ * ‖y‖) • v y - v 0‖ ≤ t) →
    (∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 u),
      ColumnSpectatorAntisymm S (f X - z) ∧ ‖f X - z‖ ^ 2 ≤ C * ‖X‖ ^ 3) →
    ‖E.paddedSmear hN c R Z ζ δ u h d i - v 0‖ ≤ 3*t := by
  intro z f v A trace near small
  let P := selA S (spectators_eq_succ hN) A
  let V := fun (x : PartialWaveSpace d) (y : Phys) =>
    Real.exp (ζ * ‖y‖) • P (f x) (cellPoint S (R+y))
  let g := fun y : Phys => Real.exp (ζ * ‖y‖) • v y
  have g0 : g 0 = v 0 := by simp [g]
  have close (y : Phys) (hy : y ∈ ball 0 h) : ‖g y - g 0‖ ≤ t := by
    rw [g0]
    exact near y hy
  have fit' : ‖toCoordCLM S‖ * h < 1 / 2 :=
    (mul_le_mul_of_nonneg_left hhb (norm_nonneg _)).trans_lt fit
  rw [E.paddedSmear_eq_average hN c R Z ζ δ huh fit' d i, ← g0]
  refine ThinTrace.padded_average (V := V) hu hh huh hhb ht
    (E.integrableOn_selection_mode hN c R Z ζ δ fit d i) close ?_ ?_
  · exact E.ae_selection_integral hN c R Z ζ σ δ hζ hσ hσδ fit gate d i
      measurableSet_ball (ball_subset_ball hhb)
  filter_upwards [small, ae_restrict_mem measurableSet_ball] with x hx xu
  obtain ⟨hv, hi, bd⟩ := E.weightedPull_cubic hN c R hζ hδ fit cell (f x) z v hx.1 trace.symm
  refine ⟨hv, hi, bd.trans ?_⟩
  have dx := hx.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg x) (mem_ball_zero_iff.mp xu).le 3) hC)
  rw [mul_assoc] at size
  exact (mul_le_mul_of_nonneg_left dx (sq_nonneg _)).trans size

end GroundCell

set_option maxHeartbeats 800000 in
theorem paddedSmear_approx {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M)
    (two : ∀ j, 2 ≤ M.q * G.size j ^ 3) (c : Phys) (p : (_ : M.Site) × (Fin 3 → ℤ))
    {ρ r₀ s₀ : ℝ} (hc : OneHoleCentre M c ρ (centreCharge M c))
    (hpair : TwoHoleCentreData M c p r₀ s₀)
    (h4 : oneHole_nuclear_chart_regularity_statement) (jet : oneHole_trace_jet_statement)
    {s : ℝ} (hs : 0 < s) (d : ℕ) {cap η : ℝ} (hcap : 0 < cap) (hη : 0 < η) :
    ∃ u h : ℝ, 0 < u ∧ 0 < h ∧ u ≤ h ∧ h ≤ cap ∧ ∀ᶠ j in atTop,
      ∀ i : Fin (2*d+1), ‖(G.ensemble j).paddedSmear (two j) c (crystalNucleus M p)
        (centreCharge M c) (M.charge p.1) s u h d i -
        (G.ensemble j).twoHoleSecondTrace (two j) c (crystalNucleus M p)
          (centreCharge M c) (M.charge p.1) s d i 0‖ ≤ η := by
  let R := crystalNucleus M p
  let Z := centreCharge M c
  let ζ := M.charge p.1
  let t := η/3
  have ht : 0 < t := div_pos hη (by norm_num)
  have hζ : 0 ≤ ζ := hpair.secondCharge_pos.le
  obtain ⟨σ,hσ,_,hσs,r,hr,hρ,hcut,b,hb,hbr,chart⟩ :=
    nuclearTrace_cap G c R hpair.ne_centre.symm hc.radius_pos hs hs
  obtain ⟨L,trace⟩ := secondTrace_of_nuclearJet jet h4 M c p hc hσ hζ hs hσs hr hρ hcut d
  obtain ⟨a,ha,close⟩ :=
    nuclearTrace_weighted jet h4 M c p hc hσ hζ hs hσs hr hρ hcut d G two hbr chart hb t ht
  obtain ⟨r',hr',C,hC,L',rows⟩ := maskedJet_cubic jet M c hc hσ d
  let h := min cap (min a b)
  have hh : 0 < h := lt_min hcap (lt_min ha hb)
  have ha' : h ≤ a := (min_le_right cap _).trans (min_le_left _ _)
  have hb' : h ≤ b := (min_le_right cap _).trans (min_le_right _ _)
  obtain ⟨u,hu,huh,hur,size⟩ := ThinTrace.padded_radius hr' hh ht (Real.exp (ζ*b)^2*C)
  refine ⟨u,h,hu,hh,huh,min_le_left _ _,?_⟩
  filter_upwards [chart, close, G.size_tendsto.eventually_ge_atTop L,
    G.size_tendsto.eventually_ge_atTop L'] with j hj near late late'
  intro i
  let E := G.ensemble j
  obtain ⟨fit,cell,gate⟩ := hj
  have eq := (trace _ (G.size_pos j) late E (two j) i hbr fit cell gate).2.2
  refine le_trans (E.paddedSmear_error (two j) c R Z hζ hσ hs hσs d i fit cell gate
    hu hh huh hb' ht hC size eq (fun y hy => near i y (ball_subset_ball ha' hy)) ?_) ?_
  · exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hur)
      (rows _ (G.size_pos j) late' E i)
  · dsimp [t]
    linarith

end ThermalCrystals.Ground
