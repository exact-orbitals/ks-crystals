import ThermalCrystals.Ground.SmearDomainLocal
import ThermalCrystals.Ground.SequenceDetectorLocal
import ThermalCrystals.Ground.PaddedApproxLocal
import ThermalCrystals.Ground.SmearComponentsLocal2
import ThermalCrystals.Ground.RetainedDataLocal

/-! Testing the retained leading vector through one common physical smear. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport GateKinetic
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The small scale and observation cap precede the leading subsequence.
Choose the averaging ball inside any prescribed chart. The diagonal budget
on that ball then determines the bound passed to the late physical test. -/
theorem padded_detector (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (base : GroundCell.SmearBaseCap Λ) :
    ∃ sMax > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ sMax → ∃ a > (0 : ℝ),
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ a →
    ∀ r : ℝ, r < a →
    ∀ (green : ∀ j, GreenLocalRepresentative (Λ.supercell (T.seq.size j) (T.seq.size_pos j))
      (T.seq.ensemble j).cell.green)
      (b : Fin (2*T.q+1)) (i : Fin 3) {ε : ℝ}, 0 < ε → ∀ {φ : ℕ → ℕ}, StrictMono φ →
    (∀ n, ε ≤ ‖(T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (32*s)
      ((T.seq.ensemble (φ n)).twoHoleNormingVector (T.two (φ n)) (green (φ n)) c R Z (M.charge T.p.1) s T.q b i)‖) →
    ∀ cap > (0 : ℝ), ∃ h > (0 : ℝ), h ≤ cap ∧
    ∀ D ≥ (0 : ℝ), ∃ H ≥ (0 : ℝ), ∀ᶠ n in atTop,
      let j := φ n
      let E := T.seq.ensemble j
      let S := Λ.supercell (T.seq.size j) (T.seq.size_pos j)
      let N := M.q * T.seq.size j ^ 3 - 2
      let X := cellPoint S c
      let Y := cellPoint S R
      let V := ColumnSpace' S N
      let t := 16*s/(T.seq.size j : ℝ)
      let A := twoHoleSmoothMask S N X Y (2*t)
      let P := twoHoleSmoothMask S N X Y (t/2)
      let W := E.twoHoleSumWeightMul η c R Z (M.charge T.p.1) r
      ∀ {hN : M.q * T.seq.size j ^ 3 = N+2} {δ C K τ U : ℝ}
        (Q : E.NormingExteriorForm hN (green j) X Y δ C) (f : Fin 2 → GateKinetic.Rep N),
      δ ≤ 32*s/(T.seq.size j : ℝ) →
      (∫⁻ z in ball (0 : Phys) h ×ˢ ball (0 : Phys) h,
        let v := E.twoHolePhysicalSmoothMask c R (32*s) (E.twoHoleChartColumn (T.two j) c R z)
        ENNReal.ofReal (E.twoHoleShiftedFormPair hN (green j) X Y C 0 0 v v).re) ≤ ENNReal.ofReal D →
      (∀ (x : V) (y : Q.Carrier), Q.evaluation y = A x →
        (3*ε/2)/2 ≤ ‖A x‖ → ‖y‖ ≤ H → ‖P x‖ ≤ H → ‖W (A x)‖ ≤ H →
        Nonempty (PhysicalNormingTest Q t K τ (3*ε/2) U f
          (twoHoleColumnMult S (normingFieldGate f K) (A x)) x)) →
      ∃ u : V, ‖u‖ ≤ 3*ε/4 ∧ Nonempty (PhysicalNormingTest Q t K τ ε U f u
        (E.twoHoleNormingVector (T.two j) (green j) c R Z (M.charge T.p.1) s T.q b i)) := by
  have ne : c ≠ R := T.pair.ne_centre.symm
  obtain ⟨sMax,hMax,step⟩ := GroundCell.paddedSmear_bounds M ne base
  refine ⟨sMax,hMax,?_⟩
  intro s hs hsMax
  obtain ⟨a,ha,obs⟩ := step s hs hsMax
  refine ⟨a,ha,?_⟩
  intro η ρ hη hρ r hr green b i ε hε φ mono lead cap hcap
  obtain ⟨L,run⟩ := obs η hη hρ r hr
  obtain ⟨F,hF,e,he,detect⟩ := normingTests_on_subsequence T.seq T.two green c R ne Z (M.charge T.p.1)
    hs hε T.q b i mono lead
  obtain ⟨_,_,_,_,_,_,_,_,g,hg,_,chart⟩ :=
    nuclearTrace_cap T.seq c R ne T.centre.radius_pos hs hs
  obtain ⟨u,h,_,hh,_,small,close⟩ := paddedSmear_approx T.seq T.two c T.p T.centre T.pair
    h4 jet hs (T.q+1) (lt_min hcap (lt_min (half_pos ha) hg)) he
  refine ⟨h,hh,small.trans (min_le_left _ _),?_⟩
  have hmin := small.trans (min_le_right _ _)
  intro D hD
  obtain ⟨B,hB,data⟩ := run u h (T.q+1) (hmin.trans (min_le_left _ _)) hD
  refine ⟨F*B,mul_nonneg hF.le hB,?_⟩
  filter_upwards [detect, mono.tendsto_atTop.eventually close,
    mono.tendsto_atTop.eventually chart,
    mono.tendsto_atTop.eventually (T.seq.size_tendsto.eventually_ge_atTop L)] with n dn approx geo large
  intro j E S N X Y V t A P W hN δ C K τ U Q f hδ energy late
  let v := E.paddedSmear (T.two j) c R Z (M.charge T.p.1) s u h (T.q+1)
  have fit : ‖toCoordCLM S‖ * h < 1/2 :=
    (mul_le_mul_of_nonneg_left (hmin.trans (min_le_right _ _)) (norm_nonneg _)).trans_lt geo.1
  refine dn hB Q f W v ?_ ?_ late
  · have dom := E.smear_column_domain (T.two j) c R (by positivity : 0 < 32*s) hδ
    have all := data _ large (T.seq.size_pos j) E (T.two j) (green j) fit Q (ae_restrict_of_ae dom) energy
    simp only [centreCharge_crystalNucleus] at all
    exact all
  · intro k
    exact (((E.twoHolePhysicalSmoothMask c R (8*s)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (norm_twoHoleSmoothMask_le S N X Y _))).trans (approx k)

end ThermalCrystals.Ground.CFinalGDRetained
