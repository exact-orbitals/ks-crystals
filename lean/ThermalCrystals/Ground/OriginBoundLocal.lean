import ThermalCrystals.Ground.RetainedDataLocal
import ThermalCrystals.Ground.ThinKSelectionLocal
import ThermalCrystals.Ground.SpectatorTracePhysicalHolder
import ThermalCrystals.Ground.TheoremJPhysicalStatements

/-! The three leading coordinates are bounded before taking scalar limits. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

theorem second_origin_bound (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement) {s : ℝ} (hs : 0 < s) (d : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ i : Fin (2*d+1),
      ‖(T.seq.ensemble j).twoHoleSecondTrace (T.two j) c R Z (M.charge T.p.1) s d i 0‖ ≤ B := by
  obtain ⟨σ,hσ,_,hσs,r,hr,hρ,hcut,b,hb,hbr,chart⟩ :=
    nuclearTrace_cap T.seq c R T.pair.ne_centre.symm T.centre.radius_pos hs hs
  obtain ⟨L,trace⟩ := secondTrace_of_nuclearJet jet h4 M c T.p T.centre hσ
    (M.charge_pos T.p.1).le hs hσs hr hρ hcut d
  obtain ⟨K,L',_,data⟩ := h4 M c T.ρ_c Z σ r T.centre hσ hr hρ hcut d
  obtain ⟨C,hC,bound⟩ := spectatorPointValue_physical_sup Λ (t := 7/4) (by norm_num)
  refine ⟨C * Real.sqrt K, mul_nonneg hC (Real.sqrt_nonneg _),?_⟩
  filter_upwards [chart, T.seq.size_tendsto.eventually_ge_atTop L,
    T.seq.size_tendsto.eventually_ge_atTop L'] with j hj late late'
  intro i
  let S := Λ.supercell (T.seq.size j) (T.seq.size_pos j)
  let E := T.seq.ensemble j
  let v := oneHoleMaskedTrace E c Z σ d i
  let hn := GroundCell.spectators_eq_succ (M := M) (l := T.seq.size j) (T.two j)
  have h := data _ (T.seq.size_pos j) late' E hn i T.p
  have heq := (trace _ (T.seq.size_pos j) late E (T.two j) i hbr hj.1 hj.2.1 hj.2.2).1
  have weighted := (summable_columnSpectatorCoeff_iff_s3aCutoff S hn hr (7/4) R v).mp h.1
  have normK := (mul_physicalSpectatorSobolevNormSq_columnSpectatorCoeff S hn hr
    (7/4) R v).ge.trans h.2.1
  have sup := (bound (T.seq.size_pos j) _ weighted (R+(0:Phys))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt normK) hC)
  have contract (x) : ‖E.twoHolePhysicalSmoothMask c R s x‖ ≤ ‖x‖ :=
    ((E.twoHolePhysicalSmoothMask c R s).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_twoHoleSmoothMask_le _ _ _ _ _))
  rw [heq 0 (mem_ball_self hb)]
  exact (contract _).trans sup

theorem leading_origin_bound (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement) {s : ℝ} (hs : 0 < s)
    (b : Fin (2*T.q+1)) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ i : Fin 3,
      ‖(T.seq.ensemble j).twoHoleLeadingTrace (T.two j) c R Z (M.charge T.p.1) s T.q b i‖ ≤ B := by
  obtain ⟨B,hB,all⟩ := T.second_origin_bound jet h4 hs (T.q+1)
  let m := fun i : Fin 3 => ∑ a : Fin (2*(T.q+1)+1), |theoremJ_gradCoeff T.q a b i| * B
  have hm (i) : 0 ≤ m i := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hB
  refine ⟨∑ i, m i,Finset.sum_nonneg fun i _ => hm i,?_⟩
  filter_upwards [all] with j hj
  intro i
  refine le_trans ?_ (Finset.single_le_sum (fun t _ => hm t) (Finset.mem_univ i))
  unfold GroundCell.twoHoleLeadingTrace
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hj a) (abs_nonneg _)

end ThermalCrystals.Ground.CFinalGDRetained
