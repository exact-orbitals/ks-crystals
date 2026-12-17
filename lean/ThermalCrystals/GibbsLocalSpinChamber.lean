import ThermalCrystals.GibbsSmoothGateComparison
import ThermalCrystals.LocalizedSlaterSector

/-! # Conditional preparation on a fixed local occupation chamber -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
variable {N n m : ℕ}

/-- Assign the interior and exterior lists to their original physical labels. -/
def chamberJoin (e : Fin n ⊕ Fin m ≃ Fin N) :
    SectorConfig n × SectorConfig m ≃ᵐ SectorConfig N :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => Cell × Fin 2)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e)

theorem chamberJoin_preserving (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) :
    MeasurePreserving (chamberJoin e) ((fermionConfigMeasure S n).prod (fermionConfigMeasure S m))
      (fermionConfigMeasure S N) :=
  (measurePreserving_piCongrLeft (fun _ : Fin N => spaceSpinMeasure S) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => spaceSpinMeasure S))

/-- All tags of this list have positions in the given spatial set. -/
def chamberPositions (U : Set Cell) : Set (SectorConfig n) := {x | ∀ i, (x i).1 ∈ U}

lemma measurableSet_chamberPositions (U : Set Cell) (hU : MeasurableSet U) :
    MeasurableSet (chamberPositions (n:=n) U) := by
  have h : chamberPositions (n:=n) U = ⋂ i : Fin n, (fun x : SectorConfig n => (x i).1) ⁻¹' U := by
    ext x; simp [chamberPositions]
  rw [h]
  exact MeasurableSet.iInter fun i => (measurable_fst.comp (measurable_pi_apply i)) hU

/-- Restriction of an actual physical column to one labelled occupation chamber. -/
def chamberColumn (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (v : SpaceSpinL2 S N) (y : SectorConfig n) (b : SectorConfig m) : ℂ :=
  ((chamberPositions U) ×ˢ (chamberPositions Uᶜ)).indicator (fun x => v (chamberJoin e x)) (y,b)

theorem chamberColumn_memLp (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) :
    MemLp (fun x : SectorConfig n × SectorConfig m => chamberColumn S e U v x.1 x.2) 2
      ((fermionConfigMeasure S n).prod (fermionConfigMeasure S m)) :=
  ((Lp.memLp v).comp_measurePreserving (chamberJoin_preserving S e)).indicator
    ((measurableSet_chamberPositions U hU).prod (measurableSet_chamberPositions Uᶜ hU.compl)).nullMeasurableSet

/-- Almost all exterior arguments give honest square-integrable interior slices.
Consequently their polarized overlaps are ordinary absolutely convergent integrals. -/
theorem chamberColumn_slices (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) :
    ∀ᵐ b ∂fermionConfigMeasure S m, MemLp (fun y => chamberColumn S e U v y b) 2 (fermionConfigMeasure S n) := by
  let f := fun x : SectorConfig n × SectorConfig m => chamberColumn S e U v x.1 x.2
  have hm : Measurable f := ((Lp.stronglyMeasurable v).measurable.comp (chamberJoin e).measurable).indicator
    ((measurableSet_chamberPositions U hU).prod (measurableSet_chamberPositions Uᶜ hU.compl))
  have sq := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 (chamberColumn_memLp S e U hU v)
  filter_upwards [sq.prod_left_ae] with b hb
  exact (memLp_two_iff_integrable_sq_norm ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).2 hb

/-- Replace the interior of a selected column conditional on its old list y.
The new determinant has precisely the spin count of y. Its amplitude is
multiplied by the entire original exterior slice at y. -/
def chamberPrepared (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell) (v : SpaceSpinL2 S N)
    (f : SectorConfig n → Fin n → C(Cell,ℝ)) (y z : SectorConfig n) (b : SectorConfig m) : ℂ :=
  localizedSlater (f y) (fun i => (y i).2) z * chamberColumn S e U v y b

theorem measurable_chamberColumn (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (hU : MeasurableSet U) (v : SpaceSpinL2 S N) :
    Measurable (fun x : SectorConfig n × SectorConfig m => chamberColumn S e U v x.1 x.2) :=
  ((Lp.stronglyMeasurable v).measurable.comp (chamberJoin e).measurable).indicator
    ((measurableSet_chamberPositions U hU).prod (measurableSet_chamberPositions Uᶜ hU.compl))

private theorem chamber_mass_bound (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    (U : Set Cell) (hU : MeasurableSet U) (v : SpaceSpinL2 S N) :
    (∫ q : SectorConfig n × SectorConfig m, ‖chamberColumn S e U v q.1 q.2‖^2
      ∂(fermionConfigMeasure S n).prod (fermionConfigMeasure S m)) ≤ ‖v‖^2 := by
  let ν := (fermionConfigMeasure S n).prod (fermionConfigMeasure S m)
  have original : Integrable (fun x => ‖v x‖^2) (fermionConfigMeasure S N) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have projected := (memLp_two_iff_integrable_sq_norm
    (measurable_chamberColumn S e U hU v).aestronglyMeasurable).1 (chamberColumn_memLp S e U hU v)
  have total : (∫ x, ‖v x‖^2 ∂fermionConfigMeasure S N) = ‖v‖^2 := by
    calc
      _ = ∫ x, (inner ℂ (v x) (v x)).re ∂fermionConfigMeasure S N :=
        integral_congr_ae (ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜:=ℂ) (v x)).symm)
      _ = (inner ℂ v v).re := integral_re (L2.integrable_inner (𝕜:=ℂ) v v)
      _ = _ := inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [← total,← (chamberJoin_preserving S e).integral_comp' (fun x => ‖v x‖^2)]
  apply integral_mono projected (((chamberJoin_preserving S e).integrable_comp_emb (chamberJoin e).measurableEmbedding).2 original)
  intro q
  by_cases h : q ∈ ((chamberPositions U) ×ˢ (chamberPositions Uᶜ) : Set (SectorConfig n × SectorConfig m))
  · simp [chamberColumn,h]
  · simp [chamberColumn,h,sq_nonneg]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The tagged exterior diagonal obtained by tracing out the interior has total
mass at most one across all canonical columns. Almost every exterior point
therefore has a summable diagonal, before any new rows are chosen. -/
theorem GibbsCell.radialChamber_diagonal (B : GibbsCell M β l hl)
    (e : Fin n ⊕ Fin m ≃ Fin (M.q*l^3)) (U : Set Cell) (hU : MeasurableSet U)
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x| ≤ 1)
    (hp : (B.radialGateLaw g) univ ≠ 0) :
    let S := Λ.supercell l hl
    let v := B.radialGatedKet g hm hg
    let p := ((B.radialGateLaw g) univ).toReal
    let D := fun k b => canonicalGibbs B.levels k / p *
      ∫ y, ‖chamberColumn S e U (v k) y b‖^2 ∂fermionConfigMeasure S n
    (∫⁻ b, ∑' k, ENNReal.ofReal (D k b) ∂fermionConfigMeasure S m) ≤ 1 ∧
      ∀ᵐ b ∂fermionConfigMeasure S m, Summable (fun k => D k b) := by
  intro S v p D
  let μ := fermionConfigMeasure S n
  let ν := fermionConfigMeasure S m
  let w := fun k => canonicalGibbs B.levels k/p
  let F := fun k (q : SectorConfig n × SectorConfig m) => ‖chamberColumn S e U (v k) q.1 q.2‖^2
  have hw k : 0 ≤ w k := div_nonneg (canonicalGibbs_pos B.levels k).le ENNReal.toReal_nonneg
  have pos (k b) : 0 ≤ D k b := mul_nonneg (hw k) (integral_nonneg fun _ => sq_nonneg _)
  have hi (k) : Integrable (F k) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm (measurable_chamberColumn S e U hU (v k)).aestronglyMeasurable).1
      (chamberColumn_memLp S e U hU (v k))
  have di (k) : Integrable (D k) ν := (hi k).integral_prod_right.const_mul (w k)
  have dm (k) : Measurable (D k) := measurable_const.mul
    (((measurable_chamberColumn S e U hU (v k)).norm.pow_const 2).stronglyMeasurable.integral_prod_left'.measurable)
  have level (k) : (∫⁻ b, ENNReal.ofReal (D k b) ∂ν) ≤ ENNReal.ofReal (w k * ‖v k‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (di k) (ae_of_all _ (pos k))]
    apply ENNReal.ofReal_le_ofReal
    change (∫ b, w k * ∫ y, F k (y,b) ∂μ ∂ν) ≤ _
    rw [integral_const_mul,← integral_prod_symm _ (hi k)]
    exact mul_le_mul_of_nonneg_left (chamber_mass_bound S e U hU (v k)) (hw k)
  have mass := B.radialKetTrace g hm hg hp
  have total : (∫⁻ b, ∑' k, ENNReal.ofReal (D k b) ∂ν) ≤ 1 := by
    rw [lintegral_tsum (fun k => (dm k).ennreal_ofReal.aemeasurable)]
    refine (tsum_le_tsum level).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hw k) (sq_nonneg _)) mass.summable,
      mass.tsum_eq,ENNReal.ofReal_one]
  refine ⟨total,?_⟩
  have ev := ae_lt_top (Measurable.tsum fun k => (dm k).ennreal_ofReal) (total.trans_lt ENNReal.one_lt_top).ne
  filter_upwards [ev] with b hb
  simpa only [ENNReal.toReal_ofReal (pos _ _)] using ENNReal.summable_toReal hb.ne

end ThermalCrystals.PhysicalBoundary
