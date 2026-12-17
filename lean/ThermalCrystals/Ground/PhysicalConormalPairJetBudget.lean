import ThermalCrystals.Ground.TwoTagCount
import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.ColdWeightedRow

/-! # The intensive two-window Hessian budget for ordered ground-state tags -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate SharedWard
variable {N : ℕ}

/-- Directional H² energy of the primary tag, counted once for every distinct
secondary tag in its own window. Both windows act on the original wave. -/
def orderedWindowJets (S : Lattice) (A B : Set Cell) (u : SpaceSpinL2 S N) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ q : SectorConfig N,
    A.indicator 1 (q i).1 * B.indicator 1 (q j).1 * ENNReal.ofReal (tagH2Density S u i q)
    ∂fermionConfigMeasure S N

private theorem density_integrable (S : Lattice) (u : SpaceSpinL2 S N) (i : Fin N) :
    Integrable (tagH2Density S u i) (fermionConfigMeasure S N) := by
  have sq (f : SpaceSpinL2 S N) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  exact ((sq u).add (integrable_finsetSum _ fun _ _ => sq _)).add (integrable_finsetSum _ fun _ _ => sq _)

private theorem window_jet_cost (S : Lattice) (c : Phys) {a R : ℝ} (ha : 0<a) (fit : 2*a<greenInjectivityRadius S)
    {A B : Set Cell} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (px : A⊆countWindow S c (a/2)) (py : B⊆countWindow S c R) (u : SpaceSpinL2 S N) :
    orderedWindowJets S A B u ≤ ENNReal.ofReal (weightedTagH2 S (physicalCountProfile S c ha).val (countWindow S c R) 1 u) := by
  classical
  let θ := (physicalCountProfile S c ha).val
  let W := countWindow S c R
  let n := taggedCount (N:=N) W
  let cost := fun (i : Fin N) (q : SectorConfig N) => θ (q i).1*(1+n q)*tagH2Density S u i q
  have θ01 (x : Cell) : θ x ∈ Icc (0:ℝ) 1 := (countProfile_le_window S c ha fit x).1
  have nn (q : SectorConfig N) : 0≤n q := taggedCount_nonneg'' _ _
  have pos (i : Fin N) (q : SectorConfig N) : 0≤cost i q := mul_nonneg
    (mul_nonneg (θ01 _).1 (by linarith [nn q])) (tagH2Density_nonneg S u i q)
  have mn : Measurable n := measurable_taggedCount (measurableSet_radialCoreBall S c (2*R))
  have intg (i : Fin N) : Integrable (cost i) (fermionConfigMeasure S N) := by
    have mt : Measurable fun q : SectorConfig N => θ (q i).1 := θ.continuous.measurable.comp (by fun_prop)
    apply (density_integrable S u i).bdd_mul (c:=1+(N:ℝ)) (mt.mul (mn.const_add 1)).aestronglyMeasurable
    filter_upwards with q
    change |θ (q i).1*(1+n q)|≤_
    rw [abs_of_nonneg (mul_nonneg (θ01 _).1 (by linarith [nn q]))]
    exact (mul_le_of_le_one_left (by linarith [nn q]) (θ01 _).2).trans (by linarith [taggedCount_le_card W q])
  have obs (i j : Fin N) : Measurable fun q : SectorConfig N =>
      (A.indicator 1 (q i).1 * B.indicator 1 (q j).1 : ℝ≥0∞) * ENNReal.ofReal (tagH2Density S u i q) :=
    (((measurable_one.indicator mA).comp (by fun_prop)).mul ((measurable_one.indicator mB).comp (by fun_prop))).mul
      (tagH2Density_measurable S u i).ennreal_ofReal
  have point (i : Fin N) (q : SectorConfig N) :
      ∑ j ∈ Finset.univ.erase i, (A.indicator 1 (q i).1 * B.indicator 1 (q j).1 : ℝ≥0∞) * ENNReal.ofReal (tagH2Density S u i q)
          ≤ ENNReal.ofReal (cost i q) := by
    by_cases hi : (q i).1 ∈ A
    · simp only [A.indicator_of_mem hi,Pi.one_apply,one_mul,←Finset.sum_mul]
      have part : ∑ j ∈ Finset.univ.erase i, B.indicator (1:Cell → ℝ≥0∞) (q j).1 ≤ configCountE W q := by
        apply (Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)).trans
        apply Finset.sum_le_sum
        intro j _
        by_cases h : (q j).1∈B
        · have hit : (q j).1∈W := py h
          simp [h,hit]
        · simp [h]
      have bnd : configCountE W q≤ENNReal.ofReal (1+n q) := (configCountE_eq_ofReal W q).le.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have eq : θ (q i).1=1 := countProfile_plateau S c ha fit _ (px hi)
      change _≤ENNReal.ofReal (θ (q i).1*(1+n q)*_)
      rw [eq,one_mul,ENNReal.ofReal_mul (by linarith [nn q])]
      exact mul_le_mul_left (part.trans bnd) _
    · simp [hi]
  unfold weightedTagH2
  simp only [pow_one]
  change orderedWindowJets S A B u ≤ ENNReal.ofReal (∑ i, ∫ q, cost i q ∂fermionConfigMeasure S N)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (pos i))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←lintegral_finsetSum _ (fun j _ => obs i j),ofReal_integral_eq_lintegral_ofReal (intg i) (.of_forall (pos i))]
  exact lintegral_mono (point i)

/-- The mixed ground trace on two tagged windows has a single intensive H²
constant. The centre of the second window can vary anywhere within the fixed
distance D of the first centre. The full infinite ground mixture is included. -/
theorem uniform_ground_ordered_window_jets {Λ : Lattice} (M : NeutralMotif Λ) {a b D : ℝ}
    (ha : 0<a) (hb : 0<b) (hD : 0≤D) :
    ∃ C ≥ (0:ℝ), ∀ᶠ l in atTop, ∀ (hl : 1≤l) (Γ : GroundCell M l hl) (X Y : Phys), dist Y X≤D →
    let S := Λ.supercell l hl
    ∑' k, ENNReal.ofReal (Γ.weight k) * orderedWindowJets S (radialCoreBall S X a) (radialCoreBall S Y b) (Γ.cell.ψ k)
      ≤ ENNReal.ofReal C := by
  let R := (D+b)/2
  have hR : 0<R := by dsimp [R]; linarith
  have H : GroundWeightedTaggedHessian M 1 := groundWeightedTaggedHessian_of_moment_transfer
    (groundCountExpMoment_physical M) (fun η _ hη => groundWeightedShellTransfer_physical Λ M 1 η hη)
  obtain ⟨C,ev⟩ := H a R ha hR
  refine ⟨max C 0,le_max_right ..,?_⟩
  filter_upwards [ev,eventually_fit Λ (show 0<2*a by positivity)] with l cap fit hl Γ X Y near
  let S := Λ.supercell l hl
  intro
  let W := fun k => weightedTagH2 S (physicalCountProfile S X ha).val (countWindow S X R) 1 (Γ.cell.ψ k)
  have geom : radialCoreBall S Y b⊆countWindow S X R := by
    apply Set.image_mono
    intro z hz
    rw [mem_closedBall] at hz ⊢
    dsimp [R]
    linarith [dist_triangle z Y X]
  have wave (k : ℕ) : orderedWindowJets S (radialCoreBall S X a) (radialCoreBall S Y b) (Γ.cell.ψ k)≤ENNReal.ofReal (W k) :=
    window_jet_cost S X ha (fit hl) (measurableSet_radialCoreBall ..) (measurableSet_radialCoreBall ..)
      (by unfold countWindow; rw [show 2*(a/2)=a by ring]) geom _
  have nn (k : ℕ) : 0≤W k := Finset.sum_nonneg fun i _ => integral_nonneg fun q => by
    have t := (countProfile_le_window S X ha (fit hl) (q i).1).1.1
    have c := taggedCount_nonneg'' (countWindow S X R) q
    exact mul_nonneg (mul_nonneg t (by positivity)) (tagH2Density_nonneg S _ i q)
  apply (tsum_le_tsum fun k => mul_le_mul_right (wave k) (ENNReal.ofReal (Γ.weight k))).trans
  apply ENNReal.tsum_le_of_sum_range_le
  intro J
  simp_rw [←ENNReal.ofReal_mul (Γ.weight_nonneg _)]
  rw [←ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (Γ.weight_nonneg _) (nn k)]
  exact ENNReal.ofReal_le_ofReal ((cap hl Γ X J).trans (le_max_left ..))
end ThermalCrystals.Ground
