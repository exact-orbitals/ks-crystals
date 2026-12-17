import ThermalCrystals.Ground.OneHoleNuclearCutEnsemble
import ThermalCrystals.Ground.OneHoleNuclearGateModes

/-! # Cover the gate window by translates of the original nuclear ball

Only the unweighted kinetic density crosses the cover. The count
moment is taken on the gate window itself. The fixed offsets are
chosen in Euclidean space, before the lattice or the column.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

private theorem gradient_cover_point {S : Lattice} {n : ℕ}
    (W : Set Cell) (T : Finset Phys) (U : Phys → Set Cell)
    (cover : ∀ x ∈ W, ∃ v ∈ T, x ∈ U v) (u : SpaceSpinL2 S n) (q : SectorConfig n) :
    oneHoleNuclear_gradient_density W u q ≤ ∑ v ∈ T, oneHoleNuclear_gradient_density (U v) u q := by
  unfold oneHoleNuclear_gradient_density
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have nn (v : Phys) : 0 ≤ (U v).indicator (fun _ => (1:ℝ)) (q i).1 :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : (q i).1 ∈ W
  · obtain ⟨v,hv,hit⟩ := cover _ h
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun t => (U t).indicator (fun _ => (1:ℝ)) (q i).1) (fun t _ => nn t) hv)
    rw [indicator_of_mem h,indicator_of_mem hit]
  · rw [indicator_of_notMem h]
    exact Finset.sum_nonneg fun t _ => nn t

theorem oneHoleNuclear_gradient_cover {r₀ : ℝ} (hr₀ : 0 < r₀) (b : ℝ) :
    ∃ T : Finset Phys, ∀ (S : Lattice) {n : ℕ} (y : Phys) (z : ColumnSpace S n),
      oneHoleNuclear_gradient_sum (countWindow S y b) z ≤
        ∑ v ∈ T, oneHoleNuclear_sectorEnergy S (y+v) (2*r₀) z := by
  obtain ⟨T,cov⟩ := (isCompact_closedBall (0:Phys) (2*b)).elim_finite_subcover
    (fun x : Phys => ball x (2*r₀)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (by positivity)⟩)
  refine ⟨T,?_⟩
  intro S n y z
  let W := countWindow S y b
  let U (v : Phys) := radialCoreBall S (y+v) (2*r₀)
  have cover : ∀ x ∈ W, ∃ v ∈ T, x ∈ U v := by
    rintro x ⟨p,hp,rfl⟩
    have h : p-y ∈ closedBall (0:Phys) (2*b) := by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hp
    obtain ⟨v,hv,hit⟩ := mem_iUnion₂.mp (cov h)
    refine ⟨v,hv,p,?_,rfl⟩
    exact ball_subset_closedBall (by simpa [mem_ball,dist_eq_norm,sub_add_eq_sub_sub] using hit)
  have hU (v : Phys) : MeasurableSet (U v) := measurableSet_radialCoreBall _ _ _
  refine le_trans (b := ∑ v ∈ T, oneHoleNuclear_gradient_sum (U v) z) ?_
    (Finset.sum_le_sum fun v _ => oneHoleNuclear_gradient_le_sector S (y+v) (2*r₀) z)
  unfold oneHoleNuclear_gradient_sum
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_le_sum fun σ _ => ?_
  let u := columnSlice z r σ
  rw [← lintegral_finsetSum T (fun v _ =>
    (oneHoleNuclear_gradient_density_measurable (hU v) u).ennreal_ofReal)]
  refine lintegral_mono fun q => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => oneHoleNuclear_gradient_density_nonneg (U v) u q)]
  exact ENNReal.ofReal_le_ofReal (gradient_cover_point W T U cover u q)

/-- The gate term in the residual, summed over the original ensemble.
All radii on the kinetic side remain exactly twice the nuclear radius. -/
theorem oneHoleNuclear_gate_ensemble
    (hRes : oneHole_uniform_trace_residual_statement)
    (hCount : oneHole_uniform_trace_count_moments_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ r₀ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀) (k : ℕ)
    {b : ℝ} (hb : 0 < b) (wide : 2*r₀ ≤ b) :
    ∃ (C B : ℝ) (T : Finset Phys) (L : ℕ), 0 ≤ C ∧ 0 ≤ B ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
        (a : Fin (2*k+1)) (y : Phys) (hn : 1 ≤ spectators M l)
        (fit : ChartFits (Λ.supercell l hl) (2*r₀)), 2*b < greenInjectivityRadius (Λ.supercell l hl) →
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := oneHoleMaskedTrace E c Z δ k a
      let θ := oneHoleNuclear_original_profile S hr₀ y fit
      let χ := physicalCountProfile S y hb
      ∃ (hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n)
        (hu : ∀ r σ, sectorMemH2 S (columnSlice z r σ)),
      ∀ (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)), (∀ s, ‖g s‖ = 1) →
      ∀ (j : ℕ) (I : Finset (Fin 2 × (Fin 3 → ℤ))),
        (∑' r : ℕ, ∑ σ : Fin 2,
          let u : FermionSpace S n := ⟨columnSlice z r σ, hf r σ⟩
          ENNReal.ofReal (oneHoleNuclear_replacement_row θ.val g
            (shellGateKineticKet χ j u (hu r σ)) I)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal B +
          ∑ v ∈ T, oneHoleNuclear_sectorEnergy S (y+v) (2*r₀) z) := by
  obtain ⟨C,hC,modes⟩ := oneHoleNuclear_gate_modes hb
  obtain ⟨T,cover⟩ := oneHoleNuclear_gradient_cover hr₀ b
  obtain ⟨B,Lb,hB,count⟩ := hCount M c ρ_c Z δ hc hδ k (2*b) (by positivity) 1
  obtain ⟨_,Lr,_,res⟩ := hRes M c ρ_c Z δ hc hδ k
  refine ⟨C,B,T,max Lb Lr,hC,hB,?_⟩
  intro l hl large E a y hn fit big S n z θ χ
  obtain ⟨_,hz,_⟩ := res l hl ((le_max_right _ _).trans large) E a
  refine ⟨hz.opDomain.fermion,hz.opDomain.memH2,?_⟩
  intro g unit j I
  let W := countWindow S y b
  have hW : MeasurableSet W := measurableSet_radialCoreBall _ _ _
  have hm : oneHoleNuclear_count_sum W z ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (count l hl ((le_max_left _ _).trans large) E a y)
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add hm (cover S y z)))
  apply oneHoleNuclear_column_integrals hW z
  intro r σ
  exact modes hn y hr₀ fit wide big g unit j
    ⟨columnSlice z r σ,hz.opDomain.fermion r σ⟩ (hz.opDomain.memH2 r σ) I

end ThermalCrystals.Ground
