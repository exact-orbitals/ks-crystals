import ThermalCrystals.GibbsLocalSpinChamber

/-! # Canonical-weighted trace on an accepted labelled occupation chamber -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

/-- On the original labelled space the acceptance tests the old inside list,
with every old exterior coordinate still outside the same spatial chamber. -/
def acceptedChamber {N n m : ℕ} (e : Fin n ⊕ Fin m ≃ Fin N) (U : Set Cell)
    (E : Set (SectorConfig n)) : Set (SectorConfig N) :=
  (chamberJoin e).symm ⁻¹' ((E ∩ chamberPositions U) ×ˢ chamberPositions Uᶜ)

theorem measurableSet_acceptedChamber {N n m : ℕ} (e : Fin n ⊕ Fin m ≃ Fin N)
    {U : Set Cell} (hU : MeasurableSet U) {E : Set (SectorConfig n)} (hE : MeasurableSet E) :
    MeasurableSet (acceptedChamber e U E) :=
  (chamberJoin e).symm.measurable ((hE.inter (measurableSet_chamberPositions U hU)).prod
    (measurableSet_chamberPositions Uᶜ hU.compl))

theorem acceptedColumn_mass {N n m : ℕ} (S : Lattice) (e : Fin n ⊕ Fin m ≃ Fin N)
    {U : Set Cell} (hU : MeasurableSet U) {E : Set (SectorConfig n)} (hE : MeasurableSet E)
    (v : SpaceSpinL2 S N) :
    (∫ y in E, ∫ b, ‖chamberColumn S e U v y b‖^2 ∂fermionConfigMeasure S m
      ∂fermionConfigMeasure S n) =
      ∫ x in acceptedChamber e U E, ‖v x‖^2 ∂fermionConfigMeasure S N := by
  classical
  let J := chamberJoin e
  let A := acceptedChamber e U E
  let F := A.indicator (fun x => ‖v x‖^2)
  have mA := measurableSet_acceptedChamber e hU hE
  have int := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)).indicator mA
  rw [← integral_indicator hE,← integral_indicator mA,← (chamberJoin_preserving S e).integral_comp' F,
    integral_prod (fun q => F ((chamberJoin e) q)) ((chamberJoin_preserving S e).integrable_comp_of_integrable int)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ E
  · rw [indicator_of_mem hy]
    apply integral_congr_ae
    filter_upwards with b
    by_cases hi : y ∈ chamberPositions U <;> by_cases ho : b ∈ chamberPositions Uᶜ <;>
      simp [F,A,J,acceptedChamber,chamberColumn,hy,hi,ho]
  · rw [indicator_of_notMem hy]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards with b
    simp [F,A,J,acceptedChamber,hy]

/-- Sum the actual gated eigenlevel masses with the original canonical
weights. A measurable subevent can depend on all electron positions and
spins, and zero gate or subevent mass is allowed. -/
theorem GibbsCell.accepted_gated_level_mass {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl) (g : SectorConfig (M.q*l^3) → ℝ)
    (hm : Measurable g) (hg : ∀ x, |g x|≤1) {A : Set (SectorConfig (M.q*l^3))} (hA : MeasurableSet A) :
    HasSum (fun j => canonicalGibbs B.levels j * ∫ x in A, ‖B.radialGatedKet g hm hg j x‖^2
      ∂fermionConfigMeasure (Λ.supercell l hl) _) ((B.radialGateLaw g) A).toReal := by
  let F := A.indicator (fun x => g x^2)
  have mF : Measurable F := (hm.pow_const 2).indicator hA
  have bd x : 0≤F x ∧ F x≤1 := by
    by_cases hx : x∈A
    · simpa only [F,indicator_of_mem hx,sq_abs,one_pow] using
        And.intro (sq_nonneg (g x)) (pow_le_pow_left₀ (abs_nonneg (g x)) (hg x) 2)
    · simp [F,hx]
  obtain ⟨sum,eqn⟩ := B.bounded_observable F mF bd
  have endMass : (∫ x, F x ∂B.configurationLaw) = ((B.radialGateLaw g) A).toReal := by
    rw [integral_indicator hA,GibbsCell.radialGateLaw,withDensity_apply _ hA]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hm.pow_const 2).aestronglyMeasurable
  apply (sum.hasSum_iff.mpr (eqn.trans endMass)).congr_fun
  intro j
  congr 1
  rw [← integral_indicator hA]
  have rep : ⇑(B.radialGatedKet g hm hg j) =ᵐ[fermionConfigMeasure (Λ.supercell l hl) _]
      fun x => (g x:ℂ)*B.ψ j x := MemLp.coeFn_toLp _
  apply integral_congr_ae
  filter_upwards [rep] with x hx
  by_cases mem : x∈A <;> simp [F,mem,hx,norm_mul,Complex.norm_real,mul_pow,sq_abs,mul_comm]

/-- The true Gibbs sum of the trace masses tested by the window operator.
The placement multiplicity appears on both sides; dividing by the full
smooth success gives the corresponding selected-law mass. -/
theorem GibbsCell.window_chamber_trace_mass {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l n m : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl) (e : Fin n ⊕ Fin m ≃ Fin (M.q*l^3))
    {U : Set Cell} (hU : MeasurableSet U) {E : Set (SectorConfig n)} (hE : MeasurableSet E)
    (g : SectorConfig (M.q*l^3) → ℝ) (hm : Measurable g) (hg : ∀ x, |g x|≤1) (mult : ℝ) :
    let S := Λ.supercell l hl
    HasSum (fun j => canonicalGibbs B.levels j * ∫ y in E, mult *
      ∫ b, ‖chamberColumn S e U (B.radialGatedKet g hm hg j) y b‖^2 ∂fermionConfigMeasure S m
      ∂fermionConfigMeasure S n) (mult * ((B.radialGateLaw g) (acceptedChamber e U E)).toReal) := by
  intro S
  apply ((B.accepted_gated_level_mass g hm hg (measurableSet_acceptedChamber e hU hE)).mul_left mult).congr_fun
  intro j
  rw [integral_const_mul,acceptedColumn_mass S e hU hE]
  ring

end ThermalCrystals.PhysicalBoundary
