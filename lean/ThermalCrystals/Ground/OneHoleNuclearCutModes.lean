import ThermalCrystals.Ground.OneHoleNuclearCutProfile
import ThermalCrystals.Ground.OneHoleNuclearSlot

/-! # All-frequency kinetic commutator on one selected shell

Keep the signed difference until after the mode sum. Each of the
three directional integrals sees only the original unshelled slice,
and antisymmetry cancels the particle factor exactly.
-/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian GateKinetic RadialCountGate Transport

variable {S : Lattice} {n : ℕ} {r₀ : ℝ}

private theorem cut_direction (U : Set Cell) (hU : MeasurableSet U)
    (χ θ : WardPilot.Profile S) (u : SpaceSpinL2 S n) (i : Fin n) (j : ℕ)
    (d : Fin 3) {B : ℝ}
    (bd : ∀ x, |θ.d d x| ≤ B ∧ |θ.dd d x| ≤ B)
    (off : ∀ x, x ∉ U → θ.d d x = 0 ∧ θ.dd d x = 0) :
    (∫ q, shellGate j (∑ k, χ.val (q k).1) ^ 2 *
      (θ.dd d (q i).1 ^ 2 * ‖u q‖^2 + 4 * (θ.d d (q i).1 ^ 2 *
        ‖WardPilot.first S u i d q‖^2)) ∂fermionConfigMeasure S n) ≤
      4*B^2 * ∫ q, oneHoleNuclear_slot U u i q ∂fermionConfigMeasure S n := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun q => by positivity)
    ((oneHoleNuclear_slot_integrable hU u i).const_mul _) (.of_forall fun q => ?_)
  have hgate := gate_sq_le_one j (∑ k, χ.val (q k).1)
  refine (mul_le_of_le_one_left (by positivity) hgate).trans ?_
  change θ.dd d (q i).1 ^ 2 * ‖u q‖^2 +
      4 * (θ.d d (q i).1 ^ 2 * ‖hardySectorGradient S u i d q‖^2) ≤
      4 * B^2 * oneHoleNuclear_slot U u i q
  by_cases hx : (q i).1 ∈ U
  · have slot : oneHoleNuclear_slot U u i q = ‖u q‖^2 +
        ∑ a, ‖hardySectorGradient S u i a q‖^2 := by
      simp only [oneHoleNuclear_slot, Set.indicator_of_mem hx, one_mul]
    rw [slot, mul_add (4 * B^2)]
    obtain ⟨hd,hdd⟩ := bd (q i).1
    have h1 : θ.dd d (q i).1 ^ 2 ≤ B^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdd 2
    have h2 : θ.d d (q i).1 ^ 2 ≤ B^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have h3 : θ.dd d (q i).1 ^ 2 ≤ 4 * B^2 := h1.trans (by nlinarith [sq_nonneg B])
    refine add_le_add (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) ?_
    rw [mul_assoc 4 (B^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 (Finset.single_le_sum
      (f := fun a => ‖hardySectorGradient S u i a q‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ d)) (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  · simp [oneHoleNuclear_slot, hx, (off _ hx).1, (off _ hx).2]

/-- The two terms in the physical probe that must be summed together. -/
def oneHoleNuclear_cut_mode (θ : WardPilot.Profile S)
    (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)) (v : FermionSpace S n)
    (p : Fin 2 × (Fin 3 → ℤ)) : ℝ :=
  let f := cutoffPlaneWave S θ.val p.1 p.2
  ‖(S.kin 0 p.2 : ℂ) • taggedReplacement S f (g p.1) n v -
    taggedReplacement S (probeKinOp S f (clipped_mode_graph S θ p.1 p.2)) (g p.1) n v‖^2

theorem oneHoleNuclear_cut_modes (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Lattice} {m : ℕ}, 1 ≤ m →
      ∀ (y : Phys) (fit : ChartFits L (2*r₀)) {b : ℝ} (hb : 0 < b),
        2*r₀ < b → 2*b < greenInjectivityRadius L →
      ∀ (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure L)), (∀ s, ‖g s‖ = 1) →
      ∀ (j : ℕ) (u : FermionSpace L m), sectorMemH2 L u.val →
      let χ := physicalCountProfile L y hb
      let θ := oneHoleNuclear_original_profile L hr₀ y fit
      let v := physicalShell L m χ.val j u
      Summable (oneHoleNuclear_cut_mode θ g v) ∧
      (∑' p, oneHoleNuclear_cut_mode θ g v p) ≤
        C * oneHoleNuclear_local_cost (radialCoreBall L y (2*r₀)) u.val := by
  obtain ⟨B,_,profile⟩ := oneHoleNuclear_cut_profile hr₀
  refine ⟨18*B^2,by positivity,?_⟩
  intro L m hm y fit b hb wide big g unit j u hu χ θ v
  obtain ⟨plateau,bd,off⟩ := profile L y fit hb wide big
  have hv : sectorMemH2 L v.val :=
    (countMultiplier_graph L χ (shellGate j) (shellGate_smooth j) u hu).choose
  obtain ⟨summ,bound⟩ := cutoff_commutator_modes hm θ g unit v hv
  refine ⟨summ,bound.trans ?_⟩
  let i : Fin m := ⟨0,hm⟩
  let U := radialCoreBall L y (2*r₀)
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have cost := shell_correction_le hm χ θ plateau j u.val hu
  have price := cost.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun d _ =>
    cut_direction U hU χ θ u.val i j d (bd d) (off d)) (by norm_num))
  unfold v
  rw [physicalShell_val]
  refine (mul_le_mul_of_nonneg_left price (Nat.cast_nonneg m)).trans_eq ?_
  rw [oneHoleNuclear_local_cost, ← oneHoleNuclear_slot_exchange hU u.val u.property hu.memH1 i,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end ThermalCrystals.Ground
