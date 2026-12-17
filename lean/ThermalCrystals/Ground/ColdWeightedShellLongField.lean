import ThermalCrystals.Ground.GroundFieldBudget
import ThermalCrystals.WeightedShellRelocation

/-! # The physical long-field cost of shrinking cube anchors in a ground ensemble

The dyadic count cap determines the cube spacing. The squared spacing cancels the
shell multiplier before integration against the original ground configuration law. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

/-- Exchange of electronic labels and domination of a finite truncation by the ground
law, for a finite family of nonnegative observables on all labels. -/
theorem GroundCell.truncated_tag_sum_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (J : ℕ) (F : Finset ℕ)
    (f : ℕ → Fin (M.q*l^3) → SectorConfig (M.q*l^3) → ℝ≥0∞) (mf : ∀ j i, Measurable (f j i))
    (perm : ∀ j i x, f j ⟨0,particles_pos M hl⟩ (x ∘ Equiv.swap ⟨0,particles_pos M hl⟩ i) = f j i x) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let i := (⟨0,particles_pos M hl⟩ : Fin N)
    (∑ t ∈ Finset.range J, ENNReal.ofReal (Γ.weight t) * ((N:ℝ≥0∞) *
      ∑ j ∈ F, ∫⁻ x, f j i x * ‖Γ.cell.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N)) ≤
      ∫⁻ x, ∑ j ∈ F, ∑ k, f j k x ∂Γ.configurationLaw := by
  intro S N i
  let μ := fermionConfigMeasure S N
  have mf' (j) : Measurable (fun x => ∑ k, f j k x) := Finset.measurable_fun_sum _ fun k _ => mf j k
  rw [Γ.lintegral_configurationLaw (Finset.measurable_fun_sum _ fun j _ => mf' j)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) (sum_le_tsum _)
  congr 1
  have each (j) : (N:ℝ≥0∞)*(∫⁻ x, f j i x*‖Γ.cell.ψ t x‖ₑ^2 ∂μ) =
      ∫⁻ x, (∑ k, f j k x)*‖Γ.cell.ψ t x‖ₑ^2 ∂μ :=
    weighted_reloc_tag_symmetrize S (particles_pos M hl) (f j) (mf j i) (perm j) (Γ.cell.fermionKet t)
  change (N:ℝ≥0∞) * (∑ j ∈ F, ∫⁻ x, f j i x * ‖Γ.cell.ψ t x‖ₑ^2 ∂μ) =
    ∫⁻ x, ENNReal.ofReal (‖Γ.cell.ψ t x‖^2) * (∑ j ∈ F, ∑ k, f j k x) ∂μ
  rw [Finset.mul_sum]
  simp_rw [each, enorm_sq_eq]
  have md := ((Lp.stronglyMeasurable (Γ.cell.ψ t)).measurable.norm.pow_const 2).ennreal_ofReal
  refine (lintegral_finsetSum (μ:=μ) (f:=fun j x => (∑ k, f j k x) * ENNReal.ofReal (‖Γ.cell.ψ t x‖^2))
    F (fun j _ => (mf' j).mul md)).symm.trans ?_
  exact lintegral_congr fun x => (Finset.sum_mul _ _ _).symm.trans (mul_comm _ _)

open private smearedTagBankWork_measurable smearedTagBankWork_perm from ThermalCrystals.WeightedShellRelocation
open private norm_le_three_mul from ThermalCrystals.WeightedShellLongGibbs

/-- On the actual shrinking spin-resolved banks, the long relocation uses one unweighted
physical field collar for the entire finite sum of count shells and ground levels. -/
theorem weighted_ground_smeared_tag_bank (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0:ℝ), ∀ {R h₀ : ℝ}, 0 ≤ R → 0 < h₀ → ∃ b : ℝ, 0 < b ∧
    ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) (Γ : GroundCell M l hl) (y : Phys)
      {a A : ℝ} (ha : 0 < a) (m J : ℕ) (F : Finset ℕ) (s : Fin 2),
      let S := Λ.supercell l hl
      let χ := (physicalCountProfile S y ha).val
      let N := M.q*l^3
      let i := (⟨0,particles_pos M hl⟩ : Fin N)
      3*(R+3*h₀) ≤ a → 2*a < greenInjectivityRadius S → 4*h₀ < greenInjectivityRadius S →
      ∀ Q : WeightedShellBanks S y R h₀ A m,
      (∑ t ∈ Finset.range J, ENNReal.ofReal (Γ.weight t) * ((N:ℝ≥0∞) *
        ∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellGate j (∑ k, χ (x k).1)^2) *
          smearedTagBankWork Γ.cell η Q s j i x * ‖Γ.cell.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N)) ≤
        5 * (ENNReal.ofReal (125*C*h₀^4) + ENNReal.ofReal (125*128*h₀^2*smearMass η.profile) *
          ∫⁻ x, ENNReal.ofReal (fieldEnergy (closedBall 0 b)
            (fullSmearChart Γ.cell η x (toCoord S y))) ∂Γ.configurationLaw) := by
  obtain ⟨C, hC, bound⟩ := weighted_tagged_long_anchor_square Λ η
  obtain ⟨D, hD, collar⟩ := fixed_field_collar η.compact
  refine ⟨C, hC, ?_⟩
  intro R h₀ hR hh₀
  let b := 3*(R+5*h₀+D)
  refine ⟨b, by dsimp [b]; positivity, ?_⟩
  intro M l hl Γ y a A ha m J F s S χ N i cover fit small Q
  let count (x : SectorConfig N) := ∑ v, χ (x v).1
  let f (j : ℕ) (k : Fin N) (x : SectorConfig N) :=
    ENNReal.ofReal (shellGate j (count x)^2) * smearedTagBankWork Γ.cell η Q s j k x
  have mf (j k) : Measurable (f j k) := by
    have cnt : Continuous count := by dsimp only [count]; fun_prop
    exact (((shellGate_smooth j).continuous.comp cnt).pow 2).measurable.ennreal_ofReal.mul
      (smearedTagBankWork_measurable Γ.cell η Q s j k)
  have perm (j : ℕ) (k : Fin N) (x : SectorConfig N) : f j i (x ∘ Equiv.swap i k) = f j k x := by
    dsimp only [f, count, Function.comp_apply]
    rw [Equiv.sum_comp (Equiv.swap i k) (fun v => χ (x v).1),
      smearedTagBankWork_perm, Equiv.swap_apply_left]
  let K := weightedShellCap
  let h (j) := weightedShellSpacing h₀ (K j) m
  have spacing (j) : 0 < h j ∧ h j ≤ h₀ := by
    have hk := weightedShellCap_one_le j
    have hs : 1 ≤ Real.sqrt ((K j)^m) := by simpa using Real.sqrt_le_sqrt (one_le_pow₀ hk (n:=m))
    exact ⟨div_pos (div_pos hh₀ (zero_lt_one.trans_le hs)) (zero_lt_one.trans_le hk),
      (div_le_self (div_nonneg hh₀.le (Real.sqrt_nonneg _)) hk).trans (div_le_self hh₀.le hs)⟩
  choose P prob support cost using fun j => weightedLongAnchorCost_physical_bank Γ.cell η y R h₀ (K j) m s
    (J := 8*2^j) (by positivity) (spacing j).1.le (by linarith [(spacing j).2]) (fun c => Q.cube j c s)
  let energy (x : SectorConfig N) := fieldEnergy (closedBall 0 b) (fullSmearChart Γ.cell η x (toCoord S y))
  let E (x : SectorConfig N) := ENNReal.ofReal (125*(128*h₀^2*smearMass η.profile*energy x + C*h₀^4))
  have shell (j : ℕ) (x : SectorConfig N) :
      (∑ k, f j k x) ≤ ENNReal.ofReal (shellGate j (count x)^2) * E x := by
    change (∑ k, ENNReal.ofReal (shellGate j (count x)^2) * smearedTagBankWork Γ.cell η Q s j k x) ≤ _
    rw [← Finset.mul_sum]
    by_cases act : padded j (count x)
    · apply mul_le_mul_right
      have eqn : (∑ k, smearedTagBankWork Γ.cell η Q s j k x) =
          weightedLongAnchorCost Γ.cell η x (toCoord S y) R h₀ (K j) m (P j) := by
        rw [cost j x]
        dsimp only [smearedTagBankWork, smearedTagMean]
        rw [← Finset.mul_sum]
        apply congrArg (_ * ·)
        rw [Finset.sum_comm]
      rw [eqn]
      have cnt := patchN_le_physicalProfile S y ha cover fit x
      have cap : count x ≤ K j := by dsimp [K,weightedShellCap]; linarith [act.2]
      apply bound M l hl 1 Γ.cell x (toCoord S y) R h₀ (K j) m hh₀ (weightedShellCap_one_le j)
        (isCompact_closedBall 0 b) (cnt.trans cap) _ (P j) (prob j) (fun c _ => support j c)
      intro c hc v hv t ht
      rw [mem_closedBall, dist_zero_right]
      apply norm_le_three_mul (by positivity : 0 ≤ R+5*h₀+D)
      exact collar (spacing j).1 (spacing j).2 c hc v hv t ht
    · simp [shellGate_off act]
  have hmass : 0 ≤ smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
  have split (x) : E x = ENNReal.ofReal (125*C*h₀^4) +
      ENNReal.ofReal (125*128*h₀^2*smearMass η.profile) * ENNReal.ofReal (energy x) := by
    have hn : 0 ≤ energy x := integral_nonneg fun _ => sq_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply congrArg ENNReal.ofReal
    ring
  refine (Γ.truncated_tag_sum_le J F f mf perm).trans ?_
  calc _ ≤ ∫⁻ x, 5 * E x ∂Γ.configurationLaw := by
            apply lintegral_mono
            intro x
            refine (Finset.sum_le_sum (fun j _ => shell j x)).trans ?_
            rw [← Finset.sum_mul]
            apply mul_le_mul_left
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
            have hn : 0 ≤ count x := Finset.sum_nonneg fun v _ => profile_nonneg S y ha fit _
            exact (ENNReal.ofReal_le_ofReal (shell_overlap hn F)).trans_eq (by norm_num)
       _ = _ := by
            rw [lintegral_const_mul' _ _ (by norm_num : (5:ℝ≥0∞) ≠ ⊤)]
            simp_rw [split]
            rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const, measure_univ, mul_one]


/-- On the true ground configuration law, the field integral on a physical ball increases
with its radius and is finite at every cell size, for every neutral smear. -/
theorem GroundCell.field_collar_enlarge {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (η : NeutralSmear) (y : Phys) {a b : ℝ} (ab : a ≤ b) :
    let S := Λ.supercell l hl
    let E := fun r : ℝ => ∫⁻ x, ENNReal.ofReal (fieldEnergy (closedBall 0 r)
      (fullSmearChart Γ.cell η x (toCoord S y))) ∂Γ.configurationLaw
    E a ≤ E b ∧ E b ≠ ⊤ := by
  intro S E
  have law (r) : E r = ENNReal.ofReal (∫ v in closedBall (0:Phys) r,
      Γ.expectedFieldSquare η (toCell (toCoord S y+toCoord S v))) :=
    Γ.collar_expectedFieldSquare η (toCoord S y) (isCompact_closedBall _ r)
  rw [law a, law b]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_ne_top⟩
  have hq : Continuous (fun v : Phys => toCell (toCoord S y + toCoord S v)) := by
    have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  exact setIntegral_mono_set (((Γ.continuous_expectedFieldSquare η).comp hq).continuousOn.integrableOn_compact
    (isCompact_closedBall _ b)) (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => closedBall_subset_closedBall ab hx)

end ThermalCrystals.Ground
