import ThermalCrystals.Ground.PhysicalGround
import ThermalCrystals.WeightedShellGateKinetic

/-! # Kinetic costs of the shrinking shell banks in a ground ensemble

Each estimate sums the physical Fourier residual against the finite ground mixture
with the same level cutoff and count window on both sides. -/

noncomputable section
open MeasureTheory Set Metric Filter Classical
namespace ThermalCrystals.Ground
open PhysicalBoundary WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

/-- The ground-weighted anchor kinetic cost is bounded by a fixed local count moment. -/
theorem weighted_ground_anchor_kinetic {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (y : Phys) {R h₀ A a : ℝ} (hh₀ : 0 < h₀) (hA : 0 ≤ A) (ha : 0 < a)
    (cover : 3*(R+3*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl))
    (m J : ℕ) (F : Finset ℕ) (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) :
    let S := Λ.supercell l hl
    let χ := physicalCountProfile S y ha
    let d := weightedShellDegree m
    ∑ t ∈ Finset.range J, Γ.weight t *
      ∑ j ∈ F, Q.kineticWork j (physicalShell S (M.q*l^3) χ.val j (Γ.cell.fermionKet t)) ≤
      (A*(5*8^d)) * ∑ t ∈ Finset.range J, Γ.weight t *
        WardPilot.moment S (countWindow S y a) (d+1) (Γ.cell.ψ t) := by
  intro S χ d
  have hN : 1 ≤ M.q*l^3 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  let v := fun j => physicalShell S (M.q*l^3) χ.val j (Γ.cell.fermionKet t)
  have per := Finset.sum_le_sum (s := F) fun j _ => Q.kineticWork_le hh₀ hA hN ha cover fit j (v j)
  have sum : ∑ j ∈ F, Q.kineticWork j (v j) ≤
      A * ∑ j ∈ F, (weightedShellCap j)^d * WardPilot.moment S (countWindow S y a) 1 (v j).val := by
    rw [Finset.mul_sum]
    simpa only [mul_assoc] using per
  have price := shell_moment_price_sum S y ha fit d F (Γ.cell.fermionKet t)
  have total := sum.trans (mul_le_mul_of_nonneg_left price hA)
  exact (mul_le_mul_of_nonneg_left total (Γ.weight_nonneg t)).trans_eq (by
    let P := WardPilot.moment S (countWindow S y a) (d+1) (Γ.cell.ψ t)
    change Γ.weight t * (A * (5*8^d * P)) = (A*(5*8^d)) * (Γ.weight t * P)
    ring)

/-- The ground-weighted cube cutoff residual is bounded by the moment and kinetic energy
of the original columns. -/
theorem weighted_ground_cutoff_kinetic (Λ : Lattice) {R h₀ a : ℝ}
    (hR : 0 ≤ R) (hh₀ : 0 < h₀) (ha : 0 < a) (cover : 3*(R+5*h₀) < a) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys)
      (M : NeutralMotif Λ) (Γ : GroundCell M l hl) {Z : ℝ}
      (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ Z m) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let χ := physicalCountProfile S y ha
      let U := countWindow S y a
      let k := weightedShellDegree m
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let hh j := (weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m).1
      let v j t := physicalShell S (M.q*l^3) χ.val j (Γ.cell.fermionKet t)
      (∑ t ∈ Finset.range J, Γ.weight t * ∑ j ∈ F, (weightedShellCap j)^m *
        ∑ c ∈ labels R (h j), (((8*2^j:ℕ):ℝ))⁻¹ * (∑ b, ∑' e,
          ‖shellCubeCutoffMode (shellCubeProfile S y (hh j) c) (fun s => (Q.cube j c s).g b) (v j t) e‖^2)) ≤
        ∑ t ∈ Finset.range J, Γ.weight t * (A * WardPilot.moment S U (k+1) (Γ.cell.ψ t) +
          B * WardPilot.weightedKinetic S χ.val χ.val k (Γ.cell.ψ t)) := by
  obtain ⟨A,B,ha₀,hb₀,ev⟩ := weighted_shell_cutoff_kinetic Λ hR hh₀ ha cover m
  refine ⟨A,B,ha₀,hb₀,?_⟩
  filter_upwards [ev] with l col
  intro hl y M Γ Z Q F J S χ U k h hh v
  let N := M.q*l^3
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Γ.weight_nonneg t)
  refine le_trans ?_ (col hl y hN (Γ.cell.fermionKet t) (Γ.cell.graph t) F)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm,Finset.mul_sum _ _ (N:ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _)
  exact (shell_cube_cutoff_modes hN (by positivity : 0 < 8*2^j) χ (shellCubeProfile S y (hh j) c)
    (fun b s => (Q.cube j c s).g b) (fun b s => (Q.cube j c s).unit b) (Γ.cell.fermionKet t) (Γ.cell.graph t) j).2

/-- The count-gate commutator is bounded on the same ground truncation, with both
spin channels and the normalized physical bank average. -/
theorem weighted_ground_gate_kinetic (Λ : Lattice) {R h₀ a : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a)
    (cover : 3*(R+3*h₀) ≤ a) (m : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys) (M : NeutralMotif Λ)
      (Γ : GroundCell M l hl) {Z : ℝ} (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ Z m)
      (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let N := M.q*l^3
      let χ := physicalCountProfile S y ha
      let η := (physicalCountProfile S y (mul_pos two_pos ha)).val
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
      let v j t := shellGateKineticKet χ j (Γ.cell.fermionKet t) (Γ.cell.graph t)
      (∑ t ∈ Finset.range J, Γ.weight t * ∑ j ∈ F, (weightedShellCap j)^m *
        ∑ c ∈ labels R (h j), (((8*2^j:ℕ):ℝ))⁻¹ * (∑ b, ∑' e : Fin 2 × (Fin 3 → ℤ),
          ‖taggedReplacement S (cutoffPlaneWave S (θ j c) e.1 e.2) ((Q.cube j c e.1).g b) N (v j t)‖^2)) ≤
        ∑ t ∈ Finset.range J, Γ.weight t * (A * WardPilot.moment S (countWindow S y a) (m+3) (Γ.cell.ψ t) +
          B * WardPilot.weightedKinetic S η η m (Γ.cell.ψ t)) := by
  obtain ⟨A,B,hA,hB,ev⟩ := weighted_shell_gate_column Λ hh₀ ha cover m
  refine ⟨A,B,hA,hB,?_⟩
  filter_upwards [ev] with l col
  intro hl y M Γ Z Q F J S N χ η h θ v
  have hN := particles_pos M hl
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Γ.weight_nonneg t)
  refine le_trans ?_ (col hl y (Γ.cell.ψ t) F)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_)
    (pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _)
  let C := ∫ q, tagWeight S (toCell (toCoord S y)) (h j) c q *
    ‖correction S (scalarJet (profileCountJet (N := N) χ) (shellGate_smooth j)) (Γ.cell.ψ t) q‖^2 ∂fermionConfigMeasure S N
  have each (b : Fin (8*2^j)) :
      (∑' e : Fin 2 × (Fin 3 → ℤ), ‖taggedReplacement S (cutoffPlaneWave S (θ j c) e.1 e.2)
        ((Q.cube j c e.1).g b) N (v j t)‖^2) ≤ C := by
    have modes := kinetic_modes hN (θ j c) (fun s => (Q.cube j c s).g b) (D := 1)
      (fun s => by rw [(Q.cube j c s).unit b]; norm_num) (v j t)
    refine modes.2.trans_eq ?_
    rw [one_mul]
    change (∫ q, (∑ i, θ j c (q i).1^2) * ‖(shellGateKineticKet χ j (Γ.cell.fermionKet t) (Γ.cell.graph t)).val q‖^2
      ∂fermionConfigMeasure S N) = C
    unfold shellGateKineticKet
    rw [gate_error_val χ j (Γ.cell.fermionKet t) (Γ.cell.graph t)]
    rfl
  calc
    _ ≤ (((8*2^j:ℕ):ℝ))⁻¹ * ∑ _b : Fin (8*2^j), C := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => each b) (by positivity)
    _ = C := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

end ThermalCrystals.Ground
