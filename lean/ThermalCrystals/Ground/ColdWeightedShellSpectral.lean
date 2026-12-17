import ThermalCrystals.Ground.ColdWeightedShellFourier
import ThermalCrystals.WeightedShellSpectralTransfer

/-! # Summing the ground shell Fourier occupations

The low modes are the ordinary removal cost. A bound on the high-mode
occupation on each cube is summed over the same ground levels, bank members
and reciprocal vectors with both spins. -/

noncomputable section
open MeasureTheory Set Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary WardShell TaggedHessian PhysicalSpectator RadialCountGate GateKinetic
open private cube_trace_hasSum cube_bank_swap from ThermalCrystals.WeightedShellSpectralTransfer

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Freq" => Fin 2 × (Fin 3 → ℤ)

/-- A nonnegative multiple of the four physical high-mode residuals, with the
normalized bank average, gives the same multiple in the full shell trace. -/
theorem weighted_ground_shell_fourier_sum (Γ : GroundCell M l hl) (y : Phys) {a R h₀ A : ℝ}
    (ha : 0 < a) {m : ℕ} (Q : WeightedShellBanks S y R h₀ A m) (j : ℕ)
    (T : Finset ℕ) (P : Index → WardPilot.Profile S)
    (X : ℕ → Index → Fin (8*2^j) → Freq → FermionSpace S N)
    (sX : ∀ t c k, Summable (fun e => ‖X t c k e‖^2)) {C : ℝ} (hC : 0 ≤ C)
    (high : ∀ c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m), ∀ e : Freq,
      weightedShellCap j < Lattice.kin S 0 e.2 →
        (Lattice.kin S 0 e.2)^2 * (∑ t ∈ T, Γ.weight t * annihilatorSquare S
          (cutoffPlaneWave S (P c).val e.1 e.2)
          (physicalShell S N (physicalCountProfile S y ha).val j (Γ.cell.fermionKet t)).val) ≤
        C * ((((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑ t ∈ T, Γ.weight t *
          shellCubeResidualWork Γ.cell (physicalCountProfile S y ha) (P c) j t
            (fun s => (Q.cube j c s).g k) (fun s => (Q.cube j c s).domain k) (X t c k) e)) :
    let χ := physicalCountProfile S y ha
    let K := weightedShellCap j
    let L := labels R (weightedShellSpacing h₀ K m)
    let v t := physicalShell S N χ.val j (Γ.cell.fermionKet t)
    let g c k s := (Q.cube j c s).g k
    (∑ t ∈ T, Γ.weight t*(K^m * ∑ c ∈ L, ∑' e : Freq, (Lattice.kin S 0 e.2)^2 *
      annihilatorSquare S (cutoffPlaneWave S (P c).val e.1 e.2) (v t).val)) ≤
    (∑ t ∈ T, Γ.weight t*(K^m * ∑ c ∈ L, shellLowFourierWork S (P c).val K (v t))) +
    C * (∑ t ∈ T, Γ.weight t*(K^m * ∑ c ∈ L, (((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑' e,
      shellCubeResidualWork Γ.cell χ (P c) j t (g c k) (fun s => (Q.cube j c s).domain k) (X t c k) e)) := by
  classical
  intro χ K L v g
  let lam (e : Freq) := Lattice.kin S 0 e.2
  let occ t c (e : Freq) := annihilatorSquare S (cutoffPlaneWave S (P c).val e.1 e.2) (v t).val
  let mass t c e := (lam e)^2 * occ t c e
  let low t c e := if lam e ≤ K then mass t c e else 0
  let D t c k := shellCubeResidualWork Γ.cell χ (P c) j t (g c k)
    (fun s => (Q.cube j c s).domain k) (X t c k)
  let avg := (((8*2^j:ℕ):ℝ))⁻¹
  let err t c (e : Freq) := avg * ∑ k, D t c k e
  have kw : 0 ≤ K^m := pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _
  have err0 (t c e) : 0 ≤ err t c e := by
    apply mul_nonneg (show 0 ≤ avg by dsimp [avg]; positivity)
    exact Finset.sum_nonneg fun k _ => by dsimp only [D,shellCubeResidualWork]; positivity
  have hn := particles_pos M hl
  have sm (t c) : Summable (mass t c) := (cut_hessian_readout S hn (P c) (v t).val
    (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (Γ.cell.fermionKet t) (Γ.cell.graph t)).choose).1
  have sl (t c) : Summable (low t c) := by
    let U : Set Freq := {e | lam e ≤ K}
    exact (summable_subtype_iff_indicator (s := U) (f := mass t c)).mp ((sm t c).subtype (· ∈ U))
  have sd (t c k) : Summable (D t c k) := (shellCubeResidualWork_sum Γ.cell hn χ (P c) j t (g c k)
    (fun s => (Q.cube j c s).domain k) (fun s => (Q.cube j c s).unit k) _ (sX t c k)).1
  have se (t c) : Summable (err t c) := (summable_sum fun k _ => sd t c k).mul_left avg
  have ee (t c) : (∑' e, err t c e) = avg * ∑ k, ∑' e, D t c k e := by
    simp only [err,tsum_mul_left,Summable.tsum_finsetSum (fun k _ => sd t c k)]
  have main (e : Freq) :
      K^m*(∑ c ∈ L, ∑ t ∈ T, Γ.weight t*mass t c e) ≤
      K^m*(∑ c ∈ L, ∑ t ∈ T, Γ.weight t*low t c e) +
      C*(K^m*(∑ c ∈ L, ∑ t ∈ T, Γ.weight t*err t c e)) := by
    by_cases hi : K < lam e
    · have each (c) (hc : c ∈ L) :
          (∑ t ∈ T, Γ.weight t*mass t c e) ≤ C*(∑ t ∈ T, Γ.weight t*err t c e) := by
        have eqm : (∑ t ∈ T, Γ.weight t*mass t c e) = (lam e)^2 * ∑ t ∈ T, Γ.weight t * occ t c e := by
          simp only [mass,Finset.mul_sum,mul_left_comm (Γ.weight _) ((lam e)^2)]
        rw [eqm, show (∑ t ∈ T, Γ.weight t*err t c e) = avg * ∑ k, ∑ t ∈ T, Γ.weight t*D t c k e from
          cube_bank_swap T Γ.weight avg (fun t k => D t c k e)]
        exact high c hc e hi
      have bound := mul_le_mul_of_nonneg_left (Finset.sum_le_sum each) kw
      simpa only [low,ite_eq_right (not_le.mpr hi),mul_zero,Finset.sum_const_zero,zero_add,
        ← Finset.mul_sum,mul_left_comm (K^m) C] using bound
    · have pos := mul_nonneg hC (mul_nonneg kw (Finset.sum_nonneg (s := L) fun c _ =>
        Finset.sum_nonneg (s := T) fun t _ => mul_nonneg (Γ.weight_nonneg t) (err0 t c e)))
      simp only [low,ite_eq_left (not_lt.mp hi)]
      exact le_add_of_nonneg_right pos
  have allH := cube_trace_hasSum T L Γ.weight (K^m) mass (fun t _ c _ => sm t c)
  have lowH := cube_trace_hasSum T L Γ.weight (K^m) low (fun t _ c _ => sl t c)
  have errH := cube_trace_hasSum T L Γ.weight (K^m) err (fun t _ c _ => se t c)
  have out := hasSum_le main allH (lowH.add (errH.mul_left C))
  simpa only [ee,low,shellLowFourierWork,mass,lam,occ,avg,D] using out

end ThermalCrystals.Ground
