module

public import ThermalCrystals.WeightedShellHessianLocalization
public import ThermalCrystals.WeightedShellHighHeat
public import ThermalCrystals.WeightedShellLowModes
public import ThermalCrystals.WeightedShellCountCutoff

/-!
# The transfer inequality on one shell

At high frequencies, the squared norm of the state with an electron removed is bounded by four
error terms, for the kinetic energy of the orbitals, the cutoff of the cube, the cutoff of the
electron count and the Coulomb interaction, and by the term with the adjoint replacement. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
/-- The sum of the squared norms of the four error terms. -/
def shellCubeResidualWork (B : GibbsCell M β l hl) (χ P : WeightedDerivatives.Profile S) (j t : ℕ)
    (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S)) (hg : ∀ s, sectorMemH2 S (oneElectron S (g s)))
    (X : OrbitalIndex → FermionSpace S N) (e : OrbitalIndex) : ℝ :=
  let f := cutoffPlaneWave S P.val e.1 e.2
  let v := countShell S N χ.val j (B.fermionKet t)
  ‖taggedReplacement S f (kineticOrbital S (g e.1) (hg e.1)) N v‖^2 +
    ‖shellCubeCutoffMode P g v e‖^2 +
    ‖taggedReplacement S f (g e.1) N (shellCountCutoffKineticKet χ j (B.fermionKet t) (B.graph t))‖^2 +
    ‖X e‖^2

/-- The inequality for one Fourier mode with kinetic energy above `K`. -/
theorem weighted_cube_kms_mode (B : StateMixture M β l hl) (balance : B.DetailedBalance) (hN : 2 ≤ N) (y : Phys)
    {a R h₀ A : ℝ} (ha : 0 < a) (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a)
    (fit : 2*a < greenInjectivityRadius S) {m : ℕ} (Q : WeightedShellBanks S y R h₀ A m)
    (j : ℕ) {c : FourierMode} (hc : c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m))
    (P : WeightedDerivatives.Profile S) (J : Finset ℕ) (e : OrbitalIndex) (high : weightedShellCap j < Lattice.kin S 0 e.2)
    (X : ℕ → Fin (8*2^j) → OrbitalIndex → FermionSpace S N)
    (col : ∀ t ∈ J, ∀ k i, inner ℂ (B.fermionKet i) (X t k e) =
      replacementKernel S (cutoffPlaneWave S P.val e.1 e.2) ((Q.cube j c e.1).g k)
        (coulomb M l hl B.green) (B.fermionKet i) (countShell S N (countProfile_cartesian S y ha).val j (B.fermionKet t))) :
    let χ := countProfile_cartesian S y ha
    let f := cutoffPlaneWave S P.val e.1 e.2
    let g k s := (Q.cube j c s).g k
    let p := B.weight
    let lam := Lattice.kin S 0 e.2
    let rev k := ∑' t, p t * ‖(truncatedReplacement S N f (g k e.1) χ.val
      ⟨shellCutoff j,(shellCutoff_smooth j).continuous⟩).adjoint (B.ψ t)‖^2
    lam^2 * (∑ t ∈ J, p t * annihilatorSquare S f (countShell S N χ.val j (B.fermionKet t)).val) ≤
      16 * ((((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑ t ∈ J, p t *
        shellCubeResidualWork B.toGibbsCell χ P j t (g k) (fun s => (Q.cube j c s).domain k) (X t k) e) +
      2 * ((2/(Real.exp 1*β)*lam*Real.exp (-β*lam/4)) * ((((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, rev k)) := by
  intro χ f g p lam rev
  let orbitals := Q.cube j c e.1
  let v t := countShell S N χ.val j (B.fermionKet t)
  let G t := shellCountCutoffKineticKet χ j (B.fermionKet t) (B.graph t)
  let D k t := shellCubeResidualWork B.toGibbsCell χ P j t (g k) (fun s => (Q.cube j c s).domain k) (X t k) e
  let anchor k t := taggedReplacement S f (kineticOrbital S (orbitals.g k) (orbitals.domain k)) N (v t)
  let cut k t := shellCubeCutoffMode P (g k) (v t) e
  let gate k t := taggedReplacement S f (orbitals.g k) N (G t)
  let rest k t := anchor k t - taggedReplacement S (kineticOrbital S f (clipped_mode_graph S P e.1 e.2))
    (orbitals.g k) N (v t) + (lam:ℂ) • taggedReplacement S f (orbitals.g k) N (v t) + gate k t + X t k e
  let avg := (((8*2^j:ℕ):ℝ))⁻¹
  let H := 2/(Real.exp 1*β)*lam*Real.exp (-β*lam/4)
  have hs := weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m
  have kms := B.shell_anchor_transfer balance hN J e.1 f (clipped_mode_graph S P e.1 e.2) (cutoffPlaneWave_spin _ _ _ _)
    orbitals.g orbitals.domain orbitals.unit orbitals.spin χ (profile_nonneg S y ha fit) j orbitals.support orbitals.measurable orbitals.vanishes
    (countWindow S y (a/2)) (countProfile_plateau S y ha fit)
    (fun k => (orbitals.subset_ball k).trans (shell_cube_ball_subset S y hs.1 hs.2 cover hc))
    orbitals.disjoint (by push_cast; exact le_refl _) (by positivity)
    ((zero_lt_one.trans_le (weightedShellCap_one_le j)).trans high) (fun k t => X t k e) (fun k t ht i => col t ht k i)
  change lam^2 * _ ≤ 2*(avg * ∑ k, (2*(∑ t ∈ J, p t * ‖rest k t‖^2) +
    (2*rev k/(Real.exp 1*β))*lam*Real.exp (-β*lam/4))) at kms
  have bound (k t) : ‖rest k t‖^2 ≤ 4*D k t := by
    have eq : rest k t = (anchor k t+cut k t)+(gate k t+X t k e) := by
      dsimp only [rest,cut,shellCubeCutoffMode,f,orbitals,g,lam]
      abel
    rw [eq]
    exact ShellAnchorData.norm_four_sq _ _ _ _
  have each (k) : (2*(∑ t ∈ J, p t * ‖rest k t‖^2) +
      (2*rev k/(Real.exp 1*β))*lam*Real.exp (-β*lam/4)) ≤
      8*(∑ t ∈ J, p t * D k t) + H*rev k := by
    have s := Finset.sum_le_sum (s := J) fun t _ => mul_le_mul_of_nonneg_left (bound k t) (B.weight_nonneg t)
    change (∑ t ∈ J, p t * ‖rest k t‖^2) ≤ ∑ t ∈ J, p t * (4*D k t) at s
    simp_rw [mul_left_comm (p _) 4] at s
    rw [← Finset.mul_sum] at s
    dsimp only [H]
    linarith only [s, show (2*rev k/(Real.exp 1*β))*lam*Real.exp (-β*lam/4) =
      (2/(Real.exp 1*β)*lam*Real.exp (-β*lam/4))*rev k by ring]
  refine kms.trans (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => each k) (by dsimp [avg]; positivity)) (by norm_num)) ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change 2*(avg*(8*_+H*_)) ≤ 16*(avg*_)+2*(H*(avg*_))
  apply le_of_eq
  ring

/-- The four error terms are summable over the Fourier modes and spins. -/
theorem shellCubeResidualWork_sum (B : GibbsCell M β l hl) (hN : 1 ≤ N)
    (χ P : WeightedDerivatives.Profile S) (j t : ℕ) (g : Fin 2 → Lp ℂ 2 (spaceSpinMeasure S))
    (hg : ∀ s, sectorMemH2 S (oneElectron S (g s))) (unit : ∀ s, ‖g s‖ = 1)
    (X : OrbitalIndex → FermionSpace S N) (sX : Summable (fun e => ‖X e‖^2)) :
    let v := countShell S N χ.val j (B.fermionKet t)
    let f (e : OrbitalIndex) := cutoffPlaneWave S P.val e.1 e.2
    Summable (shellCubeResidualWork B χ P j t g hg X) ∧
      ∑' e, shellCubeResidualWork B χ P j t g hg X e =
        (∑' e, ‖taggedReplacement S (f e) (kineticOrbital S (g e.1) (hg e.1)) N v‖^2) +
        (∑' e, ‖shellCubeCutoffMode P g v e‖^2) +
        (∑' e, ‖taggedReplacement S (f e) (g e.1) N (shellCountCutoffKineticKet χ j (B.fermionKet t) (B.graph t))‖^2) +
        ∑' e, ‖X e‖^2 := by
  intro v f
  let d (s) := kineticOrbital S (g s) (hg s)
  have sa := (kinetic_modes hN P.val d (D := ∑ s, ‖d s‖^2)
    (fun s => Finset.single_le_sum (fun i _ => sq_nonneg ‖d i‖) (Finset.mem_univ s)) v).1
  have hv := (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) (B.fermionKet t) (B.graph t)).choose
  have sb : Summable (fun e => ‖shellCubeCutoffMode P g v e‖^2) := (cutoff_commutator_modes hN P g unit v hv).1
  have sc := (kinetic_modes hN P.val g (D := 1) (fun s => by rw [unit]; norm_num)
    (shellCountCutoffKineticKet χ j (B.fermionKet t) (B.graph t))).1
  exact ⟨((sa.add sb).add sc).add sX,by
    unfold shellCubeResidualWork
    rw [((sa.add sb).add sc).tsum_add sX,(sa.add sb).tsum_add sc,sa.tsum_add sb]⟩

private theorem cube_trace_swap {ι κ : Type*} (T : Finset ι) (L : Finset κ)
    (p : ι → ℝ) (w : ℝ) (f : ι → κ → ℝ) :
    (∑ t ∈ T, p t * (w * ∑ c ∈ L, f t c)) = w * ∑ c ∈ L, ∑ t ∈ T, p t * f t c := by
  simp only [Finset.mul_sum,mul_left_comm (p _) w,Finset.sum_comm (s := T) (t := L)]

private theorem cube_trace_hasSum {ι κ E : Type*} (T : Finset ι) (L : Finset κ)
    (p : ι → ℝ) (w : ℝ) (f : ι → κ → E → ℝ) (s : ∀ t ∈ T, ∀ c ∈ L, Summable (f t c)) :
    HasSum (fun e => w * ∑ c ∈ L, ∑ t ∈ T, p t*f t c e)
      (∑ t ∈ T, p t*(w * ∑ c ∈ L, ∑' e, f t c e)) := by
  rw [cube_trace_swap]
  exact (hasSum_sum fun c hc => hasSum_sum fun t ht => ((s t ht c hc).hasSum.mul_left (p t))).mul_left w

private theorem cube_orbital_sum_swap {ι κ : Type*} [Fintype κ] (T : Finset ι)
    (p : ι → ℝ) (a : ℝ) (f : ι → κ → ℝ) :
    (∑ t ∈ T, p t*(a*∑ k, f t k)) = a*∑ k, ∑ t ∈ T, p t*f t k := cube_trace_swap T Finset.univ p a f

/-- The inequality summed over all Fourier modes and the cubes of one shell. The low frequencies
are estimated directly. -/
theorem weighted_shell_spectral_transfer (B : StateMixture M β l hl) (balance : B.DetailedBalance) (hN : 2 ≤ N) (y : Phys)
    {a R h₀ A : ℝ} (ha : 0 < a) (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a)
    (fit : 2*a < greenInjectivityRadius S) {m : ℕ} (Q : WeightedShellBanks S y R h₀ A m)
    (j : ℕ) (J : Finset ℕ) (P : FourierMode → WeightedDerivatives.Profile S)
    (pv : ∀ c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m), (P c).val =
      shellCubeCutoff S (toCell (toCoord S y)) (weightedShellSpacing h₀ (weightedShellCap j) m) c)
    (X : ℕ → FourierMode → Fin (8*2^j) → OrbitalIndex → FermionSpace S N)
    (sX : ∀ t c k, Summable (fun e => ‖X t c k e‖^2))
    (col : ∀ t ∈ J, ∀ c ∈ labels R (weightedShellSpacing h₀ (weightedShellCap j) m), ∀ k e i,
      inner ℂ (B.fermionKet i) (X t c k e) =
      replacementKernel S (cutoffPlaneWave S (P c).val e.1 e.2) ((Q.cube j c e.1).g k)
        (coulomb M l hl B.green) (B.fermionKet i) (countShell S N (countProfile_cartesian S y ha).val j (B.fermionKet t)))
    (heat : Summable (B.weightedReverseMode y ha Q j)) :
    let χ := countProfile_cartesian S y ha
    let K := weightedShellCap j
    let L := labels R (weightedShellSpacing h₀ K m)
    let v t := countShell S N χ.val j (B.fermionKet t)
    let g c k s := (Q.cube j c s).g k
    let p := B.weight
    (∑ t ∈ J, p t*(K^m * ∑ c ∈ L, ∑' e : OrbitalIndex, (Lattice.kin S 0 e.2)^2 *
      annihilatorSquare S (cutoffPlaneWave S (P c).val e.1 e.2) (v t).val)) ≤
    (∑ t ∈ J, p t*(K^m * ∑ c ∈ L, shellLowFourierWork S (P c).val K (v t))) +
    16 * (∑ t ∈ J, p t*(K^m * ∑ c ∈ L, (((8*2^j:ℕ):ℝ))⁻¹ * ∑ k, ∑' e,
      shellCubeResidualWork B.toGibbsCell χ (P c) j t (g c k) (fun s => (Q.cube j c s).domain k) (X t c k) e)) +
    2 * ∑' e, B.weightedReverseMode y ha Q j e := by
  classical
  intro χ K L v g p
  let lam (e : OrbitalIndex) := Lattice.kin S 0 e.2
  let occ t c (e : OrbitalIndex) := annihilatorSquare S (cutoffPlaneWave S (P c).val e.1 e.2) (v t).val
  let mass t c e := (lam e)^2 * occ t c e
  let low t c e := if lam e ≤ K then mass t c e else 0
  let D t c k := shellCubeResidualWork B.toGibbsCell χ (P c) j t (g c k) (fun s => (Q.cube j c s).domain k) (X t c k)
  let a0 := (((8*2^j:ℕ):ℝ))⁻¹
  let err t c (e : OrbitalIndex) := a0 * ∑ k, D t c k e
  let heatMode := B.weightedReverseMode y ha Q j
  have pn (t) : 0 ≤ p t := (B.weight_nonneg t)
  have kw : 0 ≤ K^m := pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _
  have d0 (t c k e) : 0 ≤ D t c k e := by dsimp only [D,shellCubeResidualWork]; positivity
  have err0 (t c e) : 0 ≤ err t c e := mul_nonneg (by dsimp [a0]; positivity)
    (Finset.sum_nonneg fun k _ => d0 t c k e)
  have hn : 1 ≤ N := by omega
  have sm (t c) : Summable (mass t c) := (localized_hessian_le_occupations S hn (P c) (v t).val
    (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) (B.fermionKet t) (B.graph t)).choose).1
  have sl (t c) : Summable (low t c) := by
    let U : Set OrbitalIndex := {e | lam e ≤ K}
    exact (summable_subtype_iff_indicator (s := U) (f := mass t c)).mp ((sm t c).subtype (· ∈ U))
  have sd (t c k) : Summable (D t c k) := (shellCubeResidualWork_sum B.toGibbsCell hn χ (P c) j t (g c k)
    (fun s => (Q.cube j c s).domain k) (fun s => (Q.cube j c s).unit k) _ (sX t c k)).1
  have se (t c) : Summable (err t c) := (summable_sum fun k _ => sd t c k).mul_left a0
  have ee (t c) : (∑' e, err t c e) = a0 * ∑ k, ∑' e, D t c k e := by
    simp only [err,tsum_mul_left,Summable.tsum_finsetSum (fun k _ => sd t c k)]
  have main (e : OrbitalIndex) :
      K^m*(∑ c ∈ L, ∑ t ∈ J, p t*mass t c e) ≤
      K^m*(∑ c ∈ L, ∑ t ∈ J, p t*low t c e) +
      16*(K^m*(∑ c ∈ L, ∑ t ∈ J, p t*err t c e)) + 2*heatMode e := by
    by_cases hi : K < lam e
    · let H := 2/(Real.exp 1*β)*lam e*Real.exp (-β*lam e/4)
      let rev c k := ∑' t, p t * ‖(truncatedReplacement S N
        (cutoffPlaneWave S (shellCubeCutoff S (toCell (toCoord S y)) (weightedShellSpacing h₀ K m) c) e.1 e.2)
        (g c k e.1) χ.val ⟨shellCutoff j,(shellCutoff_smooth j).continuous⟩).adjoint (B.ψ t)‖^2
      have each (c) (hc : c ∈ L) :
          (∑ t ∈ J, p t*mass t c e) ≤ 16*(∑ t ∈ J, p t*err t c e) + 2*(H*(a0*∑ k, rev c k)) := by
        have kms := weighted_cube_kms_mode B balance hN y ha hh₀ cover fit Q j hc (P c) J e hi
          (fun t k => X t c k) (fun t ht k i => col t ht c hc k e i)
        dsimp only at kms
        have eqm : (∑ t ∈ J, p t*mass t c e) = (lam e)^2 * ∑ t ∈ J, p t * occ t c e := by
          simp only [mass,Finset.mul_sum,mul_left_comm (p _) ((lam e)^2)]
        rw [eqm,show (∑ t ∈ J, p t*err t c e) = a0 * ∑ k, ∑ t ∈ J, p t*D t c k e from
          cube_orbital_sum_swap J p a0 (fun t k => D t c k e)]
        convert kms using 1
        dsimp only [rev,H,p,g,χ,K,D,a0,lam]
        rw [pv c hc]
      have hc := mul_le_mul_of_nonneg_left (Finset.sum_le_sum each) kw
      simp only [low,ite_eq_right (not_le.mpr hi),mul_zero,Finset.sum_const_zero,zero_add]
      have ev : heatMode e = H*(K^m*∑ c ∈ L, a0*∑ k, rev c k) := ite_eq_left hi
      rw [ev]
      rw [Finset.sum_add_distrib,← Finset.mul_sum] at hc
      simpa only [← Finset.mul_sum,mul_add,mul_left_comm (K^m) 16,mul_left_comm (K^m) 2,
        mul_left_comm (K^m) H] using hc
    · have rev0 : heatMode e = 0 := by simp only [heatMode,StateMixture.weightedReverseMode]; exact ite_eq_right hi
      have pos := mul_nonneg kw (Finset.sum_nonneg (s := L) fun c _ =>
        Finset.sum_nonneg (s := J) fun t _ => mul_nonneg (pn t) (err0 t c e))
      simp only [low,ite_eq_left (not_lt.mp hi),rev0,mul_zero,add_zero]
      linarith
  have allH := cube_trace_hasSum J L p (K^m) mass (fun t _ c _ => sm t c)
  have lowH := cube_trace_hasSum J L p (K^m) low (fun t _ c _ => sl t c)
  have errH := cube_trace_hasSum J L p (K^m) err (fun t _ c _ => se t c)
  have out := hasSum_le main allH ((lowH.add (errH.mul_left 16)).add (heat.hasSum.mul_left 2))
  simpa only [ee,low,shellLowFourierWork,mass,lam,occ,a0,D] using out

end ThermalCrystals.Interacting
