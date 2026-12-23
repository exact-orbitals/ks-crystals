module

public import ThermalCrystals.WeightedShellSpectralTransfer
public import ThermalCrystals.NewtonShellLaw

/-!
# The weighted bound of the second derivatives

On each shell of the electron count the second derivatives near a point are bounded by the terms
for low momenta, for the orbitals that replace an electron, for the cutoffs and for the Coulomb
interaction. Each is bounded by the kinetic energy and moments of the electron count in a larger
ball. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

theorem sum_shell_trace (F T : Finset ℕ) (p : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ j ∈ F, ∑ t ∈ T, p t*f j t) = ∑ t ∈ T, p t*∑ j ∈ F, f j t := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The estimate on one shell, summed over finitely many levels. -/
private theorem shell_term_bounds {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : StateMixture M β l hl) (balance : B.DetailedBalance) (y : Phys) {R b A : ℝ} (hb : 0 < b) (cover : 3*(R+5*(1:ℝ)) ≤ b)
    (fb : 2*b < greenInjectivityRadius (Λ.supercell l hl)) (hN : 2 ≤ M.q*l^3)
    {m : ℕ} (Q : WeightedShellBanks (Λ.supercell l hl) y R 1 A m)
    (X : (j t : ℕ) → FourierMode → Fin (8*2^j) → OrbitalIndex → FermionSpace (Λ.supercell l hl) (M.q*l^3))
    (T : Finset ℕ) (j : ℕ) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let K := weightedShellCap
    let h j := weightedShellSpacing 1 (K j) m
    let L j := labels R (h j)
    let hs j := weightedShellSpacing_bounds (weightedShellCap_one_le j) one_pos m
    let χ := countProfile_cartesian S y hb
    let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
    let P j c := shellCubeProfile S y (hs j).1 c
    let p := B.weight
    let v j t := countShell S N χ.val j (B.fermionKet t)
    let f j c (e : OrbitalIndex) := cutoffPlaneWave S (θ j c) e.1 e.2
    let avg j := (((8*2^j:ℕ):ℝ))⁻¹
    let orbitalSum j (z : FourierMode → Fin (8*2^j) → ℝ) := (K j)^m * ∑ c ∈ L j, avg j * ∑ i, z c i
    let Hs j t := (K j)^m * ∑ c ∈ L j, ∑' e : OrbitalIndex, (S.kin 0 e.2)^2 * annihilatorSquare S (f j c e) (v j t).val
    let Lo j t := (K j)^m * ∑ c ∈ L j, shellLowFourierWork S (θ j c) (K j) (v j t)
    let Aw j t := Q.kineticWork j (v j t)
    let Cw j t := orbitalSum j fun c i => ∑' e, ‖shellCubeCutoffMode (P j c) (fun s => (Q.cube j c s).g i) (v j t) e‖^2
    let Gw j t := orbitalSum j fun c i => ∑' e : OrbitalIndex, ‖taggedReplacement S (f j c e)
      ((Q.cube j c e.1).g i) N (shellCountCutoffKineticKet χ j (B.fermionKet t) (B.graph t))‖^2
    let Xw j t := orbitalSum j fun c i => ∑' e, ‖X j t c i e‖^2
    let rev j := ∑' e, B.weightedReverseMode y hb Q j e
    (∀ c ∈ L j, (P j c).val = θ j c) →
    (∀ t ∈ T, ∀ c ∈ L j, ∀ i e z, inner ℂ z (X j t c i e) =
      replacementKernel S (f j c e) ((Q.cube j c e.1).g i) (coulomb M l hl B.green) z (v j t)) →
    (∀ t c i, Summable (fun e => ‖X j t c i e‖^2)) →
    Summable (B.weightedReverseMode y hb Q j) →
    (∑ t ∈ T, p t*Hs j t) ≤ (∑ t ∈ T, p t*Lo j t) +
        16*(∑ t ∈ T, p t*(Aw j t+Cw j t+Gw j t+Xw j t)) + 2*rev j := by
  intro S N K h L hs χ θ P p v f avg orbitalSum Hs Lo Aw Cw Gw Xw rev pv rep sX sr
  have hn : 1 ≤ N := by omega
  let g c i s := (Q.cube j c s).g i
  let D t c i := shellCubeResidualWork B.toGibbsCell χ (P j c) j t (g c i) (fun s => (Q.cube j c s).domain i) (X j t c i)
  have raw := weighted_shell_spectral_transfer B balance hN y hb one_pos cover fb Q j T (P j) pv (X j)
    sX (fun t ht c hc i e n => by rw [pv c hc]; exact rep t ht c hc i e (B.fermionKet n)) sr
  have four (t) : orbitalSum j (fun c i => ∑' e, D t c i e) = Aw j t+Cw j t+Gw j t+Xw j t := by
    let a₁ c (i : Fin (8*2^j)) := ∑' e : OrbitalIndex, ‖taggedReplacement S (f j c e)
      (kineticOrbital S (g c i e.1) ((Q.cube j c e.1).domain i)) N (v j t)‖^2
    let a₂ c (i : Fin (8*2^j)) := ∑' e, ‖shellCubeCutoffMode (P j c) (g c i) (v j t) e‖^2
    let a₃ c (i : Fin (8*2^j)) := ∑' e : OrbitalIndex, ‖taggedReplacement S (f j c e) (g c i e.1) N
      (shellCountCutoffKineticKet χ j (B.fermionKet t) (B.graph t))‖^2
    have part (c) (hc : c ∈ L j) (i) : (∑' e, D t c i e) = a₁ c i+a₂ c i+a₃ c i+∑' e, ‖X j t c i e‖^2 := by
      have e := (shellCubeResidualWork_sum B.toGibbsCell hn χ (P j c) j t (g c i) (fun s => (Q.cube j c s).domain i)
        (fun s => (Q.cube j c s).unit i) _ (sX t c i)).2
      dsimp only at e
      convert e using 1
      dsimp only [a₁,a₂,a₃,f,v,g]
      rw [pv c hc]
    calc
      _ = orbitalSum j (fun c i => a₁ c i+a₂ c i+a₃ c i+∑' e, ‖X j t c i e‖^2) := by
        apply congrArg ((K j)^m * ·)
        exact Finset.sum_congr rfl fun c hc => congrArg (avg j * ·) (Finset.sum_congr rfl fun i _ => part c hc i)
      _ = _ := by
        have anc : orbitalSum j a₁ = Aw j t := by
          dsimp only [orbitalSum]; rw [Finset.mul_sum]; rfl
        rw [← anc]
        simp only [orbitalSum,Cw,Gw,Xw,a₂,a₃,Finset.sum_add_distrib,mul_add,g]
  let massP t := (K j)^m * (∑ c ∈ L j, ∑' e : OrbitalIndex, (S.kin 0 e.2)^2 *
      annihilatorSquare S (cutoffPlaneWave S (P j c).val e.1 e.2) (v j t).val)
  have mass : massP = Hs j := by
    funext t
    apply congrArg ((K j)^m * ·)
    exact Finset.sum_congr rfl fun c hc => by rw [pv c hc]
  let lowP t := (K j)^m * (∑ c ∈ L j, shellLowFourierWork S (P j c).val (K j) (v j t))
  have low : lowP = Lo j := by
    funext t
    apply congrArg ((K j)^m * ·)
    exact Finset.sum_congr rfl fun c hc => by rw [pv c hc]
  let ds t := orbitalSum j (fun c i => ∑' e, D t c i e)
  have eqd : ds = fun t => Aw j t+Cw j t+Gw j t+Xw j t := funext four
  change (∑ t ∈ T, p t*massP t) ≤ (∑ t ∈ T, p t*lowP t) + 16*(∑ t ∈ T, p t*ds t) + 2*rev j at raw
  rwa [mass,low,eqd] at raw

/-- The bound of the second derivatives with the count weight of every exponent `m`, for every
family of states with detailed balance. -/
theorem weightedShellTransfer_of_balance {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (hβ : 0 < β)
    {𝒮 : StateFamily M β} (balance : ∀ l (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, B.DetailedBalance) (m : ℕ) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) :
    WeightedShellTransfer 𝒮 m η := by
  let k := weightedShellDegree m
  refine ⟨k,?_⟩
  intro a r ha hr
  -- The cubes cover the support of the cutoff. Their side depends on the shell.
  let R := 2*a
  let b := 3*(R+5)+2*r+2*|ρ|+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have cover : 3*(R+5*(1:ℝ)) < b := by dsimp [b]; linarith [abs_nonneg ρ]
  have cover' : 3*(R+3*(1:ℝ)) ≤ b := by linarith
  have rb : 2*r ≤ b := by dsimp [b]; linarith [abs_nonneg ρ]
  have ρb : 2*ρ ≤ b := by dsimp [b]; linarith [le_abs_self ρ]
  obtain ⟨A,hA,banks⟩ := weighted_shell_banks_exist hR (h₀ := 1) one_pos
  obtain ⟨H,hH,heat⟩ := weighted_high_reverse_heat Λ hβ hR one_pos hb cover.le m
  obtain ⟨C₁,C₂,c₁,c₂,cut⟩ := weighted_cutoff_kinetic Λ hR one_pos hb cover m
  obtain ⟨G₁,G₂,g₁,g₂,gate⟩ := weighted_countCutoff_kinetic Λ one_pos hb cover' m
  obtain ⟨d₀,U,V,hd₀,hU,hV,columns⟩ := weighted_coulomb_columns Λ M η hη
    ρb hb hR hA one_pos cover.le m
  -- The outer radius contains the supports of the Coulomb and kinetic cutoffs.
  let d := max d₀ (4*b)
  have hd : 0 < d := hd₀.trans_le (le_max_left ..)
  have bd : 4*b ≤ d := le_max_right ..
  let L₀ : ℝ := 125*(5*8^(m+2))
  let A₀ : ℝ := A*(5*8^k)
  let C := L₀+16*(A₀+(C₁+C₂)+(G₁+G₂)+V)
  have lpos : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have apos : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨d,hd,12*(16*U+2*H),12*C,by positivity,?_⟩
  obtain ⟨_,_,geometry⟩ := shell_cube_cutoff_geometry
  filter_upwards [weighted_hessian_fourier Λ ha (R := R) le_rfl one_pos hb cover rb m,
    eventually_shell_cube_chart Λ hR one_pos,cut,gate,columns d hd (le_max_left ..),
    eventually_fit Λ (ρ := 2 * d),eventually_ge_atTop 2] with l read chart cut0 gate0 col fit large
  intro hl B hB y J
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let T := Finset.range J
  let F := Finset.range (2*N+2)
  let K := weightedShellCap
  let h j := weightedShellSpacing 1 (K j) m
  let L j := labels R (h j)
  have hs (j) := weightedShellSpacing_bounds (weightedShellCap_one_le j) one_pos m
  let χ := countProfile_cartesian S y hb
  let ζ := (countProfile_cartesian S y hd).val
  let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
  let P j c := shellCubeProfile S y (hs j).1 c
  let p := B.weight
  let v j t := countShell S N χ.val j (B.fermionKet t)
  have fd : 2*d < greenInjectivityRadius S := fit hl
  have fb : 2*b < greenInjectivityRadius S := by linarith
  have f4 : 4*(1:ℝ) < greenInjectivityRadius S := by linarith
  have hn := particles_pos M hl
  have hN : 2 ≤ N := by
    have q := M.q_pos
    have hl8 : 8 ≤ l^3 := Nat.pow_le_pow_left large 3
    dsimp only [N]; nlinarith
  obtain ⟨Q⟩ := banks S y m f4
  obtain ⟨X,rep,sX,xbound⟩ := col hl β B y Q
  have pv (j c) (hc : c ∈ L j) : (P j c).val = θ j c :=
    (geometry S y R 1 b (h j) (hs j).1 hb c hc (hs j).2 cover
      (by have := (hs j).2; change 4*h j < _; change h j ≤ 1 at this; linarith)
      fb (chart hl y (h j) (hs j).1 (hs j).2 c hc)).1
  let f j c (e : OrbitalIndex) := cutoffPlaneWave S (θ j c) e.1 e.2
  let avg j := (((8*2^j:ℕ):ℝ))⁻¹
  let orbitalSum j (z : FourierMode → Fin (8*2^j) → ℝ) := (K j)^m * ∑ c ∈ L j, avg j * ∑ i, z c i
  let Hs j t := (K j)^m * ∑ c ∈ L j, ∑' e : OrbitalIndex, (S.kin 0 e.2)^2 * annihilatorSquare S (f j c e) (v j t).val
  let Lo j t := (K j)^m * ∑ c ∈ L j, shellLowFourierWork S (θ j c) (K j) (v j t)
  let Aw j t := Q.kineticWork j (v j t)
  let Cw j t := orbitalSum j fun c i => ∑' e, ‖shellCubeCutoffMode (P j c) (fun s => (Q.cube j c s).g i) (v j t) e‖^2
  let Gw j t := orbitalSum j fun c i => ∑' e : OrbitalIndex, ‖taggedReplacement S (f j c e)
    ((Q.cube j c e.1).g i) N (shellCountCutoffKineticKet χ j (B.fermionKet t) (B.graph t))‖^2
  let Xw j t := orbitalSum j fun c i => ∑' e, ‖X j t c i e‖^2
  let tr (Z : ℕ → ℕ → ℝ) := ∑ t ∈ T, p t*∑ j ∈ F, Z j t
  let rev j := ∑' e, B.weightedReverseMode y hb Q j e
  obtain ⟨sr,br⟩ := heat M l hl B y F Q fb
  have pn (t) : 0 ≤ p t := B.weight_nonneg _
  have readout : (∑ t ∈ T, p t * weightedTagHess S (countProfile_cartesian S y ha).val (countWindow S y r) m (B.ψ t)) ≤
      12 * tr Hs := by
    have bound := Finset.sum_le_sum (s := T) fun t _ => mul_le_mul_of_nonneg_left (read hl y hn (B.fermionKet t) (B.graph t)) (pn t)
    change _ ≤ ∑ t ∈ T, p t*(12*∑ j ∈ F, Hs j t) at bound
    change (∑ t ∈ T, p t*weightedTagHess S (countProfile_cartesian S y ha).val (countWindow S y r) m (B.ψ t)) ≤ _ at bound
    simpa only [tr,Finset.mul_sum,mul_left_comm (p _) 12] using bound
  have shell (j) : (∑ t ∈ T, p t*Hs j t) ≤ (∑ t ∈ T, p t*Lo j t) +
      16*(∑ t ∈ T, p t*(Aw j t+Cw j t+Gw j t+Xw j t)) + 2*rev j := by
    -- Levels of weight zero do not contribute.
    have positive (z : ℕ → ℝ) : (∑ t ∈ T with p t ≠ 0, p t*z t) = ∑ t ∈ T, p t*z t :=
      Finset.sum_filter_of_ne fun _ _ h => left_ne_zero_of_mul h
    have z := shell_term_bounds B (balance l hl B hB) y hb cover.le fb hN Q X
      (T.filter (p · ≠ 0)) j (pv j) (fun t ht => rep j t (Finset.mem_filter.mp ht).2) (sX j) (sr j)
    rwa [positive (Hs j),positive (Lo j),positive fun t => Aw j t+Cw j t+Gw j t+Xw j t] at z
  have total : tr Hs ≤ tr Lo+16*(tr Aw+tr Cw+tr Gw+tr Xw)+2*(∑ j ∈ F, rev j) := by
    have z := Finset.sum_le_sum (s := F) fun j _ => shell j
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at z
    rw [sum_shell_trace,sum_shell_trace,sum_shell_trace] at z
    simpa only [tr,Finset.sum_add_distrib,mul_add] using z
  -- Every kinetic and count term is compared with the same eigenfunction in the sum over the levels.
  let Z t := WeightedDerivatives.weightedKinetic S ζ ζ k (B.ψ t) +
    WeightedDerivatives.moment S (countWindow S y d) (2*(k+2)+1) (B.ψ t)
  let G := ∑ t ∈ T, p t*Z t
  let E := (∫⁻ x, ENNReal.ofReal (fieldEnergy (closedBall 0 d) (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw).toReal
  have e0 : 0 ≤ E := ENNReal.toReal_nonneg
  have z0 (x) := profile_nonneg S y hd fd x
  have deg : 4*m+9 ≤ k := le_max_left ..
  have moment (t n) (le : n ≤ 2*(k+2)+1) : WeightedDerivatives.moment S (countWindow S y b) n (B.ψ t) ≤ Z t :=
    (shell_moment_mono (countWindow_mono S y (by linarith : b ≤ d)) (measurableSet_radialCoreBall _ _ _) le _).trans
      (le_add_of_nonneg_left (weightedKinetic_nonneg _ _ _ z0 z0 _))
  have kinetic (t) {b' : ℝ} (hb' : 0 < b') (le : 2*b' ≤ d) {n : ℕ} (nk : n ≤ k) :
      WeightedDerivatives.weightedKinetic S (countProfile_cartesian S y hb').val (countProfile_cartesian S y hb').val n (B.ψ t) ≤ Z t :=
    (shell_kinetic_mono (B.ψ t) (profile_nonneg S y hb' (by linarith))
      (profile_le_larger S y hb' hd le fd) nk).trans (le_add_of_nonneg_right (moment_nonneg _ _ _))
  have pay {u : ℕ → ℝ} {s : ℝ} (each : ∀ t ∈ T, u t ≤ s*Z t) : (∑ t ∈ T, p t*u t) ≤ s*G := by
    have out := Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (each t ht) (pn t)
    simpa only [G,Finset.mul_sum,mul_left_comm (p _) s] using out
  have Lbound : tr Lo ≤ L₀*G := by
    refine pay fun t _ => ?_
    exact (weighted_shell_low_modes S y one_pos hb cover' fb hn m F (B.fermionKet t)).trans
      (mul_le_mul_of_nonneg_left (moment t (m+3) (by omega)) lpos)
  have Abound : tr Aw ≤ A₀*G := by
    refine (weighted_anchor_kinetic B y one_pos hA hb cover' fb m J F Q).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (moment t (k+1) (by omega)) (pn t)) apos
  have Cbound : tr Cw ≤ (C₁+C₂)*G := by
    refine (cut0 hl y M β B Q F J).trans (pay fun t _ => ?_)
    calc _ ≤ C₁*Z t+C₂*Z t := add_le_add
            (mul_le_mul_of_nonneg_left (moment t (k+1) (by omega)) c₁)
            (mul_le_mul_of_nonneg_left (kinetic t hb (by linarith) le_rfl) c₂)
      _ = _ := (add_mul _ _ _).symm
  have Gbound : tr Gw ≤ (G₁+G₂)*G := by
    refine (gate0 hl y M β B Q F J).trans (pay fun t _ => ?_)
    calc _ ≤ G₁*Z t+G₂*Z t := add_le_add
            (mul_le_mul_of_nonneg_left (moment t (m+3) (by omega)) g₁)
            (mul_le_mul_of_nonneg_left (kinetic t (mul_pos two_pos hb) (by linarith) (by omega : m ≤ k)) g₂)
      _ = _ := (add_mul _ _ _).symm
  have Xbound : tr Xw ≤ U+V*(G+E) := xbound F J
  have GE : G ≤ G+E := le_add_of_nonneg_right e0
  have terms := add_le_add (add_le_add (add_le_add (Abound.trans (mul_le_mul_of_nonneg_left GE apos))
    (Cbound.trans (mul_le_mul_of_nonneg_left GE (add_nonneg c₁ c₂))))
    (Gbound.trans (mul_le_mul_of_nonneg_left GE (add_nonneg g₁ g₂)))) Xbound
  have sums := add_le_add (add_le_add (Lbound.trans (mul_le_mul_of_nonneg_left GE lpos))
    (mul_le_mul_of_nonneg_left terms (by norm_num : (0:ℝ) ≤ 16)))
    (mul_le_mul_of_nonneg_left br (by norm_num : (0:ℝ) ≤ 2))
  refine readout.trans ((mul_le_mul_of_nonneg_left (total.trans sums) (by norm_num)).trans_eq ?_)
  change 12*(L₀*(G+E)+16*(A₀*(G+E)+(C₁+C₂)*(G+E)+(G₁+G₂)*(G+E)+(U+V*(G+E)))+2*H) =
    12*(16*U+2*H)+(12*C)*(G+E)
  dsimp only [C]
  ring

end ThermalCrystals.Interacting
