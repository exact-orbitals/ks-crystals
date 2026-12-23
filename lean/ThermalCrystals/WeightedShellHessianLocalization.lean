module

public import ThermalCrystals.WeightedShellCoulombColumns
public import ThermalCrystals.WeightedTaggedHessianBound
public import ThermalCrystals.L2Norm

/-!
# The second derivatives in terms of the cubes and shells

By antisymmetry one electron suffices. At every point near `y` the cutoff of some cube equals one
in a neighbourhood, so the second derivative of the state is that of the state multiplied by this
cutoff. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-- A cutoff that equals one near a point has vanishing derivatives there. -/
private theorem profile_plateau_jets {S : Lattice} (P : WeightedDerivatives.Profile S) (p : Cell) (v : Phys)
    (flat : ∀ᶠ w in 𝓝 v, P.val (p+greenProjection S w) = 1) (d : Fin 3) :
    let x := p+greenProjection S v
    P.val x = 1 ∧ P.d d x = 0 ∧ P.dd d x = 0 := by
  intro x
  let axis : Phys := EuclideanSpace.single d 1
  let line := fun t : ℝ => greenProjection S (t • axis)+x
  have h0 := greenProjection_zero S
  have at0 : line 0 = x := by simp [line,h0]
  have tend : Tendsto (fun t : ℝ => t • axis+v) (𝓝 0) (𝓝 v) := by
    have cl : Continuous (fun t : ℝ => t • axis+v) := by fun_prop
    simpa only [zero_smul,zero_add] using cl.tendsto 0
  have f : (fun t => P.val (line t)) =ᶠ[𝓝 (0:ℝ)] fun _ => 1 := by
    filter_upwards [tend.eventually flat] with t ht
    simpa only [Function.comp_apply,greenProjection_add,line,x,add_left_comm,add_comm,add_assoc] using ht
  have gd (t : ℝ) : deriv (fun t => P.val (line t)) t = P.d d (line t) := (P.deriv d x t).deriv
  have f' : (fun t => P.d d (line t)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [f.deriv] with t ht
    simpa only [gd,deriv_const] using ht
  exact ⟨by simpa only [at0] using f.eq_of_nhds,by simpa only [at0] using f'.eq_of_nhds,by
    have eq := (P.deriv₂ d x 0).deriv
    change deriv (fun t => P.d d (line t)) 0 = P.dd d (line 0) at eq
    rw [f'.deriv_eq,deriv_const,at0] at eq
    exact eq.symm⟩

/-- On a sufficiently large supercell every point near `y` has a cube whose cutoff equals one
there and has vanishing derivatives. -/
theorem weighted_cube_core_jets (Λ : Lattice) {a R h₀ b : ℝ} (ha : 0 < a)
    (aR : 2*a ≤ R) (hh₀ : 0 < h₀) (hb : 0 < b) (cover : 3*(R+5*h₀) < b) :
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys) (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      ∀ x ∈ countWindow (Λ.supercell l hl) y a,
      ∃ c ∈ labels R h, let P := shellCubeProfile (Λ.supercell l hl) y hh c
        P.val x = 1 ∧ ∀ d, P.d d x = 0 ∧ P.dd d x = 0 := by
  have hR : 0 ≤ R := by linarith
  obtain ⟨D,_,bounds⟩ := primitive_chart_radius Λ hR
  obtain ⟨L,hL⟩ := exists_nat_gt (16*D)
  obtain ⟨_,_,P⟩ := shell_cube_cutoff_geometry
  filter_upwards [eventually_ge_atTop L,eventually_shell_cube_chart Λ hR hh₀,eventually_fit Λ (ρ := 2 * b)]
    with l big chart fits
  intro hl y h hh small x hx
  let S := Λ.supercell l hl
  obtain ⟨w,hw,rfl⟩ := hx
  let v := w-y
  have nv : ‖v‖ ≤ 2*a := by simpa only [mem_closedBall,dist_eq_norm,v] using hw
  have axis (d) : |v d| ≤ R := (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v d : |v d| ≤ ‖v‖).trans (nv.trans aR)
  have sm := fits_supercell Λ hl v D (bounds v axis) (hL.trans_le (show (L:ℝ) ≤ l by exact_mod_cast big))
  obtain ⟨c,hc,hit⟩ := core_plateau S (greenProjection S y) hh v sm axis
  have f1 : 4*h < greenInjectivityRadius S := by have := fits hl; dsimp only [S]; linarith
  have e := (P S y R h₀ b h hh hb c hc small cover f1 (fits hl) (chart hl y h hh small c hc)).1
  let A := shellCubeProfile S y hh c
  have hf : ∀ᶠ u in 𝓝 v, A.val (greenProjection S y+greenProjection S u) = 1 := by
    change ∀ᶠ u in 𝓝 v, (shellCubeProfile S y hh c).val _ = 1
    rw [e]
    exact hit
  have center : greenProjection S y+greenProjection S v = greenProjection S w := by
    rw [← greenProjection_add,show y+v=w by dsimp [v]; abel]
  have jets (d) := profile_plateau_jets A (greenProjection S y) v hf d
  simp only [center] at jets
  exact ⟨c,hc,(jets 0).1,fun d => (jets d).2⟩

/-- The weighted squared second derivatives of all electrons are `N` times those of one electron. -/
theorem weighted_hessian_tag_eq {S : Lattice} {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val)
    (θ : C(Cell,ℝ)) (U : Set Cell) (m : ℕ) (i : Fin N) :
    weightedTagHess S θ U m u.val = (N:ℝ)*∫ q, θ (q i).1*(1+electronCount U q)^m*
      ∑ d, ‖WeightedDerivatives.second S u.val i d q‖^2 ∂fermionConfigMeasure S N := by
  let mu := fermionConfigMeasure S N
  let f (v : Fin N) (q : SectorConfig N) := θ (q v).1*(1+electronCount U q)^m*
    ∑ d, ‖WeightedDerivatives.second S u.val v d q‖^2
  change (∑ v, ∫ q, f v q ∂mu) = _
  apply sum_window_perm
  intro v t
  let σ := Equiv.swap v t
  have same (d : Fin 3) : ∀ᵐ q ∂mu, WeightedDerivatives.second S u.val t d (q ∘ σ) =
      permSign σ * WeightedDerivatives.second S u.val v d q := by
    let T := fun i => WeightedDerivatives.second S u.val i d
    have e := fermionPerm_apply_ae σ (T t)
    rw [tag_jet_perm S u.prop T (fun p => (Complex.I*(S.momentum 0 p d : ℂ))*(Complex.I*(S.momentum 0 p d : ℂ)))
      (fun z s n => SmoothMultiplier.second_coefficient S u.val hu z d s n) σ t] at e
    filter_upwards [e,Lp.coeFn_smul (permSign σ) (T (σ t))] with q eq mul
    change T t (q ∘ σ) = permSign σ * T v q
    rw [← eq,mul]
    simp [σ]
  have sgn : ‖permSign σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [permSign,e]
  refine (integral_congr_ae (g := fun q => f t (q ∘ σ)) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr same] with q hq
    dsimp only [f]
    rw [electronCount_perm,show (q ∘ σ) t = q v by simp [σ]]
    simp only [hq,norm_mul,sgn,one_mul]
  · exact (perm_preserving S σ).integral_comp (kernelPerm_embedding σ) _

/-- The weighted squared second derivatives near `y` are bounded by the sum over the shells, cubes
and Fourier modes `p` of `(|p|²/2)²` times the squared norm of the state with an electron in this
mode removed. -/
theorem weighted_hessian_fourier (Λ : Lattice) {a r R h₀ b : ℝ} (ha : 0 < a)
    (aR : 2*a ≤ R) (hh₀ : 0 < h₀) (hb : 0 < b) (cover : 3*(R+5*h₀) < b)
    (rb : 2*r ≤ b) (m : ℕ) :
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (y : Phys) {N : ℕ} (_hN : 1 ≤ N) (u : FermionSpace (Λ.supercell l hl) N)
      (_hu : sectorMemH2 (Λ.supercell l hl) u.val),
      let S := Λ.supercell l hl
      let χ := countProfile_cartesian S y hb
      let h j := weightedShellSpacing h₀ (weightedShellCap j) m
      let θ j c := shellCubeCutoff S (toCell (toCoord S y)) (h j) c
      let v j := countShell S N χ.val j u
      weightedTagHess S (countProfile_cartesian S y ha).val (countWindow S y r) m u.val ≤
        12 * ∑ j ∈ Finset.range (2*N+2), (weightedShellCap j)^m * ∑ c ∈ labels R (h j),
          ∑' e : Fin 2 × (Fin 3 → ℤ), S.kin 0 e.2 ^ 2 * annihilatorSquare S (cutoffPlaneWave S (θ j c) e.1 e.2) (v j).val := by
  have hR : 0 ≤ R := by linarith
  obtain ⟨_,_,geometry⟩ := shell_cube_cutoff_geometry
  filter_upwards [weighted_cube_core_jets Λ ha aR hh₀ hb cover,eventually_fit Λ (ρ := 2 * b),
    eventually_shell_cube_chart Λ hR hh₀] with l core fits chart
  intro hl y N hN u hu S χ h θ v
  let mu := fermionConfigMeasure S N
  let i : Fin N := ⟨0,hN⟩
  let sel := (countProfile_cartesian S y ha).val
  let W := countWindow S y r
  let F := Finset.range (2*N+2)
  let L (j) := labels R (h j)
  have hs (j) := weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m
  let P (j c) := shellCubeProfile S y (hs j).1 c
  let D (j c d) := WeightedDerivatives.second S (mult S (shellCut χ (P j c) j i) u.val) i d
  let Y (j c) (q : SectorConfig N) := ∑ d, ‖D j c d q‖^2
  have hfit : 2*b < greenInjectivityRadius S := fits hl
  have geom (j c) (hc : c ∈ L j) := geometry S y R h₀ b (h j) (hs j).1 hb c hc (hs j).2 cover
    (by have := (hs j).2; dsimp only [h] at *; linarith) hfit (chart hl y (h j) (hs j).1 (hs j).2 c hc)
  have dc (j) (c : {c // c ∈ L j}) (d) := shellCut_second χ (P j c.val) j i d
    (fun x => ((geom j c.val c.property).2 d x).1) u.val hu
  have wmeas : MeasurableSet W := measurableSet_radialCoreBall _ _ _
  have it (j c) : Integrable (Y j c) mu := integrable_finsetSum _ fun d _ => (Lp.memLp (D j c d)).norm.integrable_sq
  have ic (j) : Integrable (fun q => ∑ c ∈ L j, Y j c q) mu := integrable_finsetSum _ (fun c _ => it j c)
  have ij (j) : Integrable (fun q => (weightedShellCap j)^m * ∑ c ∈ L j, Y j c q) mu := (ic j).const_mul _
  have weight_nonneg (j) : 0 ≤ (weightedShellCap j)^m := pow_nonneg (zero_le_one.trans (weightedShellCap_one_le j)) _
  have total (j) (q : SectorConfig N) : 0 ≤ ∑ c ∈ L j, Y j c q :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => sq_nonneg _
  have point : ∀ᵐ q ∂mu, sel (q i).1*(1+electronCount W q)^m*(∑ d, ‖WeightedDerivatives.second S u.val i d q‖^2) ≤
      ∑ j ∈ F, (weightedShellCap j)^m*∑ c ∈ L j, Y j c q := by
    filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun (c : {c // c ∈ L j}) =>
      ae_all_iff.mpr (dc j c)))] with q eq
    have selR := countProfile_le_window S y ha (by linarith) (q i).1
    by_cases inside : (q i).1 ∈ countWindow S y a
    · let n := ∑ z, χ.val (q z).1
      have nn : 0 ≤ n := Finset.sum_nonneg fun z _ => profile_nonneg S y hb hfit _
      have nN : n ≤ N := by
        calc _ ≤ ∑ _z : Fin N, (1:ℝ) := Finset.sum_le_sum fun z _ => profile_le_one S y hb hfit _
          _ = _ := by simp
      obtain ⟨j,hj,chosen⟩ := shell_cover nn nN
      have pad : padded j n := by
        by_contra off
        rw [shellCutoff_off off] at chosen
        norm_num at chosen
      have cnt : electronCount W q ≤ n := by
        rw [electronCount_eq_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hit : (q z).1 ∈ W
        · rw [indicator_of_mem hit,show χ.val (q z).1 = 1 from countProfile_plateau S y hb hfit _
            (countWindow_mono S y (by linarith : r ≤ b/2) hit)]
        · rw [indicator_of_notMem hit]; exact profile_nonneg S y hb hfit _
      have pk : (1+electronCount W q)^m ≤ (weightedShellCap j)^m :=
        pow_le_pow_left₀ (by linarith [(electronCount_le W q).1]) ((show 1+electronCount W q ≤ 1+n by linarith).trans pad.2) m
      obtain ⟨c,hc,one,flat⟩ := core hl y (h j) (hs j).1 (hs j).2 (q i).1 inside
      have same (d) : D j c d q = WeightedDerivatives.second S u.val i d q := by
        have e := eq j ⟨c,hc⟩ d
        have p1 : (P j c).val (q i).1 = 1 := one
        have p2 := flat d
        change (P j c).d d (q i).1 = 0 ∧ (P j c).dd d (q i).1 = 0 at p2
        change D j c d q = (shellCutoff j n : ℂ) * _ at e
        simpa only [chosen,p1,p2.1,p2.2,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,mul_zero,
          zero_add,one_mul] using e
      have le0 : sel (q i).1*(1+electronCount W q)^m ≤ (weightedShellCap j)^m :=
        (mul_le_of_le_one_left (pow_nonneg (by linarith [(electronCount_le W q).1]) _) selR.1.2).trans pk
      calc _ ≤ (weightedShellCap j)^m * Y j c q := by
             dsimp only [Y]; simp only [same]
             exact mul_le_mul_of_nonneg_right le0 (Finset.sum_nonneg fun d _ => sq_nonneg _)
           _ ≤ (weightedShellCap j)^m*∑ c ∈ L j, Y j c q := mul_le_mul_of_nonneg_left
             (Finset.single_le_sum (f := fun c => Y j c q) (fun c _ => Finset.sum_nonneg fun d _ => sq_nonneg _) hc) (weight_nonneg j)
           _ ≤ _ := Finset.single_le_sum (f := fun j => (weightedShellCap j)^m*∑ c ∈ L j, Y j c q)
             (fun j _ => mul_nonneg (weight_nonneg j) (total j q)) hj
    · have off : sel (q i).1 = 0 := le_antisymm (selR.2.trans_eq (indicator_of_notMem inside _)) selR.1.1
      rw [off,zero_mul,zero_mul]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (weight_nonneg j) (total j q)
  have int := integral_mono_ae (weightedTagHess_integrand_integrable S sel wmeas m u.val i)
    (integrable_finsetSum F fun j _ => ij j) point
  have ijEq (j) : (∫ q, (weightedShellCap j)^m*(∑ c ∈ L j, Y j c q) ∂mu) =
      (weightedShellCap j)^m*(∑ c ∈ L j, ∑ d, ‖D j c d‖^2) := by
    rw [integral_const_mul,integral_finsetSum _ (fun c _ => it j c)]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [Y]
    rw [integral_finsetSum _ (fun d _ => (Lp.memLp (D j c d)).norm.integrable_sq)]
    exact Finset.sum_congr rfl fun d _ => integral_norm_sq_Lp _
  rw [integral_finsetSum F (fun j _ => ij j)] at int
  simp_rw [ijEq] at int
  refine (weighted_hessian_tag_eq u hu sel W m i).le.trans ((mul_le_mul_of_nonneg_left int (Nat.cast_nonneg N)).trans ?_)
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm (N:ℝ),mul_left_comm (12:ℝ),Finset.mul_sum _ _ (N:ℝ),Finset.mul_sum _ _ (12:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg j)
  apply Finset.sum_le_sum
  intro c hc
  have hv : sectorMemH2 S (v j).val :=
    (countMultiplier_graph S χ (shellCutoff j) (shellCutoff_smooth j) u hu).choose
  have read := (localized_hessian_le_occupations S hN (P j c) (v j).val hv).2
  have val : (P j c).val = θ j c := (geom j c hc).1
  change (N:ℝ)*(∑ d, ‖D j c d‖^2) ≤ _
  simpa only [D,← shellCut_mult,val] using read

end ThermalCrystals.Interacting
