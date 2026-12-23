module

public import ThermalCrystals.WeightedShellShortTag
public import ThermalCrystals.WeightedShellCoulombIncrement
public import ThermalCrystals.L2Norm

/-!
# The change of the Coulomb energy on a shell

The kernel is written in terms of the position before the replacement. The electron count after
the replacement is at most one more than before, and the shell bounds it. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-- The squared change of the Coulomb energy is at most three times the sum of the squared change
of the smeared Coulomb energy and the squares of the short-range parts at the old and the new
position. -/
theorem shell_coulomb_pole_split {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (s : Fin 2) :
    let S := Λ.supercell l hl
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let V := coulomb M l hl B.green
    let L := smearedCoulomb η l hl B
    let P := shortPole M l hl (positiveShort S η)
    ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3), ∀ᵐ r ∂spaceSpinMeasure S,
      ENNReal.ofReal ((V (Function.update x i r) - V x)^2) ≤
        3*(ENNReal.ofReal ((L (Function.update x i (r.1,s)) - L x)^2) +
          ENNReal.ofReal (P x r.1^2) + ENNReal.ofReal (P x (x i).1^2)) := by
  intro S i V L P
  obtain ⟨c,hc⟩ := shortCoulomb_ae B η hη
  have upd := (quasiMeasurePreserving_update_zero S (particles_pos M hl)).ae hc
  filter_upwards [hc,Measure.ae_ae_of_ae_prod upd] with x e ex
  filter_upwards [ex] with r er
  let x' := Function.update x i r
  let ds := shortCoulomb η l hl B x' - shortCoulomb η l hl B x
  let dl := L x' - L x
  have spin : L (Function.update x i (r.1,s)) = L x' := by
    dsimp only [L,smearedCoulomb,x']
    rw [coulomb_update_eq_moveTag,coulomb_update_eq_moveTag]
  have split : V x' - V x = dl+ds := by
    dsimp only [V,dl,ds,L]
    rw [coulomb_smear_split η B x',coulomb_smear_split η B x]
    ring
  have short : |ds| ≤ P x r.1 + P x (x i).1 := by
    have z := coulomb_relocation_le M l hl (positiveShort_nonneg S η) x r
    change shortCoulomb η l hl B x' = _ at er
    simpa only [ds,er,e,add_sub_add_right_eq_sub] using z
  have bd : |dl+ds| ≤ |dl|+P x r.1+P x (x i).1 :=
    (abs_add_le ..).trans (by linarith)
  have squares := pow_le_pow_left₀ (abs_nonneg _) bd 2
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),spin]
  apply ENNReal.ofReal_le_ofReal
  change (V x'-V x)^2 ≤ 3*(dl^2+_+_)
  rw [split,sq_abs] at *
  nlinarith [sq_nonneg (|dl|-P x r.1),sq_nonneg (|dl|-P x (x i).1),
    sq_nonneg (P x r.1-P x (x i).1),sq_abs dl]

/-- The squared norm of the kernel, weighted by the electron count after the replacement, is
bounded by an integral over the configuration before it with the additional factor `K`. -/
theorem shell_reloc_swap_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) (V : SectorConfig (M.q*l^3) → ℝ)
    (hV : AEStronglyMeasurable V (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)))
    (y : Phys) {a : ℝ} (ha : 0 < a) (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl))
    (g : Lp ℂ 2 (spaceSpinMeasure (Λ.supercell l hl))) (θ : C(Cell,ℝ)) (j t : ℕ) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let μ := fermionConfigMeasure S N
    let U := countWindow S y (a/2)
    let χ := (countProfile_cartesian S y ha).val
    let i := (⟨0,particles_pos M hl⟩ : Fin N)
    let u := countShell S N χ j (B.fermionKet t)
    (∫⁻ q, ENNReal.ofReal (max 1 (electronCount U q)) * ∫⁻ r,
      ‖relocKernel S (particles_pos M hl) V g θ u (q,r)‖ₑ^2 ∂spaceSpinMeasure S ∂μ) ≤
    ∫⁻ x, (ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2) * ENNReal.ofReal (weightedShellCap j) *
      ENNReal.ofReal (θ (x i).1^2) * (∫⁻ r, ENNReal.ofReal (‖g r‖^2) *
      ENNReal.ofReal ((V (Function.update x i r)-V x)^2) ∂spaceSpinMeasure S)) * ‖B.ψ t x‖ₑ^2 ∂μ := by
  intro S N μ U χ i u
  let w (q : SectorConfig N) := ENNReal.ofReal (max 1 (electronCount U q))
  let K := relocKernel S (particles_pos M hl) V g θ u
  have km := relocKernel_aestronglyMeasurable S (particles_pos M hl) hV g θ u
  have wm : Measurable w := (measurable_const.max (measurable_electronCount (measurableSet_radialCoreBall _ _ _))).ennreal_ofReal
  change (∫⁻ q, w q * ∫⁻ r, ‖K (q,r)‖ₑ^2 ∂spaceSpinMeasure S ∂μ) ≤ _
  have inside (q : SectorConfig N) : w q*(∫⁻ r, ‖K (q,r)‖ₑ^2 ∂spaceSpinMeasure S) =
      ∫⁻ r, w q*‖K (q,r)‖ₑ^2 ∂spaceSpinMeasure S :=
    (lintegral_const_mul' _ _ (show w q ≠ ⊤ from ENNReal.ofReal_ne_top)).symm
  simp_rw [inside]
  rw [lintegral_tagSwap S (particles_pos M hl) (fun p => w p.1 * ‖K p‖ₑ^2)
    ((wm.comp measurable_fst).aemeasurable.mul (km.aemeasurable.eNorm.pow_const 2))]
  apply lintegral_mono_ae
  filter_upwards [countShell_enorm_sq χ j (B.fermionKet t)] with x hx
  let n := ∑ k, χ (x k).1
  let gate := ENNReal.ofReal (shellCutoff j n^2)
  let cap := ENNReal.ofReal (weightedShellCap j)
  let cut := ENNReal.ofReal (θ (x i).1^2)
  let mass := ‖B.ψ t x‖ₑ^2
  have nn : electronCount U x ≤ n := by
    rw [electronCount_eq_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hit : (x k).1 ∈ U
    · rw [Set.indicator_of_mem hit,show χ (x k).1 = 1 from countProfile_plateau S y ha fit _ hit]
    · rw [Set.indicator_of_notMem hit]; exact profile_nonneg S y ha fit _
  have weight_le (r) : w (Function.update x i r)*gate ≤ cap*gate := by
    by_cases off : padded j n
    · apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      exact max_le (weightedShellCap_one_le j) ((electronCount_update_le U x i r).trans ((show 1+electronCount U x ≤ 1+n by linarith).trans off.2))
    · simp [gate,shellCutoff_off off]
  let f (r : Cell × Fin 2) := ENNReal.ofReal (‖g r‖^2) * ENNReal.ofReal ((V (Function.update x i r)-V x)^2)
  change (∫⁻ r, w (Function.update x i r) * ‖K (Function.update x i r,x i)‖ₑ^2 ∂spaceSpinMeasure S) ≤
    (gate*cap*cut*(∫⁻ r, f r ∂spaceSpinMeasure S))*mass
  have finite : cap*gate*cut*mass ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top eNorm_ne_top)
  calc _ ≤ ∫⁻ r, (cap*gate*cut*mass)*f r ∂spaceSpinMeasure S := by
         apply lintegral_mono
         intro r
         dsimp only [K]
         rw [relocKernel_swap,hx,enorm_sq_eq_ofReal,← ofReal_norm (V (Function.update x i r)-V x),
           ← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
         change w (Function.update x i r) * (_ * _ * (cut*(gate*mass))) ≤ _
         calc _ = (w (Function.update x i r)*gate)*(cut*mass*f r) := by dsimp only [f]; ring
           _ ≤ (cap*gate)*(cut*mass*f r) := mul_le_mul' (weight_le r) le_rfl
           _ = _ := by ring
       _ = _ := by rw [lintegral_const_mul' _ _ finite]; ring

/-- For an antisymmetric state, `N` times the integral of a function of one electron is the
integral of the sum over all electrons. -/
theorem weighted_reloc_tag_symmetrize (S : Lattice) {N : ℕ} (hN : 1 ≤ N)
    (F : Fin N → SectorConfig N → ℝ≥0∞) (hF : Measurable (F ⟨0,hN⟩))
    (perm : ∀ i x, F ⟨0,hN⟩ (x ∘ Equiv.swap ⟨0,hN⟩ i) = F i x) (u : FermionSpace S N) :
    (N:ℝ≥0∞)*(∫⁻ x, F ⟨0,hN⟩ x * ‖u.val x‖ₑ^2 ∂fermionConfigMeasure S N) =
      ∫⁻ x, (∑ i, F i x) * ‖u.val x‖ₑ^2 ∂fermionConfigMeasure S N := by
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
  have e := electronRelocTerm_symmetrize S (F 0) hF u
  push_cast
  exact e.trans (lintegral_congr fun x => congrArg (· * ‖u.val x‖ₑ^2)
    (Finset.sum_congr rfl fun i _ => perm i x))

/-- The mean squared change of the smeared Coulomb energy when electron `i` moves to a random
point with density `|g|²`. -/
def smearedTagMean {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (s : Fin 2) (g : Lp ℂ 2 (spaceSpinMeasure (Λ.supercell l hl)))
    (i : Fin (M.q*l^3)) (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (‖g r‖^2) * ENNReal.ofReal ((smearedCoulomb η l hl B (Function.update x i (r.1,s)) -
    smearedCoulomb η l hl B x)^2) ∂spaceSpinMeasure (Λ.supercell l hl)

private theorem smearedTagMean_measurable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (s : Fin 2) (g : Lp ℂ 2 (spaceSpinMeasure (Λ.supercell l hl)))
    (i : Fin (M.q*l^3)) : Measurable (smearedTagMean B η s g i) := by
  have cm : Continuous (smearedCoulomb η l hl B) := by
    unfold smearedCoulomb coulomb
    have ck := symmetricSmearPair_continuous _ B.green_eq η
    fun_prop
  have upd : Continuous (fun p : SectorConfig (M.q*l^3) × (Cell × Fin 2) => Function.update p.1 i (p.2.1,s)) := by fun_prop
  exact (((((Lp.stronglyMeasurable g).measurable.comp measurable_snd).norm.pow_const 2).ennreal_ofReal).mul
    ((((cm.comp upd).sub (cm.comp continuous_fst)).pow 2).measurable.ennreal_ofReal)).lintegral_prod_right'

private theorem smearedTagMean_perm {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) (s : Fin 2) (g : Lp ℂ 2 (spaceSpinMeasure (Λ.supercell l hl)))
    (i : Fin (M.q*l^3)) (σ : Equiv.Perm (Fin (M.q*l^3))) (x : SectorConfig (M.q*l^3)) :
    smearedTagMean B η s g i (x ∘ σ) = smearedTagMean B η s g (σ i) x := by
  have perm (q) : smearedCoulomb η l hl B (q ∘ σ) = smearedCoulomb η l hl B q :=
    GibbsNonvacuity.coulomb_perm M l hl (symmetricSmearPair_neg _ B.green η) σ q
  unfold smearedTagMean
  apply lintegral_congr
  intro r
  have e := Function.update_comp_equiv x σ (σ i) (r.1,s)
  rw [σ.symm_apply_apply] at e
  rw [← e,perm,perm]

/-- A sum over finitely many levels of integrals of a function of one electron, times `N`, is an
integral of the sum over all electrons. -/
theorem StateMixture.truncated_tag_sum {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : StateMixture M β l hl) (J : ℕ) (F : Finset ℕ)
    (f : ℕ → Fin (M.q*l^3) → SectorConfig (M.q*l^3) → ℝ≥0∞) (mf : ∀ j i, Measurable (f j i))
    (perm : ∀ j i x, f j ⟨0,particles_pos M hl⟩ (x ∘ Equiv.swap ⟨0,particles_pos M hl⟩ i) = f j i x) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let i := (⟨0,particles_pos M hl⟩ : Fin N)
    (∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) * ((N:ℝ≥0∞) *
      ∑ j ∈ F, ∫⁻ x, f j i x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N)) =
      ∑ j ∈ F, ∫⁻ x, ∑ k, f j k x ∂B.truncatedConfigurationLaw J := by
  intro S N i
  let μ := fermionConfigMeasure S N
  have each (j t : ℕ) : (N:ℝ≥0∞)*(∫⁻ x, f j i x*‖B.ψ t x‖ₑ^2 ∂μ) =
      ∫⁻ x, (∑ k, f j k x)*‖B.ψ t x‖ₑ^2 ∂μ :=
    weighted_reloc_tag_symmetrize S (particles_pos M hl) (f j) (mf j i) (perm j) (B.fermionKet t)
  have cut (j : ℕ) : (∫⁻ x, ∑ k, f j k x ∂B.truncatedConfigurationLaw J) =
      ∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) *
        ∫⁻ x, (∑ k, f j k x)*‖B.ψ t x‖ₑ^2 ∂μ := by
    rw [StateMixture.truncatedConfigurationLaw,lintegral_sum_measure,tsum_fintype,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro t _
    rw [lintegral_smul_measure]
    congr 1
    have mψ : Measurable (fun x => ENNReal.ofReal (‖B.ψ t x‖^2)) :=
      ((Lp.stronglyMeasurable _).measurable.norm.pow_const _).ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ mψ (Finset.measurable_fun_sum _ fun k _ => mf j k)]
    exact lintegral_congr fun x => by rw [enorm_sq_eq_ofReal,mul_comm]; rfl
  simp_rw [cut]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (each j t)

/-- The average of these terms over the orbitals, summed over the cubes with the weight `K^{m+1}`.
-/
def smearedTagEnergy {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) {y : Phys} {R h₀ A : ℝ} {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j : ℕ)
    (i : Fin (M.q*l^3)) (x : SectorConfig (M.q*l^3)) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  ENNReal.ofReal (K^(m+1)) * ∑ c ∈ labels R h,
    ENNReal.ofReal ((theta S (toCell (toCoord S y)) h c (x i).1)^2) *
    ((((8*2^j:ℕ):ℝ≥0∞))⁻¹ * ∑ k, smearedTagMean B η s ((Q.cube j c s).g k) i x)

theorem smearedTagEnergy_measurable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) {y : Phys} {R h₀ A : ℝ} {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j : ℕ) (i : Fin (M.q*l^3)) :
    Measurable (smearedTagEnergy B η Q s j i) := by
  let S := Λ.supercell l hl
  let h := weightedShellSpacing h₀ (weightedShellCap j) m
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro c _
  have mc : Measurable (fun x : SectorConfig (M.q*l^3) => (shellCubeCutoff S (toCell (toCoord S y)) h c) (x i).1) := (shellCubeCutoff S (toCell (toCoord S y)) h c).continuous.measurable.comp
    (measurable_fst.comp (measurable_pi_apply i))
  exact (mc.pow_const 2).ennreal_ofReal.mul ((Finset.measurable_fun_sum _ fun k _ =>
    smearedTagMean_measurable B η s ((Q.cube j c s).g k) i).const_mul _)

private theorem smearedTagEnergy_perm {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) {y : Phys} {R h₀ A : ℝ} {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j : ℕ)
    (i : Fin (M.q*l^3)) (σ : Equiv.Perm (Fin (M.q*l^3))) (x : SectorConfig (M.q*l^3)) :
    smearedTagEnergy B η Q s j i (x ∘ σ) = smearedTagEnergy B η Q s j (σ i) x := by
  unfold smearedTagEnergy
  simp only [Function.comp_apply,smearedTagMean_perm]

/-- The sum over the shells and finitely many levels of the mixture is bounded by the mean
field energy in a fixed ball. -/
theorem weighted_smeared_tag_sum (Λ : Lattice) (η : NeutralSmear) :
    ∃ C ≥ (0:ℝ), ∀ {R h₀ : ℝ}, 0 ≤ R → 0 < h₀ → ∃ b : ℝ, 0 < b ∧
    ∀ (M : NeutralMotif Λ) l (hl : 1 ≤ l) β (B : StateMixture M β l hl) (y : Phys)
      {a A : ℝ} (ha : 0 < a) (m J : ℕ) (F : Finset ℕ) (s : Fin 2),
      let S := Λ.supercell l hl
      let χ := (countProfile_cartesian S y ha).val
      let N := M.q*l^3
      let i := (⟨0,particles_pos M hl⟩ : Fin N)
      3*(R+3*h₀) ≤ a → 2*a < greenInjectivityRadius S → 4*h₀ < greenInjectivityRadius S →
      ∀ Q : WeightedShellBanks S y R h₀ A m,
      (∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) * ((N:ℝ≥0∞) *
        ∑ j ∈ F, ∫⁻ x, ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2) *
          smearedTagEnergy B.toGibbsCell η Q s j i x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N)) ≤
        5 * (ENNReal.ofReal (125*C*h₀^4) + ENNReal.ofReal (125*128*h₀^2*smearMass η.profile) *
          ∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b)
            (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw) := by
  obtain ⟨C,hC,tagBound⟩ := weighted_smearedCoulomb_sum Λ η
  refine ⟨C,hC,?_⟩
  intro R h₀ hR hh₀
  obtain ⟨b,hb,bound⟩ := tagBound hR hh₀
  refine ⟨b,hb,?_⟩
  intro M l hl β B y a A ha m J F s S χ N i cover fit small Q
  let f (j : ℕ) (k : Fin N) (x : SectorConfig N) :=
    ENNReal.ofReal (shellCutoff j (∑ v, χ (x v).1)^2) * smearedTagEnergy B.toGibbsCell η Q s j k x
  have mf (j k) : Measurable (f j k) := by
    have cnt : Continuous (fun x : SectorConfig N => ∑ v, χ (x v).1) := by fun_prop
    exact (((shellCutoff_smooth j).continuous.comp cnt).pow 2).measurable.ennreal_ofReal.mul
      (smearedTagEnergy_measurable B.toGibbsCell η Q s j k)
  have perm (j : ℕ) (k : Fin N) (x : SectorConfig N) : f j i (x ∘ Equiv.swap i k) = f j k x := by
    dsimp only [f,Function.comp_apply]
    rw [Equiv.sum_comp (Equiv.swap i k) (fun v => χ (x v).1),
      smearedTagEnergy_perm,Equiv.swap_apply_left]
  refine (B.truncated_tag_sum J F f mf perm).le.trans ?_
  refine le_trans ?_ (bound M l hl β B y ha m J F s cover fit small (fun j c => Q.cube j c s))
  apply Finset.sum_le_sum
  intro j _
  apply lintegral_mono
  intro x
  apply le_of_eq
  dsimp only [f,smearedTagEnergy,smearedTagMean]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  congr 1
  apply congrArg (_ * ·)
  rw [Finset.sum_comm]
  rfl

end ThermalCrystals.Interacting
