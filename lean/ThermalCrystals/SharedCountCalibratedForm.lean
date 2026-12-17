import ThermalCrystals.SharedCountCalibratedTrace

/-!
# The energy readout through the quadratic form

`CalibratedEnergyReadout` is an upper bound on the trial energy. The
variational comparison therefore needs only the *form* energy of the trial:
kinetic energy plus Coulomb integral on the H¹ form domain. No H² statement
about the trial is needed.

Proved here:

* `GibbsCell.form_stability`: for every H¹ state with integrable Coulomb
  density, `½ T(u) - A ‖u‖² ≤ T(u) + ∫ V |u|²` (the short-range stability
  argument of `GibbsCell.level_stability_of_short`, for a general state).
* `GibbsCell.eigen_form`: the eigen equation tested against an H¹ state:
  `sectorKin(u, ψ_j) + ∫ conj(u) V ψ_j = E_j ⟨u, ψ_j⟩`.
* `GibbsCell.form_energy_le`: the form energy bounds the eigen-expansion,
  `Σ_j (E_j - s) |⟨ψ_j, u⟩|² ≤ T(u) + ∫ V |u|² - s ‖u‖²` for every sector state
  `u ∈ H¹` with `|V| |u|²` integrable and every `s` below all levels.
* `calibrated_energy_readout_of_kin_coul`: `CalibratedEnergyReadout` from the
  kinetic and Coulomb readouts of the kets alone.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

theorem L2_integral_norm_sq {S : Lattice} {N : ℕ} (u : SpaceSpinL2 S N) :
    (∫ x, ‖u x‖^2 ∂fermionConfigMeasure S N) = ‖u‖^2 := by
  have hi := (integral_re (L2.integrable_inner (𝕜 := ℂ) u u))
  calc
    _ = ∫ x, (inner ℂ (u x) (u x)).re ∂fermionConfigMeasure S N := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (u x)).symm
    _ = (inner ℂ u u).re := hi
    _ = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u

theorem L2_integrable_norm_sq {S : Lattice} {N : ℕ} (u : SpaceSpinL2 S N) :
    Integrable (fun x => ‖u x‖^2) (fermionConfigMeasure S N) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp _)

/-- **Form stability.** For every H¹ state with integrable Coulomb density,
the Coulomb energy is at least minus half the kinetic energy minus a constant
times the mass. -/
theorem GibbsCell.form_stability (B : GibbsCell M β l hl) :
    ∃ A : ℝ, ∀ u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3), sectorMemH1 _ u →
      Integrable (fun x => coulomb M l hl B.green x * ‖u x‖^2)
        (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) →
      (1/2:ℝ) * (sectorKin _ u u).re - A * ‖u‖^2 ≤
        (sectorKin _ u u).re + ∫ x, coulomb M l hl B.green x * ‖u x‖^2
          ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
  classical
  obtain ⟨δ, a, η, hη, hδ, sep, small, small'⟩ := physical_smear_geometry Λ (d := 1) one_pos
  obtain ⟨G₁, h₁, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨D, _, htag⟩ := short_nuclear_tag_cutoffs M η hη newtonEnclosedMassLaw
  obtain ⟨b, _, hdata⟩ := short_kernel_uniform_data Λ η hη hδ sep small small' newtonEnclosedMassLaw
    euclidean_newton_poisson (green_off_pole_of_weyl euclidean_harmonic_weyl euclidean_newton_poisson)
  obtain ⟨_, hw, hm, hs⟩ := hdata l hl B.green B.green_eq
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let K := symmetricSmearPair S B.green η
  let w := positiveShort S η
  let W := shortNuclearPotential M hl w
  let C := (l:ℝ)^3*primitiveClampedEnergy M G₁ η + (N:ℝ)*K 0/2
  refine ⟨C + D*N, fun u hu hV => ?_⟩
  have hpos (x) : 0 ≤ shortAttraction M hl w x := by
    let _ := M.fintypeSite
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg
      fun a _ => mul_nonneg (M.charge_pos a).le (hw _)
  have hard := sector_nonneg_form_of_cutoffs S u hu
    (shortAttraction M hl w) hpos (1/2) (D*(N:ℝ)) (by
      intro k v
      let g (i : Fin N) (x : SectorConfig N) := W (x i).1 * ‖v x‖^2
      have eqn (x) : shortAttraction M hl w x * ‖v x‖^2 = ∑ i, g i x := Finset.sum_mul ..
      have hi (i) : Integrable (g i) μ := (htag l hl N k u i).1
      simp only [eqn]
      refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
      rw [integral_finsetSum _ (fun i _ => hi i)]
      have hgrad : (sectorKin S v v).re = (∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/2 := by
        have e : sectorKin S v v = (((∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/2 : ℝ) : ℂ) := by
          rw [sectorKin_eq_gradPairing S v v (sectorTruncate_smooth S k _) (sectorTruncate_smooth S k _)]
          simp only [inner_self_eq_norm_sq_to_K]
          change (1/2 : ℂ)*(∑ i, ∑ d, ((‖sectorGradient S v i d‖ : ℂ)^2)) = _
          push_cast
          ring
        exact congrArg Complex.re e
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (htag l hl N k u i).2)
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      change (∑ i, ∫ x, g i x ∂μ) ≤ (∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/4 + (N:ℝ)*(D*‖v‖^2) at hsum
      linarith only [hsum,hgrad])
  obtain ⟨hA, hHardy⟩ := hard
  have hρ : Integrable (fun x => ‖u x‖^2) μ := L2_integrable_norm_sq u
  have hdir (x : SectorConfig N) : 0 ≤ B.dirichletEnergy η x :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  have hp : ∀ᵐ x ∂μ, -(C * ‖u x‖^2) - shortAttraction M hl w x * ‖u x‖^2 ≤
      coulomb M l hl B.green x * ‖u x‖^2 := by
    filter_upwards [coulomb_short_lower_ae M hl B.green K w _ hm hw hs] with x h
    have eqn := B.dirichlet_eq_coulomb_self η h₁ x
    change B.dirichletEnergy η x = C + coulomb M l hl K x at eqn
    have h0 := hdir x
    have hu0 : 0 ≤ ‖u x‖^2 := sq_nonneg _
    nlinarith
  have i0 : Integrable (fun x => -(C * ‖u x‖^2)) μ := (hρ.const_mul C).neg
  have i1 : Integrable (fun x => -(C * ‖u x‖^2) - shortAttraction M hl w x * ‖u x‖^2) μ := i0.sub hA
  have h := integral_mono_ae i1 hV hp
  rw [integral_sub i0 hA, integral_neg, integral_const_mul, L2_integral_norm_sq] at h
  change -(C*‖u‖^2) - (∫ x, shortAttraction M hl w x * ‖u x‖^2 ∂μ) ≤ _ at h
  change (∫ x, shortAttraction M hl w x * ‖u x‖^2 ∂μ) ≤ 1/2*(sectorKin S u u).re + D*(N:ℝ)*‖u‖^2 at hHardy
  change (1/2:ℝ) * (sectorKin S u u).re - (C + D*N) * ‖u‖^2 ≤ (sectorKin S u u).re + ∫ x, _ ∂μ
  nlinarith

/-! ### The sesquilinear form pairing -/

section Pair
variable {S : Lattice} {N : ℕ}

/-- The form pairing `sectorKin(f, g) + ∫ conj(f) V g`. -/
def formPair (S : Lattice) (V : SectorConfig N → ℝ) (f g : SpaceSpinL2 S N) : ℂ :=
  sectorKin S f g + ∫ x, conj (f x) * ((V x : ℂ) * g x) ∂fermionConfigMeasure S N

theorem sectorMemH1_add' {f g : SpaceSpinL2 S N} (hf : sectorMemH1 S f) (hg : sectorMemH1 S g) :
    sectorMemH1 S (f + g) := by
  intro s
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by linarith [sectorSymbol_nonneg S n]) (sq_nonneg _))
    (fun n => ?_) (((hf s).mul_left 2).add ((hg s).mul_left 2))
  have c : sectorCoeff S (f + g) s n = sectorCoeff S f s n + sectorCoeff S g s n := by
    simp only [sectorCoeff, inner_add_right]
  rw [c]
  have w : 0 ≤ 1 + 2 * sectorSymbol S n := by linarith [sectorSymbol_nonneg S n]
  have t := norm_add_le (sectorCoeff S f s n) (sectorCoeff S g s n)
  have t2 : ‖sectorCoeff S f s n + sectorCoeff S g s n‖^2 ≤
      2*‖sectorCoeff S f s n‖^2 + 2*‖sectorCoeff S g s n‖^2 := by
    nlinarith [norm_nonneg (sectorCoeff S f s n + sectorCoeff S g s n), norm_nonneg (sectorCoeff S f s n),
      norm_nonneg (sectorCoeff S g s n), sq_nonneg (‖sectorCoeff S f s n‖ - ‖sectorCoeff S g s n‖)]
  have := mul_le_mul_of_nonneg_left t2 w
  linarith

theorem sectorMemH1_zero : sectorMemH1 S (0 : SpaceSpinL2 S N) := by
  intro s
  simp only [sectorCoeff, inner_zero_right, norm_zero]
  simp

variable (V : SectorConfig N → ℝ)

theorem pair_integrable (hV : AEStronglyMeasurable V (fermionConfigMeasure S N)) {f g : SpaceSpinL2 S N}
    (hf : Integrable (fun x => |V x| * ‖f x‖^2) (fermionConfigMeasure S N))
    (hg : Integrable (fun x => |V x| * ‖g x‖^2) (fermionConfigMeasure S N)) :
    Integrable (fun x => conj (f x) * ((V x : ℂ) * g x)) (fermionConfigMeasure S N) := by
  refine (hf.add hg).mono' (((Lp.aestronglyMeasurable f).star).mul
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hV).mul (Lp.aestronglyMeasurable g)))
    (ae_of_all _ fun x => ?_)
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
  have a0 := abs_nonneg (V x)
  nlinarith [mul_nonneg a0 (sq_nonneg (‖f x‖ - ‖g x‖)), norm_nonneg (f x), norm_nonneg (g x)]

theorem absV_add (hV : AEStronglyMeasurable V (fermionConfigMeasure S N)) {f g : SpaceSpinL2 S N}
    (hf : Integrable (fun x => |V x| * ‖f x‖^2) (fermionConfigMeasure S N))
    (hg : Integrable (fun x => |V x| * ‖g x‖^2) (fermionConfigMeasure S N)) :
    Integrable (fun x => |V x| * ‖(f + g) x‖^2) (fermionConfigMeasure S N) := by
  refine ((hf.const_mul 2).add (hg.const_mul 2)).mono' (hV.norm.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  rw [hx]
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_abs, norm_pow, abs_norm]
  have a0 := abs_nonneg (V x)
  have t := norm_add_le (f x) (g x)
  have t2 : ‖f x + g x‖^2 ≤ 2*‖f x‖^2 + 2*‖g x‖^2 := by
    nlinarith [norm_nonneg (f x + g x), norm_nonneg (f x), norm_nonneg (g x), sq_nonneg (‖f x‖ - ‖g x‖)]
  nlinarith [mul_le_mul_of_nonneg_left t2 a0]

theorem absV_smul (hV : AEStronglyMeasurable V (fermionConfigMeasure S N)) (a : ℂ) {f : SpaceSpinL2 S N}
    (hf : Integrable (fun x => |V x| * ‖f x‖^2) (fermionConfigMeasure S N)) :
    Integrable (fun x => |V x| * ‖(a • f) x‖^2) (fermionConfigMeasure S N) := by
  refine (hf.const_mul (‖a‖^2)).congr ?_
  filter_upwards [Lp.coeFn_smul a f] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul]
  ring

theorem absV_of_pair {f : SpaceSpinL2 S N}
    (h : Integrable (fun x => conj (f x) * ((V x : ℂ) * f x)) (fermionConfigMeasure S N)) :
    Integrable (fun x => |V x| * ‖f x‖^2) (fermionConfigMeasure S N) := by
  refine h.norm.congr (ae_of_all _ fun x => ?_)
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem formPair_add_right {f g h : SpaceSpinL2 S N} (hf : sectorMemH1 S f) (hg : sectorMemH1 S g)
    (hh : sectorMemH1 S h)
    (ig : Integrable (fun x => conj (f x) * ((V x : ℂ) * g x)) (fermionConfigMeasure S N))
    (ih : Integrable (fun x => conj (f x) * ((V x : ℂ) * h x)) (fermionConfigMeasure S N)) :
    formPair S V f (g + h) = formPair S V f g + formPair S V f h := by
  unfold formPair
  rw [sectorKin_add_right S f g h hf hg hh]
  have e : (fun x => conj (f x) * ((V x : ℂ) * (g + h) x)) =ᵐ[fermionConfigMeasure S N]
      fun x => conj (f x) * ((V x : ℂ) * g x) + conj (f x) * ((V x : ℂ) * h x) := by
    filter_upwards [Lp.coeFn_add g h] with x hx
    rw [hx, Pi.add_apply]; ring
  rw [integral_congr_ae e, integral_add ig ih]
  ring

theorem pair_add_integrable {f g h : SpaceSpinL2 S N}
    (ig : Integrable (fun x => conj (f x) * ((V x : ℂ) * g x)) (fermionConfigMeasure S N))
    (ih : Integrable (fun x => conj (f x) * ((V x : ℂ) * h x)) (fermionConfigMeasure S N)) :
    Integrable (fun x => conj (f x) * ((V x : ℂ) * (g + h) x)) (fermionConfigMeasure S N) := by
  refine (ig.add ih).congr ?_
  filter_upwards [Lp.coeFn_add g h] with x hx
  rw [hx, Pi.add_apply, Pi.add_apply]; ring

theorem formPair_smul_right {f g : SpaceSpinL2 S N} (a : ℂ) :
    formPair S V f (a • g) = a * formPair S V f g := by
  unfold formPair
  rw [sectorKin_smul_right]
  have e : (fun x => conj (f x) * ((V x : ℂ) * (a • g) x)) =ᵐ[fermionConfigMeasure S N]
      fun x => a * (conj (f x) * ((V x : ℂ) * g x)) := by
    filter_upwards [Lp.coeFn_smul a g] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae e, integral_const_mul]
  ring

theorem pair_smul_integrable {f g : SpaceSpinL2 S N} (a : ℂ)
    (ig : Integrable (fun x => conj (f x) * ((V x : ℂ) * g x)) (fermionConfigMeasure S N)) :
    Integrable (fun x => conj (f x) * ((V x : ℂ) * (a • g) x)) (fermionConfigMeasure S N) := by
  refine (ig.const_mul a).congr ?_
  filter_upwards [Lp.coeFn_smul a g] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]; ring

theorem formPair_conj (f g : SpaceSpinL2 S N) : conj (formPair S V f g) = formPair S V g f := by
  unfold formPair
  rw [map_add, sectorKin_conj, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

theorem formPair_self_re {f : SpaceSpinL2 S N}
    (hf : Integrable (fun x => conj (f x) * ((V x : ℂ) * f x)) (fermionConfigMeasure S N)) :
    (formPair S V f f).re = (sectorKin S f f).re + ∫ x, V x * ‖f x‖^2 ∂fermionConfigMeasure S N := by
  unfold formPair
  rw [Complex.add_re]
  congr 1
  have e : (fun x => conj (f x) * ((V x : ℂ) * f x)) = fun x => ((V x * ‖f x‖^2 : ℝ) : ℂ) := by
    funext x
    rw [mul_left_comm, Complex.conj_mul']
    push_cast; ring
  rw [e, integral_complex_ofReal, Complex.ofReal_re]

theorem integrable_V_of_absV {f : SpaceSpinL2 S N} (hV : AEStronglyMeasurable V (fermionConfigMeasure S N))
    (hf : Integrable (fun x => |V x| * ‖f x‖^2) (fermionConfigMeasure S N)) :
    Integrable (fun x => V x * ‖f x‖^2) (fermionConfigMeasure S N) :=
  hf.mono' (hV.mul ((Lp.aestronglyMeasurable f).norm.pow 2)) (ae_of_all _ fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f x‖)])

end Pair

/-! ### The eigen equation in form sense -/

/-- **The eigen equation tested against an H¹ state.** -/
theorem GibbsCell.eigen_form (B : GibbsCell M β l hl) (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (hu : sectorMemH1 _ u) (j : ℕ) :
    Integrable (fun x => conj (u x) * ((coulomb M l hl B.green x : ℂ) * B.ψ j x))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ∧
    formPair _ (coulomb M l hl B.green) u (B.ψ j) = (B.levels.energy j : ℂ) * inner ℂ u (B.ψ j) := by
  let S := Λ.supercell l hl
  let μ := fermionConfigMeasure S (M.q*l^3)
  let T := sectorKinOp S (B.ψ j) (B.graph j)
  let E : ℂ := B.levels.energy j
  let φ : SpaceSpinL2 S (M.q*l^3) := E • B.ψ j - T
  have e : (fun x => conj (u x) * ((coulomb M l hl B.green x : ℂ) * B.ψ j x)) =ᵐ[μ]
      fun x => inner ℂ (u x) (φ x) := by
    filter_upwards [B.eigen j, Lp.coeFn_sub (E • B.ψ j) T, Lp.coeFn_smul E (B.ψ j)] with x he h1 h2
    change _ = inner ℂ (u x) ((E • B.ψ j - T) x)
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply]
    change T x + _ = E * _ at he
    linear_combination (conj (u x)) * he
  have hi : Integrable (fun x => inner ℂ (u x) (φ x)) μ := L2.integrable_inner u φ
  refine ⟨hi.congr e.symm, ?_⟩
  unfold formPair
  rw [integral_congr_ae e, ← L2.inner_def, sectorKin_eq_inner_kinOp S u (B.ψ j) hu (B.graph j)]
  change inner ℂ u T + inner ℂ u (E • B.ψ j - T) = E * _
  rw [inner_sub_right, inner_smul_right]
  ring

/-! ### The form energy bounds the eigen-expansion -/

/-- **Form bound on the eigen-expansion.** For a sector state in H¹ with
`|V| |u|²` integrable and any `s` below every level, the shifted
eigen-expansion of the energy is summable and at most the form energy. -/
theorem GibbsCell.form_energy_le (B : GibbsCell M β l hl) (u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (hsec : u ∈ B.trace.space _) (hu : sectorMemH1 _ u)
    (hV : Integrable (fun x => |coulomb M l hl B.green x| * ‖u x‖^2)
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)))
    (s : ℝ) (hs : ∀ j, s ≤ B.levels.energy j) :
    Summable (fun j => (B.levels.energy j - s) * ‖inner ℂ (B.ψ j) u‖^2) ∧
    (∑' j, (B.levels.energy j - s) * ‖inner ℂ (B.ψ j) u‖^2) ≤
      (sectorKin _ u u).re + (∫ x, coulomb M l hl B.green x * ‖u x‖^2
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) - s * ‖u‖^2 := by
  classical
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let V := coulomb M l hl B.green
  have hVm : AEStronglyMeasurable V μ := coulomb_aesm_of M l hl B.green_eq.1.aestronglyMeasurable
  let E := B.levels.energy
  let c := fun j => inner ℂ (B.ψ j) u
  let P := fun n => ∑ j ∈ Finset.range n, c j • B.ψ j
  have H1ψ (j) : sectorMemH1 S (B.ψ j) := (B.graph j).memH1
  -- the partial sums
  have HP : ∀ n, sectorMemH1 S (P n) ∧ ∀ f : SpaceSpinL2 S N, sectorMemH1 S f →
      Integrable (fun x => conj (f x) * ((V x : ℂ) * P n x)) μ ∧
      formPair S V f (P n) = ∑ j ∈ Finset.range n, c j * ((E j : ℂ) * inner ℂ f (B.ψ j)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [P] using sectorMemH1_zero, fun f _ => ?_⟩
      have z : P 0 = 0 := by simp [P]
      have e : (fun x => conj (f x) * ((V x : ℂ) * P 0 x)) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
        rw [z, hx]; simp
      refine ⟨(integrable_zero _ _ μ).congr e.symm, ?_⟩
      have k : formPair S V f (P 0) = formPair S V f ((0:ℂ) • P 0) := by rw [z, smul_zero]
      rw [k, formPair_smul_right]; simp
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have eq : P (n+1) = P n + c n • B.ψ n := Finset.sum_range_succ _ _
      have h1' : sectorMemH1 S (c n • B.ψ n) := PhysicalSpectator.sectorMemH1_smul _ (H1ψ n)
      refine ⟨eq ▸ sectorMemH1_add' h1 h1', fun f hf => ?_⟩
      obtain ⟨i1, e1⟩ := h2 f hf
      obtain ⟨i2, e2⟩ := B.eigen_form f hf n
      have i2' := pair_smul_integrable V (c n) i2
      rw [eq]
      refine ⟨pair_add_integrable V i1 i2', ?_⟩
      rw [formPair_add_right V hf h1 h1' i1 i2', formPair_smul_right, e1, e2, Finset.sum_range_succ]
  -- the remainder
  have absψ (j) : Integrable (fun x => |V x| * ‖B.ψ j x‖^2) μ :=
    absV_of_pair V (B.eigen_form (B.ψ j) (H1ψ j) j).1
  have absP (n) : Integrable (fun x => |V x| * ‖P n x‖^2) μ :=
    absV_of_pair V ((HP n).2 (P n) (HP n).1).1
  obtain ⟨A, stab⟩ := B.form_stability
  have step (n : ℕ) : (∑ j ∈ Finset.range n, E j * ‖c j‖^2) ≤
      (sectorKin S u u).re + (∫ x, V x * ‖u x‖^2 ∂μ) + A * ‖u - P n‖^2 := by
    obtain ⟨r, rdef⟩ : ∃ r, r = u - P n := ⟨_, rfl⟩
    have ur : u = P n + r := by rw [rdef]; abel
    have hr : sectorMemH1 S r := by
      have h := sectorMemH1_add' hu (PhysicalSpectator.sectorMemH1_smul (-1) (HP n).1)
      have : u + (-1:ℂ) • P n = r := by rw [rdef, sub_eq_add_neg, neg_one_smul]
      rwa [this] at h
    have absr : Integrable (fun x => |V x| * ‖r x‖^2) μ := by
      have h := absV_add V hVm hV (absV_smul V hVm (-1) (absP n))
      have : u + (-1:ℂ) • P n = r := by rw [rdef, sub_eq_add_neg, neg_one_smul]
      rwa [this] at h
    have iuu := pair_integrable V hVm hV hV
    have iur := pair_integrable V hVm hV absr
    have iru := pair_integrable V hVm absr hV
    have irr := pair_integrable V hVm absr absr
    obtain ⟨iuP, euP⟩ := (HP n).2 u hu
    obtain ⟨irP, erP⟩ := (HP n).2 r hr
    -- orthogonality of the remainder
    have orth (j) (hj : j ∈ Finset.range n) : inner ℂ r (B.ψ j) = 0 := by
      have h1 : inner ℂ (B.ψ j) (P n) = c j := B.ortho.inner_right_sum c hj
      rw [← inner_conj_symm, rdef, inner_sub_right, h1]
      simp [c]
    have zero : formPair S V r (P n) = 0 := by
      rw [erP]
      exact Finset.sum_eq_zero fun j hj => by rw [orth j hj]; ring
    have main : formPair S V u (P n) = ∑ j ∈ Finset.range n, ((E j * ‖c j‖^2 : ℝ) : ℂ) := by
      rw [euP]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inner_conj_symm, mul_left_comm, Complex.mul_conj']
      push_cast; ring
    have total : formPair S V u u = formPair S V u (P n) + conj (formPair S V r (P n) + formPair S V r r) := by
      have a1 : formPair S V u u = formPair S V u (P n) + formPair S V u r := by
        have h := formPair_add_right V hu (HP n).1 hr iuP iur
        rwa [← ur] at h
      have a2 : formPair S V r u = formPair S V r (P n) + formPair S V r r := by
        have h := formPair_add_right V hr (HP n).1 hr irP irr
        rwa [← ur] at h
      rw [a1, ← a2, formPair_conj]
    have re := congrArg Complex.re total
    rw [zero, zero_add, Complex.add_re, Complex.conj_re, main, formPair_self_re V iuu,
      formPair_self_re V irr] at re
    have sr := stab r hr (integrable_V_of_absV V hVm absr)
    have k0 := (sectorKin_self_nonneg S r hr).2
    have hre : (∑ j ∈ Finset.range n, ((E j * ‖c j‖^2 : ℝ) : ℂ)).re = ∑ j ∈ Finset.range n, E j * ‖c j‖^2 := by
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hre] at re
    rw [← rdef]
    linarith
  -- passage to the limit
  have expansion := B.hasSum_sector_expansion u hsec
  have hmass : HasSum (fun j => ‖c j‖^2) (‖u‖^2) := by
    have pairing : HasSum (fun j => (inner ℂ (B.ψ j) u * inner ℂ u (B.ψ j)).re) (inner ℂ u u).re := by
      simpa only [innerSL_apply_apply, inner_smul_right, Complex.reCLM_apply] using
        Complex.reCLM.hasSum ((innerSL ℂ u).hasSum expansion)
    convert pairing using 1
    · funext j
      rw [← inner_conj_symm (𝕜 := ℂ) u (B.ψ j), Complex.mul_conj']
      simp [c, ← Complex.ofReal_pow]
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  have rem : Tendsto (fun n => ‖u - P n‖^2) atTop (nhds 0) := by
    have h := expansion.tendsto_sum_nat
    have h' : Tendsto (fun n => u - P n) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := u)).sub h
      simpa [P, c] using this
    simpa using (h'.norm.pow 2)
  let X := (sectorKin S u u).re + (∫ x, V x * ‖u x‖^2 ∂μ) - s * ‖u‖^2
  let t := fun j => (E j - s) * ‖c j‖^2
  have t0 (j) : 0 ≤ t j := mul_nonneg (sub_nonneg.mpr (hs j)) (sq_nonneg _)
  have bound (n : ℕ) : ∑ j ∈ Finset.range n, t j ≤
      X + A * ‖u - P n‖^2 + s * (‖u‖^2 - ∑ j ∈ Finset.range n, ‖c j‖^2) := by
    have h := step n
    have e : ∑ j ∈ Finset.range n, t j =
        ∑ j ∈ Finset.range n, E j * ‖c j‖^2 - s * ∑ j ∈ Finset.range n, ‖c j‖^2 := by
      simp only [t, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e]; simp only [X]; linarith
  have lim : Tendsto (fun n => X + A * ‖u - P n‖^2 + s * (‖u‖^2 - ∑ j ∈ Finset.range n, ‖c j‖^2))
      atTop (nhds X) := by
    have h1 := (rem.const_mul A)
    have h2 := ((tendsto_const_nhds (x := ‖u‖^2)).sub hmass.tendsto_sum_nat).const_mul s
    simpa using (tendsto_const_nhds (x := X)).add h1 |>.add h2
  have part (m : ℕ) : ∑ j ∈ Finset.range m, t j ≤ X := by
    refine ge_of_tendsto lim (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => t0 j).trans (bound n)
  exact ⟨summable_of_sum_range_le t0 part, Real.tsum_le_of_sum_range_le t0 part⟩

/-! ### The readout without the H² statement -/

theorem sectorMemH1_of_kinENN {S : Lattice} {N : ℕ} (u : SpaceSpinL2 S N)
    (h : TraceForm.sectorKinENN S u ≠ ⊤) : sectorMemH1 S u := by
  intro s
  have l2 : Summable fun n => ‖sectorCoeff S u s n‖^2 :=
    (TraceForm.sector_parseval_norm S u).summable.prod_factor s
  have kin := (TraceForm.real_tsum_of_ofReal _ (fun n => mul_nonneg (sectorSymbol_nonneg S n) (sq_nonneg _))
    (ENNReal.sum_ne_top.1 h s (Finset.mem_univ s))).1
  exact (l2.add (kin.mul_left 2)).congr fun n => by ring

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)

/-- **The trial energy is at most the form energy of the trial.** If every
occupied trial eigenvector is in H¹ with `|V| |e_i|²` integrable, the trial
energy in the Gibbs eigenbasis is at most the occupation-weighted kinetic
plus Coulomb energy above the free energy; each weighted term is nonnegative. -/
theorem trial_energy_le
    (form : ∀ i, 0 < w.trial.q i → sectorMemH1 w.D.S (w.trial.e i) ∧
      Integrable (fun x => |coulomb M w.D.l w.D.hl w.D.B.green x| * ‖w.trial.e i x‖^2)
        (fermionConfigMeasure w.D.S w.D.N)) :
    (∀ i, 0 ≤ w.trial.q i * (w.D.kinForm (w.trial.e i) + w.D.coulForm (w.trial.e i) -
      canonicalFreeEnergy w.D.B.levels)) ∧
    w.trial.energy ≤ ∑' i, ENNReal.ofReal (β * (w.trial.q i *
      (w.D.kinForm (w.trial.e i) + w.D.coulForm (w.trial.e i) - canonicalFreeEnergy w.D.B.levels))) := by
  set D := w.D
  set B := D.B
  set F := canonicalFreeEnergy B.levels
  set tr := w.trial
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  let t := fun i j => ‖inner ℂ (B.ψ j) (tr.e i)‖^2 * (tr.q i * (β*(B.levels.energy j - F)))
  have t0 i j : 0 ≤ t i j := mul_nonneg (sq_nonneg _)
    (mul_nonneg (tr.range i).1 (mul_nonneg hβ.le (energy_free_nonneg B j)))
  have row i : Summable (t i) ∧ ∑' j, t i j ≤ β * (tr.q i * (D.kinForm (tr.e i) + D.coulForm (tr.e i) - F)) ∧
      0 ≤ tr.q i * (D.kinForm (tr.e i) + D.coulForm (tr.e i) - F) := by
    rcases (tr.range i).1.eq_or_lt with h0 | hq
    · simp only [t, ← h0, zero_mul, mul_zero]
      exact ⟨summable_zero, by simp, le_refl _⟩
    obtain ⟨h1, hV⟩ := form i hq
    obtain ⟨sm, le⟩ := B.form_energy_le (tr.e i) (tr.sector i hq) h1 hV F (fun j => by
      linarith [energy_free_nonneg B j])
    have n1 : ‖tr.e i‖ = 1 := tr.e.orthonormal.norm_eq_one i
    rw [n1] at le
    have ts : (fun j => t i j) = fun j => (β * tr.q i) * ((B.levels.energy j - F) * ‖inner ℂ (B.ψ j) (tr.e i)‖^2) := by
      funext j; simp only [t]; ring
    have nn : 0 ≤ ∑' j, (B.levels.energy j - F) * ‖inner ℂ (B.ψ j) (tr.e i)‖^2 :=
      tsum_nonneg fun j => mul_nonneg (energy_free_nonneg B j) (sq_nonneg _)
    have bq : 0 ≤ β * tr.q i := mul_nonneg hβ.le (tr.range i).1
    have e2 : ∑' j, t i j = (β * tr.q i) * ∑' j, (B.levels.energy j - F) * ‖inner ℂ (B.ψ j) (tr.e i)‖^2 := by
      rw [← tsum_mul_left]; exact congrArg tsum ts
    refine ⟨(sm.mul_left (β * tr.q i)).congr (fun j => by simp only [t]; ring), ?_, ?_⟩
    · rw [e2]
      have := mul_le_mul_of_nonneg_left le bq
      simp only [CountWindow.kinForm, CountWindow.coulForm]
      nlinarith
    · simp only [CountWindow.kinForm, CountWindow.coulForm]
      have : 0 ≤ (sectorKin D.S (tr.e i) (tr.e i)).re + (∫ x, coulomb M D.l D.hl B.green x * ‖tr.e i x‖^2
          ∂fermionConfigMeasure D.S D.N) - F * 1^2 := nn.trans le
      exact mul_nonneg (tr.range i).1 (by linarith)
  refine ⟨fun i => (row i).2.2, ?_⟩
  change (∑' j, ∑' i, ENNReal.ofReal (t i j)) ≤ _
  rw [tsum_comm]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (t0 i) (row i).1]
  exact ENNReal.ofReal_le_ofReal (row i).2.1

end CalibratedWindow

section Readout
variable {W : ℝ} {d : CalibratedData W}

/-- **Form domain of the trial.** Every occupied trial eigenvector is in H¹
and has integrable `|V| |e_i|²`. -/
def CalibratedTrialFormDomain (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β, ∀ i, 0 < w.trial.q i → sectorMemH1 w.D.S (w.trial.e i) ∧
    Integrable (fun x => |coulomb M w.D.l w.D.hl w.D.B.green x| * ‖w.trial.e i x‖^2)
      (fermionConfigMeasure w.D.S w.D.N)

/-- **The calibrated energy readout from the form domain, kinetic and
Coulomb statements of the trial**, without the H² statement. -/
theorem calibrated_energy_readout_of_form {CE : ℝ → ℝ → ℝ}
    (form : CalibratedTrialFormDomain d M β) (kin : CalibratedTrialKinetic d M β)
    (coul : CalibratedTrialCoulomb d M β CE) : CalibratedEnergyReadout d M β CE := by
  intro w _
  set D := w.D
  set B := D.B
  set F := canonicalFreeEnergy B.levels
  set c := canonicalGibbs B.levels
  set tr := w.trial
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  have pe : ((B.radialGateLaw D.gate) univ).toReal = D.p := B.gateMass_eq _ D.gate.continuous.measurable
  have finite : (B.radialGateLaw D.gate) univ ≠ ⊤ :=
    ((B.radialGateLaw_le D.gate_le univ).trans_lt (measure_lt_top _ _)).ne
  have ppos : 0 < D.p := pe ▸ ENNReal.toReal_pos w.hp finite
  obtain ⟨pf, psum, preal⟩ := w.postEnergy_real
  obtain ⟨t0, tle⟩ := w.trial_energy_le (form w)
  obtain ⟨tk, bk⟩ := kin w
  have sk := w.level_kinetic_summable
  obtain ⟨iC, tc, bc⟩ := coul w
  have q0 i : 0 ≤ tr.q i := (tr.range i).1
  have qs : Summable tr.q := by
    have h := ENNReal.summable_toReal (f := fun i => ENNReal.ofReal (tr.q i)) (by rw [tr.mass]; simp)
    exact h.congr fun i => ENNReal.toReal_ofReal (q0 i)
  have q1 : (∑' i, tr.q i) = 1 := by
    have h := ENNReal.ofReal_tsum_of_nonneg q0 qs
    rw [tr.mass] at h
    exact (ENNReal.ofReal_eq_one.mp h)
  let f := fun i => β * (tr.q i * (D.kinForm (tr.e i) + D.coulForm (tr.e i) - F))
  have f0 i : 0 ≤ f i := mul_nonneg hβ.le (t0 i)
  have fs : HasSum f (β * ((∑' i, tr.q i * D.kinForm (tr.e i)) + (∑' i, tr.q i * D.coulForm (tr.e i)) - F)) := by
    have h := ((tk.hasSum.add tc.hasSum).sub (qs.hasSum.mul_right F)).mul_left β
    rw [q1, one_mul] at h
    exact h.congr_fun fun i => by simp only [f]; ring
  have tE : tr.energy ≤ ENNReal.ofReal (β * ((∑' i, tr.q i * D.kinForm (tr.e i)) +
      (∑' i, tr.q i * D.coulForm (tr.e i)) - F)) := by
    refine tle.trans_eq ?_
    rw [← fs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg f0 fs.summable).symm
  have fval0 : 0 ≤ β * ((∑' i, tr.q i * D.kinForm (tr.e i)) + (∑' i, tr.q i * D.coulForm (tr.e i)) - F) :=
    fs.nonneg f0
  have sc : Summable (fun n => c n * D.coulForm (D.level n)) :=
    (psum.sub sk).congr fun n => by ring
  have split : (∑' n, c n * (D.kinForm (D.level n) + D.coulForm (D.level n))) =
      (∑' n, c n * D.kinForm (D.level n)) + ∑' n, c n * D.coulForm (D.level n) := by
    rw [← sk.tsum_add sc]; congr 1; funext n; ring
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top tE, pf, iC, ?_⟩
  refine (ENNReal.toReal_le_of_le_ofReal fval0 tE).trans ?_
  rw [preal, split]
  set Tk := ∑' i, tr.q i * D.kinForm (tr.e i)
  set Tc := ∑' i, tr.q i * D.coulForm (tr.e i)
  set Pk := ∑' n, c n * D.kinForm (D.level n)
  set Pc := ∑' n, c n * D.coulForm (D.level n)
  set X := ∫ x, tr.coulomb x ∂D.ν
  have key : D.p * (Tk + Tc - F) ≤ (Pk + Pc - F * D.p) +
      (X - D.insideKinetic + tr.blobKinetic + CE D.A D.r * D.K^(3/2:ℝ) * D.p) := by
    nlinarith [bk, bc]
  have lhs : β * (Tk + Tc - F) = β / D.p * (D.p * (Tk + Tc - F)) := by field_simp
  rw [lhs, ← mul_add]
  exact mul_le_mul_of_nonneg_left key (div_nonneg hβ.le ppos.le)

/-- **The form domain of the trial from the kinetic and Coulomb readouts of the kets.** -/
theorem calibrated_trial_form_of_kets {CE : ℝ → ℝ → ℝ} (kin : CalibratedKetKinetic d M β)
    (coul : CalibratedKetCoulomb d M β CE) : CalibratedTrialFormDomain d M β := by
  intro w i hi
  have nq : ∀ i, 0 ≤ w.trial.q i := fun i => (w.trial.range i).1
  obtain ⟨fk, _⟩ := kin w
  obtain ⟨_, fp, fn, _⟩ := coul w
  set V := coulomb M w.D.l w.D.hl w.D.B.green
  have hV := w.coulomb_aesm
  rw [← w.trace_identity_of _ _ (TraceForm.sectorKinENN_overlap w.D.S)] at fk
  rw [← w.trace_identity_mult (fun x => max (V x) 0) (hV.sup aestronglyMeasurable_const)
    (fun x => le_max_right _ _)] at fp
  rw [← w.trace_identity_mult (fun x => max (-V x) 0) (hV.neg.sup aestronglyMeasurable_const)
    (fun x => le_max_right _ _)] at fn
  have k := (TraceForm.weighted_readout w.p_pos _ nq _ fk).1 i hi
  have p := (TraceForm.weighted_readout w.p_pos _ nq _ fp).1 i hi
  have n := (TraceForm.weighted_readout w.p_pos _ nq _ fn).1 i hi
  refine ⟨sectorMemH1_of_kinENN _ k, ?_⟩
  have mu : AEStronglyMeasurable (fun x => ‖w.trial.e i x‖^2) (fermionConfigMeasure w.D.S w.D.N) :=
    (Lp.aestronglyMeasurable _).norm.pow 2
  have ip := (lintegral_ofReal_ne_top_iff_integrable ((hV.sup aestronglyMeasurable_const).mul mu)
    (ae_of_all _ fun x => mul_nonneg (le_max_right _ _) (sq_nonneg _))).1 p
  have iN := (lintegral_ofReal_ne_top_iff_integrable ((hV.neg.sup aestronglyMeasurable_const).mul mu)
    (ae_of_all _ fun x => mul_nonneg (le_max_right _ _) (sq_nonneg _))).1 n
  refine (ip.add iN).congr (ae_of_all _ fun x => ?_)
  change max (V x) 0 * ‖w.trial.e i x‖^2 + max (-V x) 0 * ‖w.trial.e i x‖^2 = |V x| * ‖w.trial.e i x‖^2
  rw [← add_mul]
  congr 1
  rcases le_total 0 (V x) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

/-- **The calibrated energy readout from the kinetic and Coulomb readouts of
the kets alone.** -/
theorem calibrated_energy_readout_of_kin_coul {CE : ℝ → ℝ → ℝ}
    (kin : CalibratedKetKinetic d M β) (coul : CalibratedKetCoulomb d M β CE) :
    CalibratedEnergyReadout d M β CE :=
  calibrated_energy_readout_of_form (calibrated_trial_form_of_kets kin coul)
    (calibrated_trial_kinetic_of_kets kin) (calibrated_trial_coulomb_of_kets coul)

end Readout

/-- **The uniform exponential local count moment from the kinetic and
Coulomb readouts of the kets and the entropy product chart.** -/
theorem gibbs_count_exp_moment_of_kin_coul_and_chart (Λ : Lattice) :
    ∃ W ≥ (8:ℝ), ∃ d : CalibratedData W,
      ∀ (M : NeutralMotif Λ) (β : ℝ), 0 < β → ∀ (CE Z : ℝ → ℝ → ℝ),
      CalibratedKetKinetic d M β → CalibratedKetCoulomb d M β CE →
      CalibratedEntropyChart d M β Z →
      ∃ r > (0:ℝ), ∃ c > (0:ℝ), ∃ D > (0:ℝ),
        ∀ {l : ℕ} {hl : 1 ≤ l} (state : GibbsCell M β l hl) (z : Phys),
          let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
          (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
          (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
            D / (1 - Real.exp (-c / 2)) := by
  obtain ⟨W, hW, d, main⟩ := gibbs_count_exp_moment_of_readout_and_chart Λ
  exact ⟨W, hW, d, fun M β hβ CE Z kin coul chart =>
    main M β hβ CE Z (calibrated_energy_readout_of_kin_coul kin coul) chart⟩

end ThermalCrystals.PhysicalBoundary
