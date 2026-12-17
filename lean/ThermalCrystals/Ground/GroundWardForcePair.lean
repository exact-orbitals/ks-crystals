import ThermalCrystals.Ground.GroundWardForceBalance

/-!
# The electronic force of a ground ensemble reduced to its pair force

Ground twin of the warm files `SharedWardPairReduction` and `SharedWardPairSplit`. On every
weighted ground column the bare nuclear part of the configuration Coulomb energy is the folded
primitive nuclear multiplier; for the moving tag it cancels the positive nuclear row and for
every other tag it has zero weak force. The Ward row of a column without weight is zero, so the
per-column reductions are needed on the finite weight support only. The per-column and per-cell
statements (`GibbsCell.coulomb_ae_split`, `GibbsCell.coulomb_column`, `ward_row_integrable`,
`spectator_force_zero`, `ward_integral_split`, `green_smear_split`) are state-agnostic and are
applied to `E.cell` unchanged.

* `GroundUniformPairForce`, `GroundUniformKernelPairForce`, `GroundUniformLongPairForce`,
  `GroundUniformShortPairForce`: ground twins of the warm Props of the same names.
* `groundUniformElectronicForce_of_pairForce`: ground twin of
  `uniformElectronicForce_of_pairForce`.
* `groundUniformPairForce_of_long_short`: ground twin of `uniformPairForce_of_long_short`.
-/

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- **Ground uniform pair force.** The Ward rows of the electron–electron pair energy of the
ground columns, summed with the ensemble weights, are minus the physical Fourier coefficients
of a strong `L^(3/2)` force with a size-independent bound (ground twin of
`UniformPairForce`). -/
def GroundUniformPairForce {Λ : Lattice} (M : NeutralMotif Λ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ K ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        E.wardLevelRow m j t (fun _ => electronPairEnergy M l E.cell.green))
          (-((Λ.vol:ℂ) * coeff (electronic j) m))

variable {L : Lattice} {M : NeutralMotif L} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl

/-- Ward integrand of a real multiplier on one tag of one column. -/
private def rowIntegrand (u : SpaceSpinL2 S N) (a : ℂ) (k : Fin 3 → ℤ) (j : Fin 3) (i : Fin N)
    (W : SectorConfig N → ℝ) (x : SectorConfig N) : ℂ :=
  (W x:ℂ)*tagMode i k x*(a*(conj (u x)*u x) + conj (WardPilot.first S u i j x)*u x +
    conj (u x)*WardPilot.first S u i j x)

/-- **Per-level reduction.** On each ground column, the Ward row of the full Coulomb energy
plus the row of the positive folded nuclear multiplier equals the Ward row of the
electron–electron pair energy (ground twin of `GibbsCell.ward_row_pair_reduction`). On a
column without weight all three rows vanish. -/
theorem GroundCell.ward_row_pair_reduction (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {G : Cell → ℝ} (hG : IsPeriodicGreen L G)
    (hG2 : MemLp G 2 μcell) (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ) :
    E.wardLevelRow m j t (fun _ => coulomb M l hl E.cell.green) +
      E.wardLevelRow m j t (fun i x => nuclear L M G (l • (x i).1)) =
    E.wardLevelRow m j t (fun _ => electronPairEnergy M l E.cell.green) := by
  classical
  by_cases ht : E.weight t = 0
  · simp only [E.wardLevelRow_of_weight_eq_zero m j ht, add_zero]
  let μ := fermionConfigMeasure S N
  let u := E.cell.ψ t
  let k := l • (-m)
  let a := I*(L.momentum 0 (-m) j:ℂ)
  let V := nuclear L M G
  have hV : MemLp (fun y => (V y : ℂ)) 2 μcell := (nuclear_l2 L M hG2).ofReal
  let W (i' : Fin N) (x : SectorConfig N) : ℝ := V (l • (x i').1)
  have hW (i' : Fin N) : MemLp (fun x => (W i' x : ℂ) * u x) 2 μ :=
    E.folded_complex_multiplier_column cap hV ht i'
  have hC := E.cell.coulomb_column t
  let F (i : Fin N) (Z : SectorConfig N → ℝ) := rowIntegrand u a k j i Z
  have intW (i i' : Fin N) : Integrable (F i (W i')) μ :=
    ward_row_integrable u _ (W i') (hW i') i k a
  have intC (i : Fin N) : Integrable (F i (coulomb M l hl E.cell.green)) μ :=
    ward_row_integrable u _ _ hC i k a
  have split := E.cell.coulomb_ae_split hG
  have each (i : Fin N) : (∫ x, F i (electronPairEnergy M l E.cell.green) x ∂μ) =
      (∫ x, F i (coulomb M l hl E.cell.green) x ∂μ) + ∑ i', ∫ x, F i (W i') x ∂μ := by
    rw [← integral_finsetSum _ (fun i' _ => intW i i'), ← integral_add (intC i)
      (integrable_finsetSum _ fun i' _ => intW i i')]
    apply integral_congr_ae
    filter_upwards [split] with x hx
    simp only [F, rowIntegrand, hx]
    simp only [W, V, Finset.sum_mul, add_mul]
  have mom : ((L.supercell l hl).momentum 0 k j : ℂ) = (L.momentum 0 (-m) j : ℂ) := by
    rw [show k = l • (-m) from rfl, folded_tag_momentum L l hl (-m)]
  have spect (i i' : Fin N) (ne : i' ≠ i) : (∫ x, F i (W i') x ∂μ) = 0 := by
    have hu : sectorMemH1 S u := (E.cell.graph t).memH1
    have rep := E.foldedTestColumn_ae cap hV ht i'
    have z := spectator_force_zero S i j k u (E.foldedTestColumn cap hV t i') hu (W i') rep
      (fun s => ae_of_all _ fun x => by
        simp only [W, sectorDisplace, sectorAxis, Pi.single_eq_of_ne ne, toCoord]
        congr 2
        ext c
        have z0 : (fun c => WithLp.ofLp (0:Phys) c) = (0 : Fin 3 → ℝ) := by ext; simp
        rw [z0, Matrix.mulVec_zero]
        simp [toCell])
    dsimp only at z
    rw [mom] at z
    exact z
  have diag (i : Fin N) : (∑ i', ∫ x, F i (W i') x ∂μ) = ∫ x, F i (W i) x ∂μ :=
    Finset.sum_eq_single i (fun i' _ ne => spect i i' ne) (by simp)
  simp only [GroundCell.wardLevelRow]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e := each i
  rw [diag] at e
  exact e.symm

/-- A density ceiling turns the pair force of a ground ensemble into its electronic force for
every periodic Green function (ground twin of `GibbsCell.electronic_force_of_pair`). -/
theorem GroundCell.electronic_force_of_pair (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {G : Cell → ℝ} (hG : IsPeriodicGreen L G)
    (hG2 : MemLp G 2 μcell) (m : Fin 3 → ℤ) (j : Fin 3) {c : ℂ}
    (pair : HasSum (fun t => E.wardLevelRow m j t (fun _ => electronPairEnergy M l E.cell.green)) c) :
    HasSum (fun t => E.wardLevelRow m j t (fun _ => coulomb M l hl E.cell.green) +
      E.wardLevelRow m j t (fun i x => nuclear L M G (l • (x i).1))) c :=
  pair.congr_fun fun t => E.ward_row_pair_reduction cap hG hG2 m j t

/-- The uniform ground tagged Hessian gives a uniform ceiling of the folded ground density. -/
theorem GroundCell.ceiling_of_hessian (Λ : Lattice) (M : NeutralMotif Λ) (H : ℝ) :
    ∃ U : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl),
      Summable E.tagHessianCost → (∑' t, E.tagHessianCost t) ≤ H →
      ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U := by
  obtain ⟨U,_,reg⟩ := ground_folded_density_of_hessian Λ M H
  refine ⟨U, fun E summ bd => ?_⟩
  obtain ⟨D,_,ae,bound,_⟩ := reg E summ bd
  exact ae.mono fun x hx => hx ▸ (le_abs_self _).trans (bound x)

/-- **The ground electronic force reduced to the pair force.** The uniform ground tagged
Hessian gives the density ceiling; with it the electronic force for the bare nuclear
multiplier of every periodic Green function is the electron–electron pair force (ground twin
of `uniformElectronicForce_of_pairForce`). -/
theorem groundUniformElectronicForce_of_pairForce {Λ : Lattice} {M : NeutralMotif Λ}
    (hessian : GroundUniformTaggedHessian M) (pair : GroundUniformPairForce M) :
    ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      GroundUniformElectronicForce M (nuclear Λ M G) := by
  intro G hG hG2
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨K,hK⟩ := pair
  obtain ⟨U,ceil⟩ := GroundCell.ceiling_of_hessian Λ M H
  refine ⟨K, (hH.and hK).mono fun l h hl E => ?_⟩
  obtain ⟨summ,bd⟩ := h.1 hl E
  have cap := ceil E summ bd
  obtain ⟨El,hE,hEK,rows⟩ := h.2 hl E
  exact ⟨El,hE,hEK,fun m hm j => E.electronic_force_of_pair cap hG hG2 m j (rows m hm j)⟩

/-! ## Splitting the pair force into its long and short parts -/

/-- Uniform force for the Ward rows of the pair energy with a given kernel family `K l hl E`,
one kernel per ground cell (ground twin of `UniformKernelPairForce`). -/
def GroundUniformKernelPairForce {Λ : Lattice} (M : NeutralMotif Λ)
    (K : ∀ l (hl : 1 ≤ l), GroundCell M l hl → Cell → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ C ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        E.wardLevelRow m j t (fun _ => electronPairEnergy M l (K l hl E)))
          (-((Λ.vol:ℂ) * coeff (electronic j) m))

/-- The long part: the pair energy of the doubly smeared periodic kernel (ground twin of
`UniformLongPairForce`). -/
def GroundUniformLongPairForce {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) : Prop :=
  GroundUniformKernelPairForce M fun l hl E => symmetricSmearPair (Λ.supercell l hl) E.cell.green η

/-- The short part: the pair energy of the periodized short Newton defect (ground twin of
`UniformShortPairForce`). -/
def GroundUniformShortPairForce {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) : Prop :=
  GroundUniformKernelPairForce M fun l hl _ => greenPeriodize (Λ.supercell l hl) (shortKernel η.profile)

/-- Per-level splitting of the Ward row of the pair energy on a ground column (ground twin
of `GibbsCell.ward_row_split`). On a column without weight all three rows vanish. -/
theorem GroundCell.ward_row_split (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {G₁ G₂ : Cell → ℝ} (c : ℝ)
    (split : E.cell.green =ᵐ[μcell] fun θ => G₁ θ + G₂ θ - c)
    (bounded : ∃ C, ∀ θ, |G₁ θ| ≤ C) (hG₁ : Measurable G₁)
    (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ) :
    E.wardLevelRow m j t (fun _ => electronPairEnergy M l E.cell.green) =
      E.wardLevelRow m j t (fun _ => electronPairEnergy M l G₁) +
      E.wardLevelRow m j t (fun _ => electronPairEnergy M l G₂) := by
  classical
  by_cases ht : E.weight t = 0
  · simp only [E.wardLevelRow_of_weight_eq_zero m j ht, add_zero]
  let T := L.supercell l hl
  let μ := fermionConfigMeasure T N
  let u := E.cell.ψ t
  have hu : sectorMemH1 T u := (E.cell.graph t).memH1
  let npairs : ℝ := ∑ i : Fin N, ((Finset.Iio i).card : ℝ)
  have sampled : ∀ᵐ x ∂μ, (∀ i j : Fin N, j < i → E.cell.green ((x i).1-(x j).1) =
      G₁ ((x i).1-(x j).1) + G₂ ((x i).1-(x j).1) - c) ∧ _ := radial_kernel_arguments M l hl split
  have hsplit : ∀ᵐ x ∂μ, electronPairEnergy M l E.cell.green x =
      electronPairEnergy M l G₁ x + electronPairEnergy M l G₂ x + (-(c*npairs)) := by
    filter_upwards [sampled] with x hx
    have e (i : Fin N) (j : Fin N) (h : j ∈ Finset.Iio i) :
        E.cell.green ((x i).1-(x j).1) = G₁ ((x i).1-(x j).1) + G₂ ((x i).1-(x j).1) - c :=
      hx.1 i j (Finset.mem_Iio.mp h)
    simp only [electronPairEnergy]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (e i)]
    simp only [npairs, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.mul_sum]
    rw [sub_eq_add_neg]
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- the full pair energy acts in L² by the per-level reduction ingredients
  obtain ⟨C,hC⟩ := bounded
  have h₁ : MemLp (fun x => (electronPairEnergy M l G₁ x:ℂ) * u x) 2 μ := by
    have meas : AEStronglyMeasurable (fun x => (electronPairEnergy M l G₁ x:ℂ)) μ := by
      apply Measurable.aestronglyMeasurable
      apply Complex.measurable_ofReal.comp
      unfold electronPairEnergy
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        hG₁.comp (by fun_prop)
    have bd : ∀ x, ‖(electronPairEnergy M l G₁ x:ℂ)‖ ≤ npairs * C := by
      intro x
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold electronPairEnergy
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp only [npairs, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _j ∈ Finset.Iio i, C := Finset.sum_le_sum fun j _ => hC _
        _ = _ := by simp
    refine (Lp.memLp u).of_le_mul (c := npairs * C) (meas.mul (Lp.aestronglyMeasurable u))
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bd x) (norm_nonneg _)
  have hpair : MemLp (fun x => (electronPairEnergy M l E.cell.green x:ℂ) * u x) 2 μ := by
    obtain ⟨G,hG,hG2,_⟩ := periodicGreen_exists L
    have hsum : MemLp (fun x => (coulomb M l hl E.cell.green x : ℂ) * u x +
        ∑ i' : Fin N, (nuclear L M G (l • (x i').1) : ℂ) * u x) 2 μ := by
      refine (E.cell.coulomb_column t).add (memLp_finsetSum _ fun i' _ => ?_)
      exact E.folded_complex_multiplier_column cap (nuclear_l2 L M hG2).ofReal ht i'
    apply hsum.ae_eq
    filter_upwards [E.cell.coulomb_ae_split hG] with x hx
    rw [hx, add_mul, Finset.sum_mul]
  have h₂ : MemLp (fun x => (electronPairEnergy M l G₂ x:ℂ) * u x) 2 μ := by
    apply ((hpair.sub h₁).add ((Lp.memLp u).const_mul ((c*npairs:ℝ):ℂ))).ae_eq
    filter_upwards [hsplit] with x hx
    simp only [Pi.add_apply, Pi.sub_apply, hx]
    push_cast
    ring
  have mom : ((L.supercell l hl).momentum 0 (l • (-m)) j : ℂ) = (L.momentum 0 (-m) j : ℂ) := by
    rw [folded_tag_momentum L l hl (-m)]
  have each (i : Fin N) := ward_integral_split u hu _ _ _ _ hsplit h₁ h₂ i j (l • (-m))
  simp only [mom] at each
  simp only [GroundCell.wardLevelRow]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => each i

/-- **Long plus short.** With Newton's laws (the inputs of `green_smear_split`) and the
uniform ground tagged Hessian (for the density ceiling), uniform forces for the long doubly
smeared pair energy and for the periodized short Newton defect give the uniform ground
electron–electron pair force (ground twin of `uniformPairForce_of_long_short`). -/
theorem groundUniformPairForce_of_long_short {Λ : Lattice} {M : NeutralMotif Λ}
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson)
    {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (hessian : GroundUniformTaggedHessian M)
    (long : GroundUniformLongPairForce M η) (short : GroundUniformShortPairForce M η) :
    GroundUniformPairForce M := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨K₁,h₁⟩ := long
  obtain ⟨K₂,h₂⟩ := short
  obtain ⟨U,ceil⟩ := GroundCell.ceiling_of_hessian Λ M H
  refine ⟨K₁+K₂, ((hH.and h₁).and h₂).mono fun l h hl E => ?_⟩
  let T := Λ.supercell l hl
  obtain ⟨summ,bd⟩ := h.1.1 hl E
  have cap := ceil E summ bd
  obtain ⟨E₁,hE₁,b₁,r₁⟩ := h.1.2 hl E
  obtain ⟨E₂,hE₂,b₂,r₂⟩ := h.2 hl E
  have split : E.cell.green =ᵐ[μcell] fun θ => symmetricSmearPair T E.cell.green η θ +
      greenPeriodize T (shortKernel η.profile) θ - shortKernelMass η.profile / T.vol := by
    filter_upwards [green_smear_split hN hP hη E.cell.green_eq] with θ hθ
    rw [hθ, symmetricSmearPair_eq_greenPhysicalConvolution T E.cell.green_eq η hη θ]
  have cont : Continuous (symmetricSmearPair T E.cell.green η) :=
    continuous_of_isSmoothCell (SharedWard.smooth_double_pair T E.cell.green_eq η hη)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  have bounded : ∃ C, ∀ θ, |symmetricSmearPair T E.cell.green η θ| ≤ C :=
    ⟨C, fun θ => by simpa [Real.norm_eq_abs] using hC θ (Set.mem_univ θ)⟩
  refine ⟨fun j x => E₁ j x + E₂ j x, fun j => (hE₁ j).add (hE₂ j), ?_, fun m hm j => ?_⟩
  · calc _ ≤ ∑ j, (lpNorm (E₁ j) p₀ μcell + lpNorm (E₂ j) p₀ μcell) :=
          Finset.sum_le_sum fun j _ => lpNorm_add_le (hE₁ j) (by norm_num)
      _ ≤ K₁ + K₂ := by rw [Finset.sum_add_distrib]; linarith
  · have hs := (r₁ m hm j).add (r₂ m hm j)
    rw [Quotient.coeff_add_integrable ((hE₁ j).integrable (by norm_num))
      ((hE₂ j).integrable (by norm_num))]
    convert hs using 1
    · funext t
      exact E.ward_row_split cap _ split bounded cont.measurable m j t
    · ring

end ThermalCrystals.Ground
