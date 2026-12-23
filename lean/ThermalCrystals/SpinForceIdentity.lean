module

public import ThermalCrystals.ForceBalanceEigenstateTerm
public import ThermalCrystals.SpinDensity
public import ThermalCrystals.WeightedForceIdentity

/-! # The force identity for the electrons whose spin lies in a given set

The kinetic energy and the Coulomb energy do not act on spins. The part of an eigenfunction in
which electron `i` has its spin in `S` is therefore an eigenfunction with the same energy, and the
force identity for a weighted family of eigenfunctions applies to these parts. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The kinetic operator does not act on spins. -/
theorem sectorKinOp_spinPart {T : Lattice} {n : ℕ} (S : Finset (Fin 2)) (i : Fin n)
    {u : SpaceSpinL2 T n} (hu : sectorMemH2 T u) :
    sectorKinOp T (spinPart S i u) (spinPart_memH2 S i hu) = spinPart S i (sectorKinOp T u hu) := by
  obtain ⟨h, e⟩ := SmoothMultiplier.graph_of_coeff T (spinPart S i u) (spinPart S i (sectorKinOp T u hu))
    fun s k => by
      rw [sectorCoeff_spinPart, sectorCoeff_spinPart, sectorCoeff_kinOp]
      split_ifs <;> simp
  exact e

/-- The part of an eigenfunction in which electron `i` has its spin in `S` satisfies the
eigenvalue equation with the same energy. -/
theorem GibbsCell.spinPart_eigen (B : GibbsCell M β l hl) (S : Finset (Fin 2)) (t : ℕ)
    (i : Fin (M.q*l^3)) : ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      sectorKinOp _ (spinPart S i (B.ψ t)) (spinPart_memH2 S i (B.graph t)) x +
        (coulomb M l hl B.green x:ℂ) * spinPart S i (B.ψ t) x =
          (B.levels.energy t:ℂ) * spinPart S i (B.ψ t) x := by
  rw [sectorKinOp_spinPart S i (B.graph t)]
  filter_upwards [B.eigen t, spinPart_ae S i (B.ψ t),
    spinPart_ae S i (sectorKinOp _ (B.ψ t) (B.graph t))] with x e h₁ h₂
  rw [h₁, h₂]
  linear_combination (spinMark S i x:ℂ) * e

/-- The parts of the eigenfunctions with spin in `S` have the density `B.spinDensity S`. -/
theorem StateMixture.spin_folded_density (B : StateMixture M β l hl) (S : Finset (Fin 2)) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.spinDensity S x ≤ U) :
    IsFoldedDensity (fun t => ((l:ℝ)^3)⁻¹ * B.weight t)
      (fun t i => spinPart S i (B.ψ t)) (B.spinDensity S) U where
  weight_nonneg _ := mul_nonneg (by positivity) (B.weight_nonneg _)
  measurable := B.measurable_spinDensity S
  nonneg _ := ENNReal.toReal_nonneg
  le := cap
  law := calc
    _ = (cellMeasure Λ).withDensity ((B.spinMeasure S).rnDeriv (cellMeasure Λ)) :=
      withDensity_congr_ae ((Measure.rnDeriv_lt_top _ _).mono fun _ hx => ENNReal.ofReal_toReal hx.ne)
    _ = B.spinMeasure S := Measure.withDensity_rnDeriv_eq _ _ (B.spinMeasure_ac S)
    _ = _ := folded_law_levels (by positivity) _ (measurableSet_spin S) fun t i =>
      (spinPart_ae S i (B.ψ t)).trans (.of_forall fun x => by
        by_cases h : (x i).2 ∈ S <;> simp [spinMark, h])

/-- The eigenfunctions with their weights have the density `B.primitiveDensity`. -/
theorem StateMixture.folded_density (B : StateMixture M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) :
    IsFoldedDensity (fun t => ((l:ℝ)^3)⁻¹ * B.weight t) (fun t _ => B.ψ t) B.primitiveDensity U := by
  have h := B.spin_folded_density Finset.univ (B.spinDensity_univ ▸ cap)
  have e : (fun t i => spinPart Finset.univ i (B.ψ t)) = fun t (_ : Fin (M.q*l^3)) => B.ψ t := by
    funext t i
    exact Lp.ext ((spinPart_ae _ i (B.ψ t)).trans (.of_forall fun x => by simp [spinMark]))
  rwa [B.spinDensity_univ, e] at h

/-- If the density is bounded, a square integrable function of the folded position of one electron
times an eigenfunction with positive weight is square integrable. -/
theorem StateMixture.folded_complex_multiplier_column (B : StateMixture M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {W : Cell → ℂ} (hW : MemLp W 2 μcell)
    {t : ℕ} (ht : B.weight t ≠ 0) (i : Fin (M.q*l^3)) :
    MemLp (fun x : SectorConfig (M.q*l^3) => W (l • (x i).1)*B.ψ t x) 2
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
  have w : ((l:ℝ)^3)⁻¹ * B.weight t ≠ 0 := mul_ne_zero (by positivity) ht
  have sq := ((B.folded_density cap).observable (f := fun y => ‖W y‖^2)
    ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW)).1 t w i
  refine (memLp_two_iff_integrable_sq_norm ((hW.aestronglyMeasurable.comp_quasiMeasurePreserving
    (tag_fold_qmp (hl:=hl) i)).mul (Lp.aestronglyMeasurable _))).mpr (sq.congr (.of_forall fun x => ?_))
  change _ * _ = ‖W (l • (x i).1) * B.ψ t x‖^2
  rw [norm_mul, mul_pow, mul_comm]

/-- The force of `V` on the part with spin in `S` is the force of the product of `V` and the
indicator of the spin. -/
theorem tagForce_spinPart (S : Finset (Fin 2)) (m : Fin 3 → ℤ) (j : Fin 3) (i : Fin (M.q*l^3))
    {u : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)} (hu : sectorMemH2 _ u)
    (V : SectorConfig (M.q*l^3) → ℝ) :
    tagForce m j i (spinPart S i u) V = tagForce m j i u (fun x => spinMark S i x * V x) := by
  unfold tagForce
  rw [first_spinPart S i hu]
  refine integral_congr_ae ?_
  filter_upwards [spinPart_ae S i u, spinPart_ae S i (WeightedDerivatives.first (Λ.supercell l hl) u i j)]
    with x h₁ h₂
  rw [h₁, h₂]
  by_cases h : (x i).2 ∈ S <;> simp [spinMark, h]

/-- The force in one eigenstate, restricted to the electrons with spin in `S`, is the force on the
parts with spin in `S`. -/
theorem StateMixture.forceTerm_spin (B : StateMixture M β l hl) (S : Finset (Fin 2)) (m : Fin 3 → ℤ)
    (j : Fin 3) (t : ℕ) (V : Fin (M.q*l^3) → SectorConfig (M.q*l^3) → ℝ) :
    B.forceTerm m j t (fun i x => spinMark S i x * V i x) =
      ((((l:ℝ)^3)⁻¹ * B.weight t : ℝ):ℂ) *
        ∑ i, tagForce m j i (spinPart S i (B.ψ t)) (V i) := by
  simp only [tagForce_spinPart S m j _ (B.graph t)]
  rfl

/-- The parts with spin in `S` have at most the kinetic energy of the eigenfunctions. -/
theorem StateMixture.summable_spin_first (B : StateMixture M β l hl) (S : Finset (Fin 2))
    (ek : Summable (fun t => B.weight t*
      (sectorKin (Λ.supercell l hl) (B.ψ t) (B.ψ t)).re)) :
    Summable fun t => ((l:ℝ)^3)⁻¹ * B.weight t *
      ∑ i, ∑ a, ‖WeightedDerivatives.first (Λ.supercell l hl) (spinPart S i (B.ψ t)) i a‖^2 := by
  refine .of_nonneg_of_le (fun t => mul_nonneg (mul_nonneg (by positivity)
    (B.weight_nonneg _)) (by positivity)) (fun t => ?_) ((ek.mul_left 2).mul_left ((l:ℝ)^3)⁻¹)
  rw [mul_assoc, mul_left_comm 2, ← first_trace _ _ (B.graph t)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (B.weight_nonneg _))
    (by positivity)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  rw [first_spinPart S i (B.graph t)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_spinPart_le S i _) 2

theorem StateMixture.spinStressDivergence_levels (B : StateMixture M β l hl) (S : Finset (Fin 2))
    (m : Fin 3 → ℤ) (j : Fin 3) :
    B.spinStressDivergence S m j = ∑ a, -(I*(Λ.momentum 0 (-m) a:ℂ)) *
      ∑' t, ((((l:ℝ)^3)⁻¹ * B.weight t : ℝ):ℂ) *
        ∑ i, tagStress (Λ.supercell l hl) i (l • (-m)) (spinPart S i (B.ψ t)) j a := by
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun t => ?_
  simp only [tagStress_spinPart S _ (B.graph t), Complex.ofReal_mul, mul_assoc]

/-- **The force identity for the electrons with spin in `S`.** Moving the nuclear force to the left
leaves the stress and the electronic force on these electrons on the right. -/
theorem StateMixture.measured_signed_spin_mode (B : StateMixture M β l hl) (S : Finset (Fin 2)) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.spinDensity S x ≤ U)
    (ek : Summable (fun t => B.weight t*
      (sectorKin (Λ.supercell l hl) (B.ψ t) (B.ψ t)).re))
    (hd : MemH1 (fun y => (B.spinDensity S y:ℂ))) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (m : Fin 3 → ℤ) (j : Fin 3) (stress electronic : Cell → ℂ)
    (hs : B.spinStressDivergence S m j = (Λ.vol:ℂ)*coeff stress m)
    (he : HasSum (fun t =>
      B.forceTerm m j t (fun i x => spinMark S i x * coulomb M l hl B.green x) +
      B.forceTerm m j t (fun i x => spinMark S i x * V (l • (x i).1)))
      (-((Λ.vol:ℂ)*coeff electronic m))) :
    let D := Quotient.covGrad Λ 0 hd j
    (I*(Λ.momentum 0 m j:ℂ))*forceMode Λ V (B.spinDensity S) m =
      4*(coeff stress m + coeff electronic m + coeff (fun x => (V x:ℂ)*D x) m) := by
  intro D
  rw [B.spinStressDivergence_levels S m j] at hs
  simp only [B.forceTerm_spin S m j _ fun _ => coulomb M l hl B.green,
    B.forceTerm_spin S m j _ fun i x => V (l • (x i).1)] at he
  exact family_force_identity (B.spin_folded_density S cap) (fun t i => spinPart_memH2 S i (B.graph t))
    (B.spinPart_eigen S) (B.summable_spin_first S ek) hd hV m j stress electronic hs he

end ThermalCrystals.Interacting
