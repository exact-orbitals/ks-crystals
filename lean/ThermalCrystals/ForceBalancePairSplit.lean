module

public import ThermalCrystals.ForceBalancePairReduction
public import ThermalCrystals.GibbsShortRangeGreenTransfer
public import ThermalCrystals.GibbsExteriorSampling
public import ThermalCrystals.ForceBalancePeriodicProfile
public import ThermalCrystals.SpinDensityRegularity
public import ThermalCrystals.SpinForceIdentity
public import ThermalCrystals.FourierCoefficients

/-! # The long-range and the short-range part of the electron–electron force

The Green function of the supercell is, almost everywhere, the smeared kernel `symmetricSmearPair`
plus a short-range kernel minus its mean. The Coulomb energy plus the nuclear potential at
electron `i` is therefore the sum of the pair energies with these two kernels plus a function that
does not depend on the position of electron `i`. Such a function gives zero in the force balance
of electron `i`. So bounds of the forces of the two pair energies give a bound of the
electron–electron force.

Everything holds for the electrons with spin in a set `S`. A force identity that is true for every
wave function is true for its part in which electron `i` has its spin in `S`. -/

@[expose] public noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Interacting
open ForceBalance
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- For every set `S` of spins, the electron–electron force on the electrons with spin in `S` has
a density in `L^{3/2}`, with a bound uniform in the supercell. It is the force of the Coulomb
energy plus the nuclear potential `V` at the electron. For the set of both spins it is the force
on all electrons. -/
def UniformElectronicForce {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β)
    (V : Cell → ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ S : Finset (Fin 2),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ K ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        B.forceTerm m j t (fun i x => spinMark S i x * coulomb M l hl B.green x) +
        B.forceTerm m j t (fun i x => spinMark S i x * V (l • (x i).1)))
          (-((Λ.vol:ℂ) * coeff (electronic j) m))

/-- For every set `S` of spins, the force of the pair energy with the kernel `K l hl B` on the
electrons with spin in `S` has a density in `L^{3/2}`, with a uniform bound. -/
def UniformKernelPairForce {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β)
    (K : ∀ l (hl : 1 ≤ l), StateMixture M β l hl → Cell → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ S : Finset (Fin 2),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ C ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        B.forceTerm m j t (fun i x => spinMark S i x * electronPairEnergy M l (K l hl B) x))
          (-((Λ.vol:ℂ) * coeff (electronic j) m))

/-- The uniform bound for the long-range part, the pair energy with the smeared kernel. -/
def UniformLongPairForce {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β)
    (η : NeutralSmear) : Prop :=
  UniformKernelPairForce 𝒮 fun l hl B => symmetricSmearPair (Λ.supercell l hl) B.green η

/-- The uniform bound for the short-range part, the pair energy with the short-range kernel. -/
def UniformShortPairForce {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (𝒮 : StateFamily M β)
    (η : NeutralSmear) : Prop :=
  UniformKernelPairForce 𝒮 fun l hl _ => greenPeriodize (Λ.supercell l hl) (shortKernel η.profile)

/-! ### One wave function and one electron -/

section Column
variable {T : Lattice} {n : ℕ}

/-- The integrand of the function `W` in the force balance of electron `i`. -/
def forceIntegrand (u : SpaceSpinL2 T n) (i : Fin n) (j : Fin 3) (k : Fin 3 → ℤ)
    (W : SectorConfig n → ℝ) (x : SectorConfig n) : ℂ :=
  (W x:ℂ)*tagMode i k x*(I*(T.momentum 0 k j:ℂ)*(conj (u x)*u x) +
    conj (WeightedDerivatives.first T u i j x)*u x + conj (u x)*WeightedDerivatives.first T u i j x)

/-- The term of a function in the force balance is linear in the function, and it is zero for a
function `R` that does not depend on the position of electron `i`. -/
theorem force_integral_split {u : SpaceSpinL2 T n} (hu : sectorMemH1 T u) (i : Fin n) (j : Fin 3)
    (k : Fin 3 → ℤ) {Z Z₁ Z₂ R : SectorConfig n → ℝ}
    (split : ∀ᵐ x ∂fermionConfigMeasure T n, Z x = Z₁ x + Z₂ x + R x)
    (h₁ : MemLp (fun x => (Z₁ x:ℂ) * u x) 2 (fermionConfigMeasure T n))
    (h₂ : MemLp (fun x => (Z₂ x:ℂ) * u x) 2 (fermionConfigMeasure T n))
    (hR : MemLp (fun x => (R x:ℂ) * u x) 2 (fermionConfigMeasure T n))
    (still : ∀ s x, R (sectorDisplace T (sectorAxis i j s) x) = R x) :
    (∫ x, forceIntegrand u i j k Z x ∂fermionConfigMeasure T n) =
      (∫ x, forceIntegrand u i j k Z₁ x ∂fermionConfigMeasure T n) +
        ∫ x, forceIntegrand u i j k Z₂ x ∂fermionConfigMeasure T n := by
  have int {W : SectorConfig n → ℝ} (hW : MemLp (fun x => (W x:ℂ) * u x) 2 (fermionConfigMeasure T n)) :
      Integrable (forceIntegrand u i j k W) (fermionConfigMeasure T n) :=
    forceTerm_integrable u _ W hW i k _
  have zero : (∫ x, forceIntegrand u i j k R x ∂fermionConfigMeasure T n) = 0 :=
    spectator_force_zero T i j k u (hR.toLp _) hu R (MemLp.coeFn_toLp _)
      fun s => ae_of_all _ (still s)
  have e : (∫ x, forceIntegrand u i j k Z x ∂fermionConfigMeasure T n) =
      ∫ x, (forceIntegrand u i j k Z₁ x + forceIntegrand u i j k Z₂ x) + forceIntegrand u i j k R x
        ∂fermionConfigMeasure T n := by
    refine integral_congr_ae ?_
    filter_upwards [split] with x hx
    simp only [forceIntegrand, hx, ofReal_add]
    ring
  rw [e, integral_add (f := fun x => forceIntegrand u i j k Z₁ x + forceIntegrand u i j k Z₂ x)
    ((int h₁).add (int h₂)) (int hR), zero, add_zero, integral_add (int h₁) (int h₂)]

/-- A force identity that holds for every wave function also holds for the electrons with spin in
`S`. -/
theorem spin_force_identity (S : Finset (Fin 2)) (i : Fin n) (j : Fin 3) (k : Fin 3 → ℤ)
    {W g : SectorConfig n → ℝ}
    (all : ∀ u : SpaceSpinL2 T n, sectorMemH2 T u → (∫ x, forceIntegrand u i j k W x ∂fermionConfigMeasure T n) =
      -∫ x, (g x:ℂ)*tagMode i k x*(conj (u x)*u x) ∂fermionConfigMeasure T n)
    {u : SpaceSpinL2 T n} (hu : sectorMemH2 T u) :
    (∫ x, forceIntegrand u i j k (fun x => spinMark S i x * W x) x ∂fermionConfigMeasure T n) =
      -∫ x, ((spinMark S i x * g x:ℝ):ℂ)*tagMode i k x*(conj (u x)*u x) ∂fermionConfigMeasure T n := by
  have h := all (spinPart S i u) (spinPart_memH2 S i hu)
  have sq x : (spinMark S i x:ℂ) = 0 ∨ (spinMark S i x:ℂ) = 1 := by unfold spinMark; split_ifs <;> simp
  convert h using 1
  · refine integral_congr_ae ?_
    filter_upwards [spinPart_ae S i u, spinPart_ae S i (WeightedDerivatives.first T u i j)] with x h₁ h₂
    simp only [forceIntegrand, first_spinPart S i hu, h₁, h₂, map_mul, Complex.conj_ofReal, ofReal_mul]
    rcases sq x with h | h <;> rw [h] <;> simp
  · refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [spinPart_ae S i u] with x h₁
    simp only [h₁, map_mul, Complex.conj_ofReal, ofReal_mul]
    rcases sq x with h | h <;> rw [h] <;> simp

/-- If `W u` is square integrable, then so is its part with the spin of electron `i` in `S`. -/
theorem spinMark_mul_memLp (S : Finset (Fin 2)) (i : Fin n) {W : SectorConfig n → ℝ}
    {u : SpaceSpinL2 T n} (hW : MemLp (fun x => (W x:ℂ)*u x) 2 (fermionConfigMeasure T n)) :
    MemLp (fun x => ((spinMark S i x * W x:ℝ):ℂ)*u x) 2 (fermionConfigMeasure T n) := by
  have m : AEStronglyMeasurable (fun x => (spinMark S i x:ℂ)) (fermionConfigMeasure T n) :=
    (Complex.measurable_ofReal.comp (measurable_spinMark S i)).aestronglyMeasurable
  refine hW.of_le ((m.mul hW.aestronglyMeasurable).congr (ae_of_all _ fun x => ?_)) (ae_of_all _ fun x => ?_)
  · simp only [Pi.mul_apply, ofReal_mul, mul_assoc]
  · rw [ofReal_mul, mul_assoc, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    unfold spinMark; split_ifs <;> simp

end Column

/-! ### One mixture -/

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

theorem StateMixture.forceTerm_eq (B : StateMixture M β l hl) (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ)
    (W : Fin N → SectorConfig N → ℝ) : B.forceTerm m j t W =
      (((l:ℝ)^3)⁻¹ * B.weight t:ℝ) * ∑ i, ∫ x, forceIntegrand (B.ψ t) i j (l • (-m)) (W i) x
        ∂fermionConfigMeasure (Λ.supercell l hl) N := by
  simp only [StateMixture.forceTerm, forceIntegrand, folded_tag_momentum Λ l hl (-m)]

/-- If the periodic Green function is `G₁ + G₂ - c`, then the term of the Coulomb energy plus the
nuclear potential at the electron is the sum of the terms of the two pair energies, since the
remainder does not depend on the position of the electron. -/
theorem StateMixture.spin_row_split (B : StateMixture M β l hl) (S : Finset (Fin 2)) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (hG2 : MemLp G 2 μcell) {G₁ G₂ : Cell → ℝ} (c : ℝ)
    (split : B.green =ᵐ[μcell] fun θ => G₁ θ + G₂ θ - c) (hG₁ : Continuous G₁)
    (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ) :
    B.forceTerm m j t (fun i x => spinMark S i x * coulomb M l hl B.green x) +
      B.forceTerm m j t (fun i x => spinMark S i x * nuclear Λ M G (l • (x i).1)) =
    B.forceTerm m j t (fun i x => spinMark S i x * electronPairEnergy M l G₁ x) +
      B.forceTerm m j t (fun i x => spinMark S i x * electronPairEnergy M l G₂ x) := by
  classical
  by_cases ht : B.weight t = 0
  · simp [StateMixture.forceTerm, ht]
  let μ := fermionConfigMeasure (Λ.supercell l hl) N
  let u := B.ψ t
  let k := l • (-m)
  let V (i : Fin N) (x : SectorConfig N) : ℝ := nuclear Λ M G (l • (x i).1)
  let C := coulomb M l hl B.green
  let rest (i : Fin N) (x : SectorConfig N) : ℝ :=
    -(c * ∑ p : Fin N, ((Finset.Iio p).card : ℝ)) - ∑ p ∈ Finset.univ.erase i, V p x
  -- the identity at each configuration
  have point : ∀ᵐ x ∂μ, ∀ i, C x + V i x = electronPairEnergy M l G₁ x + electronPairEnergy M l G₂ x + rest i x := by
    filter_upwards [B.coulomb_ae_split hG, radial_kernel_arguments M l hl split] with x h₁ h₂ i
    have e₁ : electronPairEnergy M l B.green x = C x + ∑ p, V p x := by exact_mod_cast h₁
    have e₂ : electronPairEnergy M l B.green x = electronPairEnergy M l G₁ x +
        electronPairEnergy M l G₂ x - c * ∑ p : Fin N, ((Finset.Iio p).card : ℝ) := by
      simp only [electronPairEnergy, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_congr rfl fun q hq => h₂.1 p q (Finset.mem_Iio.mp hq)]
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_comm]
    have e₃ := Finset.add_sum_erase Finset.univ (fun p => V p x) (Finset.mem_univ i)
    simp only [rest]
    linarith
  -- every function times the wave function is square integrable
  have hV i : MemLp (fun x => (V i x:ℂ)*u x) 2 μ :=
    B.folded_complex_multiplier_column cap (nuclear_l2 Λ M hG2).ofReal ht i
  have hC : MemLp (fun x => (C x:ℂ)*u x) 2 μ := B.coulomb_column t
  have hE₁ : MemLp (fun x => (electronPairEnergy M l G₁ x:ℂ)*u x) 2 μ := by
    have ct : Continuous (fun x : SectorConfig N => (electronPairEnergy M l G₁ x:ℂ)) := by
      unfold electronPairEnergy; fun_prop
    obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn ct.continuousOn
    exact (Lp.memLp u).of_le_mul (ct.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hK x (Set.mem_univ x)) (norm_nonneg _))
  have hr i : MemLp (fun x => (rest i x:ℂ)*u x) 2 μ := by
    refine (((Lp.memLp u).const_mul ((-(c * ∑ p : Fin N, ((Finset.Iio p).card : ℝ)):ℝ):ℂ)).sub
      (memLp_finsetSum (Finset.univ.erase i) fun p _ => hV p)).ae_eq (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, rest, ofReal_sub, ofReal_sum, sub_mul, Finset.sum_mul]
  have hE₂ (i : Fin N) : MemLp (fun x => (electronPairEnergy M l G₂ x:ℂ)*u x) 2 μ := by
    refine (((hC.add (hV i)).sub hE₁).sub (hr i)).ae_eq ?_
    filter_upwards [point] with x hx
    have h : (C x:ℂ) + V i x = electronPairEnergy M l G₁ x + electronPairEnergy M l G₂ x + rest i x := by
      exact_mod_cast hx i
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination (u x) * h
  let s (i : Fin N) (W : SectorConfig N → ℝ) (x : SectorConfig N) := spinMark S i x * W x
  have each (i : Fin N) : (∫ x, forceIntegrand u i j k (s i C) x ∂μ) + (∫ x, forceIntegrand u i j k (s i (V i)) x ∂μ) =
      (∫ x, forceIntegrand u i j k (s i (electronPairEnergy M l G₁)) x ∂μ) +
        ∫ x, forceIntegrand u i j k (s i (electronPairEnergy M l G₂)) x ∂μ := by
    have hu : sectorMemH1 _ u := (B.graph t).memH1
    -- a displacement of electron `i` moves no other electron
    have still p (hp : p ≠ i) (r : ℝ) (x : SectorConfig N) :
        (sectorDisplace (Λ.supercell l hl) (sectorAxis i j r) x p).1 = (x p).1 := by
      have zero : toCell (toCoord (Λ.supercell l hl) (0:Phys)) = 0 := by
        ext c
        simp [toCell, toCoord, ← Pi.zero_def]
      simp only [sectorDisplace, sectorAxis, Pi.single_eq_of_ne hp, zero, zero_add]
    rw [← force_integral_split hu i j k (Z := s i fun x => C x + V i x) (R := s i fun _ => 0)
        (ae_of_all _ fun x => by simp only [s]; ring) (spinMark_mul_memLp S i hC) (spinMark_mul_memLp S i (hV i))
        (spinMark_mul_memLp S i (by simp)) fun r x => by simp [s],
      ← force_integral_split hu i j k (Z := s i fun x => C x + V i x) (R := s i (rest i))
        (point.mono fun x hx => by simp only [s, hx i]; ring) (spinMark_mul_memLp S i hE₁)
        (spinMark_mul_memLp S i (hE₂ i)) (spinMark_mul_memLp S i (hr i)) fun r x => ?_]
    have e : (∑ p ∈ Finset.univ.erase i, V p (sectorDisplace (Λ.supercell l hl) (sectorAxis i j r) x)) =
        ∑ p ∈ Finset.univ.erase i, V p x :=
      Finset.sum_congr rfl fun p hp => by simp only [V, still p (Finset.ne_of_mem_erase hp)]
    simp only [s, rest, e]
    rfl
  rw [B.forceTerm_eq, B.forceTerm_eq, B.forceTerm_eq, B.forceTerm_eq, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => each i)

/-- Uniform bounds of the long-range and the short-range part give the uniform bound of the
electron–electron force, for the nuclear potential of every periodic Green function. -/
theorem uniformElectronicForce_of_long_short {𝒮 : StateFamily M β}
    {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (hessian : UniformTaggedHessian 𝒮)
    (long : UniformLongPairForce 𝒮 η) (short : UniformShortPairForce 𝒮 η) :
    ∀ G : Cell → ℝ, IsPeriodicGreen Λ G → MemLp G 2 μcell →
      UniformElectronicForce 𝒮 (nuclear Λ M G) := by
  intro G hG hG2
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨K₁,h₁⟩ := long
  obtain ⟨K₂,h₂⟩ := short
  obtain ⟨U,_,reg⟩ := spin_density_of_intensive_hessian Λ M H
  refine ⟨K₁+K₂, ((hH.and h₁).and h₂).mono fun l h hl B hB S => ?_⟩
  let T := Λ.supercell l hl
  obtain ⟨summ,bd⟩ := h.1.1 hl B hB
  obtain ⟨D,_,ae,bound,_⟩ := reg B Finset.univ summ bd
  have cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U :=
    B.spinDensity_univ ▸ ae.mono fun x hx => hx ▸ (le_abs_self _).trans (bound x)
  obtain ⟨E₁,hE₁,b₁,r₁⟩ := h.1.2 hl B hB S
  obtain ⟨E₂,hE₂,b₂,r₂⟩ := h.2 hl B hB S
  have split : B.green =ᵐ[μcell] fun θ => symmetricSmearPair T B.green η θ +
      greenPeriodize T (shortKernel η.profile) θ - shortKernelMass η.profile / T.vol := by
    filter_upwards [green_smear_split hη B.green_eq] with θ hθ
    rw [hθ, symmetricSmearPair_eq_greenConvolution T B.green_eq η hη θ]
  have cont : Continuous (symmetricSmearPair T B.green η) :=
    continuous_of_isSmoothCell (ForceBalance.smooth_double_pair T B.green_eq η hη)
  refine ⟨fun j x => E₁ j x + E₂ j x, fun j => (hE₁ j).add (hE₂ j), ?_, fun m hm j => ?_⟩
  · calc _ ≤ ∑ j, (lpNorm (E₁ j) p₀ μcell + lpNorm (E₂ j) p₀ μcell) :=
          Finset.sum_le_sum fun j _ => lpNorm_add_le (hE₁ j) (by norm_num)
      _ ≤ K₁ + K₂ := by rw [Finset.sum_add_distrib]; linarith
  · rw [coeff_add_of_integrable ((hE₁ j).integrable (by norm_num))
      ((hE₂ j).integrable (by norm_num)), mul_add, neg_add]
    exact ((r₁ m hm j).add (r₂ m hm j)).congr_fun fun t => B.spin_row_split S cap hG hG2 _ split cont m j t

end ThermalCrystals.Interacting
