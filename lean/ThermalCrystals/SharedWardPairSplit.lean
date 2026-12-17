import ThermalCrystals.SharedWardPairReduction
import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.GibbsExteriorSampling
import ThermalCrystals.SharedWardPeriodicProfile

/-! # Splitting the pair force into its long and short parts

The supercell Green function is, almost everywhere, the doubly smeared pair
kernel `symmetricSmearPair` plus the periodized short Newton defect minus its
mean (`green_smear_split`). The pair energy splits the same way at almost
every configuration. Each part acts on every Gibbs column in `L²`, and a
constant multiplier has zero Ward row. Hence the Ward row of the pair energy
is the sum of the long and the short rows, and a uniform force for each part
gives the uniform pair force. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- Uniform force for the Ward rows of the pair energy with a given kernel
family `K l hl B` (one kernel per Gibbs cell). -/
def UniformKernelPairForce (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ)
    (K : ∀ l (hl : 1 ≤ l), GibbsCell M β l hl → Cell → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ electronic : Fin 3 → Cell → ℂ, (∀ j, MemLp (electronic j) p₀ μcell) ∧
      (∑ j, lpNorm (electronic j) p₀ μcell) ≤ C ∧
      ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ j, HasSum (fun t =>
        B.wardLevelRow m j t (fun _ => electronPairEnergy M l (K l hl B)))
          (-((Λ.vol:ℂ) * coeff (electronic j) m))

/-- The long part: the pair energy of the doubly smeared periodic kernel. -/
def UniformLongPairForce (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (η : NeutralSmear) : Prop :=
  UniformKernelPairForce Λ M β fun l hl B => symmetricSmearPair (Λ.supercell l hl) B.green η

/-- The short part: the pair energy of the periodized short Newton defect. -/
def UniformShortPairForce (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (η : NeutralSmear) : Prop :=
  UniformKernelPairForce Λ M β fun l hl _ => greenPeriodize (Λ.supercell l hl) (shortKernel η.profile)

variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- A constant multiplier has zero Ward row on every column. -/
theorem constant_ward_zero {T : Lattice} {n : ℕ} (u : SpaceSpinL2 T n) (hu : sectorMemH1 T u)
    (c : ℝ) (i : Fin n) (j : Fin 3) (k : Fin 3 → ℤ) :
    (∫ x, ((fun _ => c) x : ℂ)*tagMode i k x*(I*(T.momentum 0 k j:ℂ)*(conj (u x)*u x) +
      conj (WardPilot.first T u i j x)*u x + conj (u x)*WardPilot.first T u i j x)
      ∂fermionConfigMeasure T n) = 0 := by
  have rep : ∀ᵐ x ∂fermionConfigMeasure T n, ((c:ℂ) • u) x = ((fun _ => c) x : ℂ) * u x :=
    (Lp.coeFn_smul (c:ℂ) u).mono fun x hx => by rw [hx]; rfl
  exact spectator_force_zero T i j k u ((c:ℂ) • u) hu (fun _ => c) rep (fun _ => ae_of_all _ fun _ => rfl)

/-- Linear splitting of one Ward integrand. -/
theorem ward_integral_split {T : Lattice} {n : ℕ} (u : SpaceSpinL2 T n) (hu : sectorMemH1 T u)
    (Z Z₁ Z₂ : SectorConfig n → ℝ) (c : ℝ)
    (split : ∀ᵐ x ∂fermionConfigMeasure T n, Z x = Z₁ x + Z₂ x + c)
    (h₁ : MemLp (fun x => (Z₁ x:ℂ) * u x) 2 (fermionConfigMeasure T n))
    (h₂ : MemLp (fun x => (Z₂ x:ℂ) * u x) 2 (fermionConfigMeasure T n))
    (i : Fin n) (j : Fin 3) (k : Fin 3 → ℤ) :
    let A (W : SectorConfig n → ℝ) := ∫ x, (W x : ℂ)*tagMode i k x*(I*(T.momentum 0 k j:ℂ)*(conj (u x)*u x) +
      conj (WardPilot.first T u i j x)*u x + conj (u x)*WardPilot.first T u i j x)
      ∂fermionConfigMeasure T n
    A Z = A Z₁ + A Z₂ := by
  intro A
  let a := I*(T.momentum 0 k j:ℂ)
  let D := WardPilot.first T u i j
  have i₁ := ward_row_integrable u D Z₁ h₁ i k a
  have i₂ := ward_row_integrable u D Z₂ h₂ i k a
  have hc : MemLp (fun x => ((fun _ => c) x:ℂ) * u x) 2 (fermionConfigMeasure T n) :=
    (Lp.memLp u).const_mul (c:ℂ)
  have i₃ := ward_row_integrable u D (fun _ => c) hc i k a
  have z := constant_ward_zero u hu c i j k
  let F (W : SectorConfig n → ℝ) (x : SectorConfig n) := (W x : ℂ)*tagMode i k x*(a*(conj (u x)*u x) +
      conj (D x)*u x + conj (u x)*D x)
  have e : A Z = ∫ x, (F Z₁ x + F Z₂ x) + F (fun _ => c) x ∂fermionConfigMeasure T n := by
    apply integral_congr_ae
    filter_upwards [split] with x hx
    simp only [F, hx, Complex.ofReal_add]
    ring
  have i₁₂ : Integrable (fun x => F Z₁ x + F Z₂ x) (fermionConfigMeasure T n) := i₁.add i₂
  rw [e, integral_add i₁₂ i₃, integral_add i₁ i₂]
  change _ + _ + ∫ x, F (fun _ => c) x ∂fermionConfigMeasure T n = _
  rw [show (∫ x, F (fun _ => c) x ∂fermionConfigMeasure T n) = 0 from z, add_zero]

/-- Per-level splitting of the Ward row of the pair energy. -/
theorem GibbsCell.ward_row_split (B : GibbsCell M β l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U) {G₁ G₂ : Cell → ℝ} (c : ℝ)
    (split : B.green =ᵐ[μcell] fun θ => G₁ θ + G₂ θ - c)
    (bounded : ∃ C, ∀ θ, |G₁ θ| ≤ C) (hG₁ : Measurable G₁)
    (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ) :
    B.wardLevelRow m j t (fun _ => electronPairEnergy M l B.green) =
      B.wardLevelRow m j t (fun _ => electronPairEnergy M l G₁) +
      B.wardLevelRow m j t (fun _ => electronPairEnergy M l G₂) := by
  classical
  let T := L.supercell l hl
  let μ := fermionConfigMeasure T N
  let u := B.ψ t
  have hu : sectorMemH1 T u := (B.graph t).memH1
  let npairs : ℝ := ∑ i : Fin N, ((Finset.Iio i).card : ℝ)
  have sampled : ∀ᵐ x ∂μ, (∀ i j : Fin N, j < i → B.green ((x i).1-(x j).1) =
      G₁ ((x i).1-(x j).1) + G₂ ((x i).1-(x j).1) - c) ∧ _ := radial_kernel_arguments M l hl split
  have hsplit : ∀ᵐ x ∂μ, electronPairEnergy M l B.green x =
      electronPairEnergy M l G₁ x + electronPairEnergy M l G₂ x + (-(c*npairs)) := by
    filter_upwards [sampled] with x hx
    have e (i : Fin N) (j : Fin N) (h : j ∈ Finset.Iio i) :
        B.green ((x i).1-(x j).1) = G₁ ((x i).1-(x j).1) + G₂ ((x i).1-(x j).1) - c :=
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
  have hpair : MemLp (fun x => (electronPairEnergy M l B.green x:ℂ) * u x) 2 μ := by
    obtain ⟨G,hG,hG2,_⟩ := periodicGreen_exists L
    have hsum : MemLp (fun x => (coulomb M l hl B.green x : ℂ) * u x +
        ∑ i' : Fin N, (nuclear L M G (l • (x i').1) : ℂ) * u x) 2 μ := by
      refine (B.coulomb_column t).add (memLp_finsetSum _ fun i' _ => ?_)
      exact B.folded_complex_multiplier_column cap (nuclear_l2 L M hG2).ofReal t i'
    apply hsum.ae_eq
    filter_upwards [B.coulomb_ae_split hG] with x hx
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
  simp only [GibbsCell.wardLevelRow]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => each i

end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- **Long plus short.** With Newton's laws (the inputs of `green_smear_split`)
and the intensive Hessian (for the density ceiling), uniform forces for the
long doubly smeared pair energy and for the periodized short Newton defect give
the uniform electron–electron pair force. -/
theorem uniformPairForce_of_long_short {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hN : NewtonEnclosedMassLaw) (hP : NewtonPotentialPoisson)
    {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (hessian : UniformTaggedHessian Λ M β)
    (long : UniformLongPairForce Λ M β η) (short : UniformShortPairForce Λ M β η) :
    UniformPairForce Λ M β := by
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨K₁,h₁⟩ := long
  obtain ⟨K₂,h₂⟩ := short
  obtain ⟨U,_,reg⟩ := folded_density_of_intensive_hessian Λ M H
  refine ⟨K₁+K₂, ((hH.and h₁).and h₂).mono fun l h hl B => ?_⟩
  let S := Λ.supercell l hl
  obtain ⟨summ,bd⟩ := h.1.1 hl B
  obtain ⟨D,_,ae,bound,_⟩ := reg B summ bd
  have cap : ∀ᵐ x ∂μcell, B.primitiveDensity x ≤ U :=
    ae.mono fun x hx => hx ▸ (le_abs_self _).trans (bound x)
  obtain ⟨E₁,hE₁,b₁,r₁⟩ := h.1.2 hl B
  obtain ⟨E₂,hE₂,b₂,r₂⟩ := h.2 hl B
  have split : B.green =ᵐ[μcell] fun θ => symmetricSmearPair S B.green η θ +
      greenPeriodize S (shortKernel η.profile) θ - shortKernelMass η.profile / S.vol := by
    filter_upwards [green_smear_split hN hP hη B.green_eq] with θ hθ
    rw [hθ, symmetricSmearPair_eq_greenPhysicalConvolution S B.green_eq η hη θ]
  have cont : Continuous (symmetricSmearPair S B.green η) :=
    continuous_of_isSmoothCell (SharedWard.smooth_double_pair S B.green_eq η hη)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  have bounded : ∃ C, ∀ θ, |symmetricSmearPair S B.green η θ| ≤ C :=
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
      exact B.ward_row_split cap _ split bounded cont.measurable m j t
    · ring

end ThermalCrystals.PhysicalBoundary
