module

public import ThermalCrystals.TaggedHessianKineticSum
public import ThermalCrystals.ForceBalanceSupercellBound
public import ThermalCrystals.ForceBalanceLongPairForce
public import ThermalCrystals.PairHessianOfWeighted
public import ThermalCrystals.WeightedTaggedHessianBound
public import ThermalCrystals.SpinDensityRegularity
public import ThermalCrystals.SpinForceIdentity
public import ThermalCrystals.TaggedHessianOfWeighted
public import ThermalCrystals.WeightedShellCanonicalTransfer

/-! # From three basic estimates to the signed equation of the density

Three estimates for a family of mixtures of eigenstates imply all others: detailed balance, the
exponential moment of the count of the electrons in a small ball, and the bound of the field energy
on bounded sets. They give in turn

* the bound of the second derivatives per primitive cell, also with a count weight
  (`BasicEstimates.weightedTaggedHessian`, `BasicEstimates.taggedHessian`);
* the bound of the electron–electron force (`BasicEstimates.electronicForce`);
* the bound of the density of the electrons with spin in any set and the equation
  `Δd = R - 4 V d` with a remainder `R` bounded in `L³` (`BasicEstimates.regular_density`).

The Gibbs states at one temperature satisfy the three estimates (`gibbs_basicEstimates`), and so do
the ground states (`Ground.ground_basicEstimates`). -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Complex
open scoped ENNReal
namespace ThermalCrystals.Interacting
open ForceBalance
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {𝒮 : StateFamily M β}

/-- The three estimates on which the regularity of the density rests. All bounds are uniform in the
supercell and in the state. -/
structure BasicEstimates (𝒮 : StateFamily M β) : Prop where
  /-- Detailed balance. -/
  balance : ∀ l hl, ∀ B ∈ 𝒮 l hl, B.DetailedBalance
  /-- The number of electrons in a small ball has an exponential moment. -/
  moment : CountExpMoment 𝒮
  /-- The expected field energy on every bounded set is bounded. -/
  field : LocalFieldBound 𝒮

namespace BasicEstimates

/-- The tagged Hessian weighted by a power of the number of nearby electrons is bounded per
primitive cell, for every power. -/
theorem weightedTaggedHessian (h : BasicEstimates 𝒮) (hβ : 0 < β) (m : ℕ) :
    WeightedTaggedHessian 𝒮 m :=
  weightedTaggedHessian_of_transfer h.moment h.field
    fun η _ hη => weightedShellTransfer_of_balance hβ h.balance m η hη

/-- **The tagged Hessian per primitive cell** is bounded. -/
theorem taggedHessian (h : BasicEstimates 𝒮) (hβ : 0 < β) : UniformTaggedHessian 𝒮 :=
  uniformTaggedHessian_of_weightedHessian (h.weightedTaggedHessian hβ 1)

/-- **The electronic force on the electrons with spin in a set `S`.** The Fourier coefficients of
the forces are those of a function in `L^(3/2)`, up to the sign, with a bound that depends neither
on the size of the supercell nor on `S`. -/
theorem electronicForce (h : BasicEstimates 𝒮) (hβ : 0 < β) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) (hG₂ : MemLp G 2 μcell) :
    UniformElectronicForce 𝒮 (nuclear Λ M G) := by
  obtain ⟨η,a,ha,_,collars⟩ := h.field 1 one_pos
  obtain ⟨c,hc,D,_,mom⟩ := h.moment a
  have hessian := h.taggedHessian hβ
  have long := uniformLongPairForce_of_collar η ha (collars _ (isCompact_closedBall (0:Phys) (2*a)))
    hessian hc fun l hl B hB z => mom B hB z
  exact uniformElectronicForce_of_long_short ha hessian long (uniformShortPairForce_of_majorant ha
    (uniformShortForceMajorant_of_weightedHessian le_rfl (h.weightedTaggedHessian hβ 1) ha)) G hG hG₂

/-- **The signed equation.** In every large supercell the density of the electrons with spin in `S`
is bounded, and its Laplacian plus `4 V` times the density is bounded in `L³`, where `V` is the
nuclear potential. -/
theorem regular_density (h : BasicEstimates 𝒮) (hβ : 0 < β) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) (hG₂ : MemLp G 2 μcell) :
    ∃ U K : ℝ, ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l), ∀ B ∈ 𝒮 l hl, ∀ S : Finset (Fin 2),
      (∀ᵐ x ∂μcell, B.spinDensity S x ≤ U) ∧
      ∃ R : Cell → ℝ, MemLp R 3 μcell ∧ eLpNorm R 3 μcell ≤ ENNReal.ofReal K ∧
        IsLaplacian Λ (B.spinDensity S)
          (fun x => R x - 4 * nuclear Λ M G x * B.spinDensity S x) := by
  have hV := nuclear_l2 Λ M hG₂
  have hessian := h.taggedHessian hβ
  obtain ⟨Ks,hs⟩ := uniformSpinStress_of_hessian hessian
  obtain ⟨Ke,he⟩ := h.electronicForce hβ hG hG₂
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨U,Kn,reg⟩ := spin_nuclear_force_of_intensive_hessian Λ M H hV
  refine ⟨U, 4*U*(∫ x, |nuclear Λ M G x| ∂μcell) +
    (fourier_h1_lpNorm_six.choose*Real.sqrt (7*BottomLower.groundPoincareConst Λ+(kinCoercConst Λ)⁻¹))*
      (4*(Ks + Ke + ∑ _j : Fin 3, Kn)), ?_⟩
  filter_upwards [hH, hs, he] with l h₁ h₂ h₃ hl B hB S
  obtain ⟨summ,bd⟩ := h₁ hl B hB
  obtain ⟨hd,cap,force⟩ := reg B S summ bd
  obtain ⟨s,hs,sb,st⟩ := h₂ hl B hB S
  obtain ⟨e,he,eb,et⟩ := h₃ hl B hB S
  have cap' : ∀ᵐ x ∂μcell, B.spinDensity S x ≤ U := cap.mono fun x hx => (le_abs_self _).trans hx
  have bounded : MemLp (B.spinDensity S) ∞ μcell :=
    .of_bound (B.measurable_spinDensity S).aestronglyMeasurable U cap
  have source_bound : (∑ j, (lpNorm (s j) p₀ μcell + lpNorm (e j) p₀ μcell +
      lpNorm (fun x => (nuclear Λ M G x:ℂ)*Quotient.covGrad Λ 0 hd j x) p₀ μcell)) ≤
      Ks + Ke + ∑ _j : Fin 3, Kn := by
    simp only [Finset.sum_add_distrib]
    exact add_le_add (add_le_add sb eb) (Finset.sum_le_sum fun j _ => (force j).2)
  exact ⟨cap', remainder_of_mean_bound Λ hV bounded
    (remainderMean_supercell_bound Λ hV bounded cap s e _ hs he (fun j => (force j).1) source_bound
      fun m hm j => B.measured_signed_spin_mode S cap' (B.kinetic_summable_of_hessian summ) hd hV
        m j _ _ (st m hm j) (et m hm j))⟩

end BasicEstimates

end ThermalCrystals.Interacting
