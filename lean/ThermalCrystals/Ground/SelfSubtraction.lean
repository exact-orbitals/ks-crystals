module

public import ThermalCrystals.Ground.SmearEnergyField
public import ThermalCrystals.NewtonShellLaw
public import ThermalCrystals.NewtonPoint
public import ThermalCrystals.GreenOffPole
public import ThermalCrystals.ForceBalanceShortForceBound

/-!
# Exact self subtraction

For almost every configuration of `n` electrons on a supercell torus the pair energy of the
periodic Green function is the smear energy plus the pair sum of the short kernel, up to two
constants that depend only on `n`:

`W_ee(X) = E_η(X) + ∑_{j<i} w_a(y_i - y_j) - (n/2) S_a(0) - m n(n-1)/2`.

* `GreenSplit S G η`: the almost everywhere split `G = S_a + w_a - m` of the Green function,
  with `S_a = symmetricSmearPair S G η`, `w_a = positiveShort S η` and
  `m = shortKernelMass η / |Ω|`.
* `greenSplit_of_greenSmear`: the split holds on every lattice, for every smear.
* `quasiMeasurePreserving_pair_difference`, `pairEnergy_congr_ae`,
  `aestronglyMeasurable_pairEnergy`: a Haar-null set of displacements is a null set of
  configurations of `n` particles, so pair sums of almost everywhere equal kernels agree almost
  everywhere, and the pair sum of an almost everywhere measurable kernel is almost everywhere
  measurable.
* `selfSubtraction`.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-- The almost everywhere Green split `G = S_a + w_a - m`, with `S_a = symmetricSmearPair S G η`
the smeared pair kernel, `w_a = positiveShort S η` the nonnegative representative of the
periodized short kernel, and `m = shortKernelMass η / |Ω|`. -/
def GreenSplit (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) : Prop :=
  G =ᵐ[μcell] fun θ =>
    symmetricSmearPair S G η θ + positiveShort S η θ - shortKernelMass η.profile / S.vol

/-- The Green split holds on every lattice and for every smear. -/
theorem greenSplit_of_greenSmear {a : ℝ} {η : NeutralSmear} (hη : GreenSmear a η.profile)
    {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) : GreenSplit S G η := by
  filter_upwards [green_smear_split hη hG,
    positiveShort_eq_ae S η hη] with θ hx hy
  simpa only [symmetricSmearPair_eq_greenConvolution S hG η hη, hy] using hx

/-! ### Null sets of displacements and null sets of configurations -/

section Transfer

variable {n : ℕ}

/-- Pair sums of two kernels that agree almost everywhere agree for almost every
configuration. -/
theorem pairEnergy_congr_ae (S : Lattice) (n : ℕ) {G H : Cell → ℝ} (h : G =ᵐ[μcell] H) :
    pairEnergy G =ᵐ[fermionConfigMeasure S n] pairEnergy H := by
  have hp (i j : Fin n) : ∀ᵐ x ∂fermionConfigMeasure S n, j < i →
      G ((x i).1 - (x j).1) = H ((x i).1 - (x j).1) := by
    by_cases hij : j < i
    · exact ((quasiMeasurePreserving_pair_difference S i j hij.ne).ae_eq_comp h).mono
        fun x hx _ => hx
    · exact ae_of_all _ fun _ h => (hij h).elim
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (hp i))] with x hx
  unfold pairEnergy
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    hx i j (Finset.mem_Iio.mp hj)

/-- The pair sum of an almost everywhere measurable kernel is an almost everywhere measurable
function of the configuration. -/
theorem aestronglyMeasurable_pairEnergy (S : Lattice) (n : ℕ) {k : Cell → ℝ}
    (hk : AEStronglyMeasurable k μcell) :
    AEStronglyMeasurable (pairEnergy k) (fermionConfigMeasure S n) := by
  have e : pairEnergy k =ᵐ[fermionConfigMeasure S n] pairEnergy (hk.mk k) :=
    pairEnergy_congr_ae S n hk.ae_eq_mk
  refine AEStronglyMeasurable.congr ?_ e.symm
  have hm : Measurable (hk.mk k) := hk.stronglyMeasurable_mk.measurable
  have : Measurable fun q : Fin n → Cell × Fin 2 => pairEnergy (hk.mk k) q := by
    unfold pairEnergy
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hm.comp (((measurable_pi_apply i).fst).sub ((measurable_pi_apply j).fst))
  exact this.aestronglyMeasurable

/-- The number of unordered pairs, as the pair sum of a constant. -/
private theorem pairSum_const (N : ℕ) (c : ℝ) :
    (∑ i : Fin N, ∑ _j ∈ Finset.Iio i, c) = (N : ℝ) * ((N : ℝ) - 1) / 2 * c := by
  simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ] at *
    rw [ih]
    ring

/-- The pair sum of `K + w - m` splits into the pair sums of `K` and `w` and the pair count. -/
theorem pairEnergy_split (K w : Cell → ℝ) (m : ℝ) (q : Fin n → Cell × Fin 2) :
    pairEnergy (fun θ => K θ + w θ - m) q =
      pairEnergy K q + pairEnergy w q - (n : ℝ) * ((n : ℝ) - 1) / 2 * m := by
  unfold pairEnergy
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [pairSum_const]

end Transfer

/-! ### Exact self subtraction -/

/-- **Exact self subtraction.** For almost every configuration,
`W_ee(X) = E_η(X) + ∑_{j<i} w_a(y_i - y_j) - (n/2) S_a(0) - m n(n-1)/2`, with
`m = shortKernelMass η / |Ω|`. The two constants depend on the configuration only through the
number of particles. -/
theorem selfSubtraction (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (hG : IsPeriodicGreen S G) (hs : GreenSplit S G η) (n : ℕ) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      pairEnergy G q =
        smearEnergy S G η q + pairEnergy (positiveShort S η) q
          - (n : ℝ) / 2 * symmetricSmearPair S G η 0
          - (n : ℝ) * ((n : ℝ) - 1) / 2 * (shortKernelMass η.profile / S.vol) := by
  filter_upwards [pairEnergy_congr_ae S n hs] with q hq
  rw [hq, pairEnergy_split, smearEnergy_eq_pairSum S G hG η n q]
  ring

end Transport

end ThermalCrystals.Ground
