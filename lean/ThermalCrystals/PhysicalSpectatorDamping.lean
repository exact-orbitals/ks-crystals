import ThermalCrystals.PhysicalSpectatorAnnihilator
import ThermalCrystals.SpectatorWeight
import Mathlib.MeasureTheory.Function.Holder

/-! # The physical spectator multiplier in the number-preserving transfer

The multiplier acts by the same fourth-power exponential on every spin row.
Its permutation invariance gives a contraction on the physical alternating
sector with exactly the original space-spin product measure.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.PhysicalSpectator

variable {S : Lattice} {n : ℕ}

private abbrev weightFun {n : ℕ} (ε : ℝ) (h : Phys → ℝ) (pos : Cell → Phys)
    (q : Fin n → Cell × Fin 2) : ℂ := spectatorWeight ε h (fun i => pos (q i).1)

private theorem weight_bound {ε : ℝ} (hε : 0 ≤ ε) (h : Phys → ℝ) (pos : Cell → Phys)
    (q : Fin n → Cell × Fin 2) : ‖weightFun ε h pos q‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, spectatorWeight, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
    (Finset.sum_nonneg fun _ _ => by positivity))

private theorem weight_mem {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) :
    MemLp (weightFun (n := n) ε h pos) ∞ (fermionConfigMeasure S n) := by
  apply memLp_top_of_bound _ 1 (ae_of_all _ (weight_bound hε h pos))
  unfold weightFun spectatorWeight
  exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
    (Finset.measurable_fun_sum _ (fun i _ => ((hh.comp hp).comp (measurable_fst.comp (measurable_pi_apply i))).pow_const 4))))).aestronglyMeasurable

private def ambientWeight (S : Lattice) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) :
    SpaceSpinL2 S n →L[ℂ] SpaceSpinL2 S n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (fermionConfigMeasure S n) ∞ 2 2
    ((weight_mem hε hh hp).toLp _)

private theorem ambientWeight_ae {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (g : SpaceSpinL2 S n) :
    ⇑(ambientWeight S n hε hh hp g) =ᵐ[fermionConfigMeasure S n] fun q => weightFun ε h pos q * g q := by
  let a := (weight_mem (S := S) (n := n) hε hh hp).toLp _
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) a g,
    (weight_mem (S := S) (n := n) hε hh hp).coeFn_toLp] with q h₁ h₂
  exact h₁.trans (congrArg (· * g q) h₂)

private theorem weight_perm {ε : ℝ} (h : Phys → ℝ) (pos : Cell → Phys)
    (σ : Equiv.Perm (Fin n)) (q : Fin n → Cell × Fin 2) :
    weightFun ε h pos (q ∘ σ) = weightFun ε h pos q := by
  have eqn := Equiv.sum_comp σ (fun i => h (pos (q i).1)^4)
  simp only [weightFun, spectatorWeight, Function.comp_apply, eqn]

private theorem ambientWeight_alternating {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (g : FermionSpace S n) :
    ambientWeight S n hε hh hp g.val ∈ FermionSpace S n := by
  let W := ambientWeight S n hε hh hp
  apply (mem_fermionSpace _).mpr
  intro σ
  have perm : MeasurePreserving (fun q : Fin n → Cell × Fin 2 => q ∘ σ)
      (fermionConfigMeasure S n) (fermionConfigMeasure S n) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  let c : ℂ := Equiv.Perm.sign σ
  have alt : fermionPerm S σ g.val = c • g.val := (mem_fermionSpace _).mp g.property σ
  have hg : ∀ᵐ q ∂fermionConfigMeasure S n, g.val (q ∘ σ) = c * g.val q := by
    have p := fermionPerm_apply_ae σ g.val
    rw [alt] at p
    exact p.symm.trans (Lp.coeFn_smul c g.val)
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae σ (W g.val), (perm.quasiMeasurePreserving.ae (ambientWeight_ae hε hh hp g.val)),
    hg, ambientWeight_ae hε hh hp g.val, Lp.coeFn_smul c (W g.val)] with q h₁ h₂ h₃ h₄ h₅
  change fermionPerm S σ (W g.val) q = W g.val (q ∘ σ) at h₁
  change W g.val (q ∘ σ) = weightFun ε h pos (q ∘ σ) * g.val (q ∘ σ) at h₂
  change (c • W g.val) q = c * W g.val q at h₅
  rw [h₁,h₂,weight_perm,h₃,h₅,h₄]
  ring

/-- The physical spectator weight on alternating kets in a specified chart. -/
def sectorDamping (S : Lattice) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ}
    (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) :
    FermionSpace S n →L[ℂ] FermionSpace S n :=
  ((ambientWeight S n hε hh hp).comp (FermionSpace S n).subtypeL).codRestrict _
    (ambientWeight_alternating hε hh hp)


/-- Representative of the physical multiplier in the original configuration law. -/
theorem sectorDamping_ae (S : Lattice) {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ}
    (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) (g : FermionSpace S n) :
    ⇑(sectorDamping S n hε hh hp g).val =ᵐ[fermionConfigMeasure S n]
      fun q => (spectatorWeight ε h (fun i => pos (q i).1) : ℂ) * g.val q :=
  ambientWeight_ae hε hh hp g.val

/-- Damping preserves the exact spin-count support of an input ket. -/
theorem sectorDamping_spinSector (S : Lattice) {n k : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ}
    (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) (g : FermionSpace S n)
    (hg : g.val ∈ SpinSector S n k) : (sectorDamping S n hε hh hp g).val ∈ SpinSector S n k := by
  refine (mem_spinSector _ _).mpr ⟨(sectorDamping S n hε hh hp g).property, ?_⟩
  filter_upwards [ambientWeight_ae hε hh hp g.val, ((mem_spinSector _ _).mp hg).2] with q hq hq' hk
  change ambientWeight S n hε hh hp g.val q = 0
  rw [hq, hq' hk, mul_zero]

theorem sectorDamping_norm_le (S : Lattice) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ}
    (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos) :
    ‖sectorDamping S n hε hh hp‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro g
  let a := (weight_mem (S := S) (n := n) hε hh hp).toLp _
  have hnorm : ‖a‖ ≤ 1 := by
    have bd := (weight_mem (S := S) (n := n) hε hh hp).coeFn_toLp.mono (fun q hq =>
      (congrArg norm hq).le.trans (weight_bound hε h pos q))
    simpa using Lp.norm_le_of_ae_bound (f := a) zero_le_one bd
  have bound := (ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := 2) a g.val
  rw [ContinuousLinearMap.opNorm_mul, one_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg g.val))

end ThermalCrystals.PhysicalSpectator
