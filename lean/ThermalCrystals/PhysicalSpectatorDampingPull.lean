import ThermalCrystals.PhysicalSpectatorGibbsReadout
import ThermalCrystals.PhysicalSpectatorMixedRemoval

/-! # Moving a probability probe through the actual spectator damping

The probe is supported where the cutoff equals one. Removing that orbital
from the damped state produces precisely an additional factor exp(-ε).
Combined with antisymmetry this moves its annihilator to the right of the
donor, directly to the measured Gibbs state.
-/
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Tag := Cell × Fin 2
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

theorem damping_symmetric (S : Lattice) {n : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (z w : FermionSpace S n) :
    inner ℂ (sectorDamping S n he hh hp z) w = inner ℂ z (sectorDamping S n he hh hp w) := by
  change inner ℂ (sectorDamping S n he hh hp z).val w.val = inner ℂ z.val (sectorDamping S n he hh hp w).val
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sectorDamping_ae S he hh hp z,sectorDamping_ae S he hh hp w] with q hz hw
  rw [hz,hw]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

private theorem local_weight_pair {n : ℕ} (ε : ℝ) (h : Phys → ℝ) (x : Fin (n+1) → Phys)
    (a b c : ℂ) (support : h (x 0) ≠ 1 → a = 0) :
    inner ℂ (a*b) ((spectatorWeight ε h x : ℂ)*c) =
      (Real.exp (-ε) : ℂ)*inner ℂ (a*((spectatorWeight ε h (x ∘ Fin.succ) : ℂ)*b)) c := by
  by_cases hc : h (x 0) = 1
  · have weight : spectatorWeight ε h x = Real.exp (-ε)*spectatorWeight ε h (x ∘ Fin.succ) := by
      simp only [spectatorWeight,Fin.sum_univ_succ,hc,one_pow,← Real.exp_add,Function.comp_apply]
      congr 1; ring
    rw [weight]
    simp only [RCLike.inner_apply,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
    ring
  · rw [support hc,zero_mul,zero_mul,inner_zero_left,inner_zero_left,mul_zero]

private theorem head_ae (S : Lattice) {n : ℕ} {P : Tag → Prop} (hp : ∀ᵐ t ∂spaceSpinMeasure S, P t) :
    ∀ᵐ q ∂fermionConfigMeasure S (n+1), P (q 0) :=
  (Measure.quasiMeasurePreserving_fst.comp (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))).quasiMeasurePreserving).ae hp

private theorem tail_ae (S : Lattice) {n : ℕ} {P : (Fin n → Tag) → Prop} (hp : ∀ᵐ x ∂fermionConfigMeasure S n, P x) :
    ∀ᵐ q ∂fermionConfigMeasure S (n+1), P (q ∘ Fin.succ) :=
  (Measure.quasiMeasurePreserving_snd.comp (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => spaceSpinMeasure S) (0 : Fin (n+1))).quasiMeasurePreserving).ae hp

private theorem pull_integral (S : Lattice) {n : ℕ} (V W ψ v : SpaceSpinL2 S n) (c : ℂ)
    (heq : ∀ᵐ q ∂fermionConfigMeasure S n, inner ℂ (V q) (ψ q) = c*inner ℂ (W q) (v q)) :
    inner ℂ V ψ = c*inner ℂ W v := by
  change (∫ q, inner ℂ (V q) (ψ q) ∂fermionConfigMeasure S n) =
    c*(∫ q, inner ℂ (W q) (v q) ∂fermionConfigMeasure S n)
  rw [← integral_const_mul]
  exact integral_congr_ae heq

private theorem integral_rows {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v w jψ ψ f z jz a b : α → ℂ) (c : ℂ)
    (hv : v =ᵐ[μ] fun q => f q*z q)
    (hc : jψ =ᵐ[μ] fun q => a q*ψ q)
    (hw : w =ᵐ[μ] fun q => f q*jz q)
    (hj : jz =ᵐ[μ] fun q => b q*z q)
    (hr : ∀ᵐ q ∂μ, inner ℂ (f q*z q) (a q*ψ q) = c*inner ℂ (f q*(b q*z q)) (ψ q)) :
    ∀ᵐ q ∂μ, inner ℂ (v q) (jψ q) = c*inner ℂ (w q) (ψ q) := by
  filter_upwards [hv,hc,hw,hj,hr] with q eqv eqc eqw eqj eqr
  rw [eqv,eqc,eqw,eqj]
  exact eqr

private theorem insertion_damping_pair (S : Lattice) {n : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (f : Mode S) (plateau : ∀ᵐ t ∂spaceSpinMeasure S, h (pos t.1) ≠ 1 → f t = 0)
    (z : FermionSpace S n) (ψ : FermionSpace S (n+1)) :
    inner ℂ (insertMode S n f z.val) (sectorDamping S (n+1) he hh hp ψ).val =
      (Real.exp (-ε) : ℂ) * inner ℂ (insertMode S n f (sectorDamping S n he hh hp z).val) ψ.val := by
  let V := insertMode S n f z.val
  let D := sectorDamping S n he hh hp z
  let W := insertMode S n f D.val
  let A := sectorDamping S (n+1) he hh hp ψ
  let x (q : Fin (n+1) → Tag) i := pos (q i).1
  let valF (q : Fin (n+1) → Tag) := f (q 0)
  let valZ (q : Fin (n+1) → Tag) := z.val (q ∘ Fin.succ)
  let valD (q : Fin (n+1) → Tag) := D.val (q ∘ Fin.succ)
  let a (q : Fin (n+1) → Tag) : ℂ := spectatorWeight ε h (x q)
  let b (q : Fin (n+1) → Tag) : ℂ := spectatorWeight ε h (x q ∘ Fin.succ)
  have hd : valD =ᵐ[fermionConfigMeasure S (n+1)] fun q => b q*valZ q := tail_ae S (sectorDamping_ae S he hh hp z)
  have pr : ∀ᵐ q ∂fermionConfigMeasure S (n+1), inner ℂ (valF q*valZ q) (a q*ψ.val q) =
      (Real.exp (-ε) : ℂ)*inner ℂ (valF q*(b q*valZ q)) (ψ.val q) :=
    (head_ae S plateau).mono fun q hq => local_weight_pair ε h (x q) (valF q) (valZ q) (ψ.val q) hq
  exact pull_integral S V W A.val ψ.val _ (integral_rows V W A.val ψ.val valF valZ valD a b _
    (insertMode_ae S f z.val) (sectorDamping_ae S he hh hp ψ) (insertMode_ae S f D.val) hd pr)

theorem annihilate_damping (S : Lattice) {n : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (f : Mode S) (plateau : ∀ᵐ t ∂spaceSpinMeasure S, h (pos t.1) ≠ 1 → f t = 0)
    (ψ : FermionSpace S (n+1)) :
    (createMode f).adjoint (sectorDamping S (n+1) he hh hp ψ) =
      (Real.exp (-ε) : ℂ) • sectorDamping S n he hh hp ((createMode f).adjoint ψ) := by
  apply ext_inner_left ℂ
  intro z
  have right := damping_symmetric S he hh hp z ((createMode f).adjoint ψ)
  change inner ℂ z.val ((createMode f).adjoint (sectorDamping S (n+1) he hh hp ψ)).val =
    inner ℂ z.val ((Real.exp (-ε) : ℂ) • (sectorDamping S n he hh hp ((createMode f).adjoint ψ)).val)
  rw [createMode_adjoint_val,inner_smul_right,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    insertion_damping_pair S he hh hp f plateau z ψ]
  change _ = _ * inner ℂ z (sectorDamping S n he hh hp ((createMode f).adjoint ψ))
  rw [← right]
  change _ = _ * inner ℂ (sectorDamping S n he hh hp z).val ((createMode f).adjoint ψ).val
  rw [createMode_adjoint_val,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,mul_left_comm]

/-- The only unbounded-in-radius orbital is the annihilator applied directly
to the original state, after factoring the plateau and the normalized donor. -/
theorem damped_exchange_norm_le (S : Lattice) {n : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (f u : Mode S) (unit : ‖u‖ = 1) (plateau : ∀ᵐ t ∂spaceSpinMeasure S, h (pos t.1) ≠ 1 → f t = 0)
    (ψ : FermionSpace S (n+2)) :
    ‖(createMode f).adjoint (sectorDamping S (n+1) he hh hp ((createMode u).adjoint ψ))‖ ≤
      Real.exp (-ε) * ‖(createMode f).adjoint ψ‖ := by
  let D := sectorDamping S n he hh hp
  let A := (createMode (n := n) u).adjoint
  let z := (createMode (n := n+1) f).adjoint ψ
  have scalar (v : SpaceSpinL2 S n) : ‖(Real.exp (-ε) : ℂ) • (-v)‖ = Real.exp (-ε)*‖v‖ := by
    rw [norm_smul (Real.exp (-ε) : ℂ) (-v),Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,norm_neg v]
  have identity := annihilate_damping S he hh hp f plateau ((createMode u).adjoint ψ)
  rw [fermion_annihilation_anticommute S f u ψ,map_neg] at identity
  rw [identity]
  change ‖(Real.exp (-ε) : ℂ) • (-(D (A z)).val)‖ ≤ Real.exp (-ε) * ‖z‖
  rw [scalar]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have cap : ‖A‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact (createMode_norm_le u).trans_eq unit
  exact (D.le_opNorm _).trans ((mul_le_mul_of_nonneg_right (sectorDamping_norm_le S n he hh hp) (norm_nonneg _)).trans
    ((one_mul _).le.trans ((A.le_opNorm _).trans ((mul_le_mul_of_nonneg_right cap (norm_nonneg _)).trans_eq (one_mul _)))))

end ThermalCrystals.PhysicalSpectator
