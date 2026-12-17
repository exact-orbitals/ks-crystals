import ThermalCrystals.Ground.G2TopReceiverAngular
import ThermalCrystals.Ground.G2TopReceiverExchange
import ThermalCrystals.Ground.G1MixedShellSuccessor

/-! # Combining receiver rows before identifying the physical jet -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground
open ColumnEngine DyadicAssembly
open private g1_l2_add_mass from ThermalCrystals.Ground.G1MixedShellSuccessor
open private G2Top.sum_receiver_jet from ThermalCrystals.Ground.G2TopReceiverAngular

namespace G2Top

variable {K : Type*} [NormedAddCommGroup K]

/-- Independent joint representatives are allowed for each receiver word.
Only the base is prescribed, on the open product chart. -/
def ReceiverRows [NormedSpace ℝ K] (k : ℕ) (r s A : ℝ)
    (U : PartialWaveSpace k → Phys → K) : Prop :=
  let X := ball (0 : PartialWaveSpace k) r
  let Y := ball (0 : Phys) s
  ∃ P : List (Fin 3) → PartialWaveSpace k → Phys → K,
    (∀ᵐ x ∂volume.restrict X, IsHilbertSobolevJetOn Y 2 (fun v => P v x)) ∧
    (∀ᵐ x ∂volume.restrict X, ∀ᵐ y ∂volume.restrict Y, P [] x y = U x y) ∧
    ∀ v : List (Fin 3), v.length ≤ 2 →
    ∃ F : PartialWaveSpace k × Phys → K, MemLp F 2 volume ∧
      (∀ᵐ x ∂volume.restrict X, ∀ᵐ y ∂volume.restrict Y, F (x,y) = P v x y) ∧
      ∀ w : List (Fin (2*k+3)), w.length = k+2 →
        ∃ f : PartialWaveSpace k × Phys → K, MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ A ∧
        ∀ φ : PartialWaveSpace k × Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ X ×ˢ Y →
          (-1 : ℝ)^w.length • (∫ z, mixedTestDerivX w φ z • F z) = ∫ z, φ z • f z

theorem x_test {n : ℕ} (w : List (Fin n)) {φ : Space n × Phys → ℝ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (mixedTestDerivX w φ) ∧ HasCompactSupport (mixedTestDerivX w φ) ∧
    tsupport (mixedTestDerivX w φ) ⊆ tsupport φ := by
  induction w generalizing φ with
  | nil => exact ⟨hd,hc,Subset.rfl⟩
  | cons i w ih =>
    have h : ContDiff ℝ ∞ (dx i φ) :=
      (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    obtain ⟨ha,hb,hs⟩ := ih h (hc.fderiv_apply ℝ _)
    exact ⟨ha,hb,hs.trans (tsupport_fderiv_apply_subset ℝ _)⟩

private theorem pair_add [NormedSpace ℝ K] {n : ℕ} {F G : Space n × Phys → K}
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    {φ : Space n × Phys → ℝ} (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ z, φ z • (F z + G z)) = (∫ z, φ z • F z) + ∫ z, φ z • G z := by
  simp only [smul_add]
  exact integral_add
    ((hF.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc)
    ((hG.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc)

/-- Add the signed upper and promoted lower profiles. The cost is a
squared L² cost per ordered word, with no dependence on the value space. -/
theorem ReceiverRows.add [InnerProductSpace ℂ K] [CompleteSpace K]
    {k : ℕ} {r s A B : ℝ} {U V : PartialWaveSpace k → Phys → K}
    (hU : ReceiverRows k r s A U) (hV : ReceiverRows k r s B V) :
    ReceiverRows k r s (2*(A+B)) (fun x y => U x y + V x y) := by
  obtain ⟨P,hP,hp,p⟩ := hU
  obtain ⟨Q,hQ,hq,q⟩ := hV
  refine ⟨fun v x y => P v x y + Q v x y,?_,?_,?_⟩
  · filter_upwards [hP,hQ] with x hx hy
    let T := fun (i : Fin 2) v => if i = 0 then P v x else Q v x
    have ht (i : Fin 2) : IsHilbertSobolevJetOn (ball 0 s) 2 (T i) := by
      by_cases h : i = 0
      · simpa only [T,if_pos h] using hx
      · simpa only [T,if_neg h] using hy
    simpa [T,Fin.sum_univ_two] using G2Top.sum_receiver_jet (f := T) ht
  · filter_upwards [hp,hq] with x hx hy
    filter_upwards [hx,hy] with y hu hv
    exact congrArg₂ (· + ·) hu hv
  intro v hv
  obtain ⟨F,hF,hf₀,topF⟩ := p v hv
  obtain ⟨G,hG,hg₀,topG⟩ := q v hv
  refine ⟨fun z => F z + G z,hF.add hG,?_,?_⟩
  · filter_upwards [hf₀,hg₀] with x hx hy
    filter_upwards [hx,hy] with y hu hv'
    exact congrArg₂ (· + ·) hu hv'
  intro w hw
  obtain ⟨f,hf,hA,hf'⟩ := topF w hw
  obtain ⟨g,hg,hB,hg'⟩ := topG w hw
  refine ⟨fun z => f z + g z,hf.add hg,(g1_l2_add_mass hf hg).trans
    (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)),?_⟩
  intro φ hd hc hs
  obtain ⟨hd',hc',_⟩ := x_test w hd hc
  rw [pair_add hF hG hd' hc',smul_add,hf' φ hd hc hs,hg' φ hd hc hs,pair_add hf hg hd hc]

end G2Top
end ThermalCrystals.Ground
