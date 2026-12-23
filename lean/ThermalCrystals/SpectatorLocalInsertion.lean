module

public import ThermalCrystals.ElectronCount
public import ThermalCrystals.L2Norm

/-!
# Insertion of an electron in a bounded region

The orbital of the inserted electron may depend on the positions of the other electrons. The norm
after antisymmetrization is bounded by the number of electrons in the region, uniformly in the
total number of electrons. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting
/-- One if electron `i` lies in `U` and zero otherwise. -/
private def flag {N : ℕ} (U : Set Cell) (i : Fin N) (q : SectorConfig N) : ℝ :=
  U.indicator (fun _ => (1:ℝ)) (q i).1

private theorem count_sum {N : ℕ} (U : Set Cell) (q : SectorConfig N) :
    electronCount U q = ∑ i, flag U i q := by
  classical
  simp only [electronCount,Finset.card_filter,Nat.cast_sum,flag,Set.indicator_apply]
  simp

private theorem flag_bounds {N : ℕ} (U : Set Cell) (i : Fin N) (q : SectorConfig N) :
    0 ≤ flag U i q ∧ flag U i q ≤ electronCount U q := by
  have positive (j : Fin N) : 0 ≤ flag U j q := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  exact ⟨positive i, (Finset.single_le_sum (fun j _ => positive j) (Finset.mem_univ i)).trans_eq (count_sum U q).symm⟩

private theorem weighted_integrable (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N) {g : SectorConfig N → ℝ}
    (hg : Measurable g) (C : ℝ) (bound : ∀ q, 0 ≤ g q ∧ g q ≤ C) :
    Integrable (fun q => g q * ‖u q‖^2) (fermionConfigMeasure S N) := by
  have sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  exact (sq.const_mul C).mono' (hg.aestronglyMeasurable.mul sq.aestronglyMeasurable)
    (ae_of_all _ fun q => by simpa only [Real.norm_of_nonneg (mul_nonneg (bound q).1 (sq_nonneg _))]
      using mul_le_mul_of_nonneg_right (bound q).2 (sq_nonneg ‖u q‖))

/-- One divided by the number of electrons in `U`, if electron `i` lies in `U`, and zero
otherwise. -/
private def share {N : ℕ} (U : Set Cell) (i : Fin N) (q : SectorConfig N) : ℝ := flag U i q / electronCount U q

private theorem share_integrable (S : Lattice) {N : ℕ} {U : Set Cell} (hU : MeasurableSet U)
    (u : SpaceSpinL2 S N) (i : Fin N) : Integrable (fun q => share U i q * ‖u q‖^2) (fermionConfigMeasure S N) := by
  refine weighted_integrable S u ?_ 1 ?_
  · exact ((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))).div (measurable_electronCount hU)
  · intro q
    obtain ⟨ha,hb⟩ := flag_bounds U i q
    exact ⟨div_nonneg ha (ha.trans hb),div_le_one_of_le₀ hb (ha.trans hb)⟩

private theorem tagged_share (S : Lattice) {n : ℕ} {U : Set Cell} (hU : MeasurableSet U)
    (z : FermionSpace S (n+1)) :
    (n+1 : ℝ) * (∫ q, share U 0 q * ‖z.val q‖^2 ∂fermionConfigMeasure S (n+1)) ≤ ‖z‖^2 := by
  let μ := fermionConfigMeasure S (n+1)
  let F (i : Fin (n+1)) (q : SectorConfig (n+1)) := share U i q * ‖z.val q‖^2
  have equal (i : Fin (n+1)) : ∫ q, F i q ∂μ = ∫ q, F 0 q ∂μ := by
    let σ := Equiv.swap (0 : Fin (n+1)) i
    have move := measurePreserving_arrowCongr' (fun _ : Fin (n+1) => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
    rw [← move.integral_comp' (F 0)]
    apply integral_congr_ae
    have perm := fermionPerm_apply_ae σ z.val
    rw [(mem_fermionSpace _).mp z.property σ] at perm
    filter_upwards [perm.symm.trans (Lp.coeFn_smul ((Equiv.Perm.sign σ : ℤ):ℂ) z.val)] with q eqn
    change z.val (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ):ℂ)*z.val q at eqn
    change F i q = F 0 (q ∘ σ)
    have countEq : electronCount U (q ∘ σ) = electronCount U q := by
      rw [count_sum,count_sum]; exact Equiv.sum_comp σ (fun j => flag U j q)
    simp only [F,share,countEq,flag,Function.comp_apply,show σ 0 = i from Equiv.swap_apply_left ..,eqn,norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have bound (q : SectorConfig (n+1)) : ∑ i, F i q ≤ ‖z.val q‖^2 := by
    simp only [F,share,← Finset.sum_mul,← Finset.sum_div,← count_sum]
    by_cases hc : electronCount U q = 0
    · simp [hc]
    · simp [hc]
  change (n+1 : ℝ) * (∫ q, F 0 q ∂μ) ≤ _
  calc
    _ = ∑ i, ∫ q, F i q ∂μ := by simp [equal,nsmul_eq_mul]
    _ = ∫ q, ∑ i, F i q ∂μ := (integral_finsetSum _ (fun i _ => share_integrable S hU z.val i)).symm
    _ ≤ ∫ q, ‖z.val q‖^2 ∂μ := integral_mono (integrable_finsetSum _ (fun i _ => share_integrable S hU z.val i))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z.val)).1 (Lp.memLp z.val)) bound
    _ = _ := integral_norm_sq_Lp z.val

private theorem scalar_insertion (d m a b : ℝ) (hm : 0 < m) :
    2*d*(a*b) ≤ d^2*(1/m*a^2)+m*b^2 := by
  apply le_of_mul_le_mul_right (a := m) _ hm
  field_simp
  nlinarith [sq_nonneg (d*a-m*b)]

/-- If `F` vanishes unless electron `0` lies in `U`, then `n+1` times the squared norm of its
antisymmetric part is at most the integral of `|F|²` times the number of electrons in `U`. -/
theorem local_insertion_norm_sq_le (S : Lattice) {n : ℕ} {U : Set Cell} (hU : MeasurableSet U)
    (F : SpaceSpinL2 S (n+1)) (support : ∀ᵐ q ∂fermionConfigMeasure S (n+1), (q 0).1 ∉ U → F q = 0) :
    (n+1 : ℝ) * ‖(FermionSpace S (n+1)).orthogonalProjectionOnto F‖^2 ≤
      ∫ q, electronCount U q * ‖F q‖^2 ∂fermionConfigMeasure S (n+1) := by
  classical
  let d : ℝ := n+1
  let μ := fermionConfigMeasure S (n+1)
  let z := (FermionSpace S (n+1)).orthogonalProjectionOnto F
  have dz : 0 ≤ d := by dsimp [d]; positivity
  have intF := weighted_integrable S F (measurable_electronCount hU) d (fun q => by
    refine ⟨(flag_bounds U 0 q).1.trans (flag_bounds U 0 q).2,?_⟩
    unfold electronCount
    have hcard := Finset.card_filter_le (Finset.univ : Finset (Fin (n+1))) (fun i => (q i).1 ∈ U)
    rw [Finset.card_univ,Fintype.card_fin] at hcard
    dsimp only [d]; exact_mod_cast hcard)
  have point : ∀ᵐ q ∂μ, 2*d*(inner ℂ (z.val q) (F q)).re ≤
      d^2*(share U 0 q*‖z.val q‖^2) + electronCount U q * ‖F q‖^2 := by
    filter_upwards [support] with q hq
    by_cases member : (q 0).1 ∈ U
    · have flag1 : flag U 0 q = 1 := Set.indicator_of_mem member _
      have pos : 0 < electronCount U q := zero_lt_one.trans_le (flag1 ▸ (flag_bounds U 0 q).2)
      have cauchy := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (z.val q) (F q))
      exact (mul_le_mul_of_nonneg_left cauchy (by positivity)).trans
        (by simpa only [share,flag1] using scalar_insertion d (electronCount U q) ‖z.val q‖ ‖F q‖ pos)
    · simp [hq member,share,flag,Set.indicator_of_notMem member]
  have trace := integral_mono_ae (((L2.integrable_inner (𝕜:=ℂ) z.val F).re).const_mul (2*d))
    (((share_integrable S hU z.val 0).const_mul (d^2)).add intF) point
  have ident : (inner ℂ z.val F).re = ‖z‖^2 := by
    have h := (FermionSpace S (n+1)).inner_orthogonalProjectionOnto_eq_of_mem_left z F
    change inner ℂ z.val z.val = inner ℂ z.val F at h
    rw [← h]; exact inner_self_eq_norm_sq (𝕜:=ℂ) z.val
  simp only [Pi.add_apply] at trace
  rw [integral_add ((share_integrable S hU z.val 0).const_mul (d^2)) intF,integral_const_mul,
    integral_const_mul,integral_re (L2.integrable_inner (𝕜:=ℂ) z.val F)] at trace
  change 2*d*(inner ℂ z.val F).re ≤ _ at trace
  rw [ident] at trace
  have bound := mul_le_mul_of_nonneg_left (tagged_share S hU z) dz
  change d*‖z‖^2 ≤ _
  dsimp only [d] at *
  nlinarith

end ThermalCrystals.Spectator
