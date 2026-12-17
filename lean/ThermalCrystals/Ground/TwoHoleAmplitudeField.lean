import ThermalCrystals.Ground.TwoHoleCountMajorant
import ThermalCrystals.GibbsFieldProfile
import ThermalCrystals.GreenLocalRepresentative
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # The frozen field of the spectator charges

After removing the two selected electrons, the configuration-dependent part of
the regular smeared field is exactly the sum of translates of one physical
electron field. Differentiation in one spectator slot sees only that summand.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped BigOperators ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Physical smeared field of one electron at the origin, including its periodic background. -/
def twoHoleElectronKernel (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) : Phys → Phys :=
  S.lift (neutralField S G η [(-1,0)])

/-- Any fixed charge list gives a smooth field in the physical chart. -/
theorem twoHole_smearField_smooth (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) : ContDiff ℝ ∞ (S.lift (neutralField S G η X)) := by
  let f := smearedPotential S G η X ∘ toCell
  have hf : ContDiff ℝ ∞ f := smearedPotential_contDiff S hG η X
  have hp : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => fun i : Fin 3 => fderiv ℝ f x (Pi.single i 1)) := by
    exact contDiff_pi.mpr fun i => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let L := (Matrix.toLin' (Matrix.transpose S.A⁻¹)).toContinuousLinearMap
  have ho : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => neutralField S G η X (toCell x)) := by
    simp_rw [neutralField_toCell]
    exact ((PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).comp (L.contDiff.comp hp)).neg
  exact ho.comp (toCoordCLM S).contDiff

private theorem physicalProjection_sub (S : Lattice) (t y : Phys) :
    greenProjection S (t-y) = greenProjection S t - greenProjection S y := by
  have h := (toCoordCLM S).map_sub t y
  change toCoord S (t-y) = toCoord S t - toCoord S y at h
  change toCell (toCoord S (t-y)) = _
  rw [h]
  funext i
  apply AddCircle.coe_sub

private theorem single_field (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (y t : Phys) :
    neutralField S G η [(-1,greenProjection S y)] (greenProjection S t) = twoHoleElectronKernel S G η (t-y) := by
  change _ = neutralField S G η [(-1,0)] (greenProjection S (t-y))
  rw [physicalProjection_sub]
  apply field_translate_of_potential
  intro q
  simp only [smearedPotential, smearedCharge, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, sub_zero, sub_right_comm q _ _]

/-- The genuine field of the spectator electron list is a sum, with the electron sign
already included in each kernel. This holds at every point, including a cell seam. -/
theorem twoHole_electronField_eq_sum (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {n : ℕ} (q : Fin n → Phys) (t : Phys) :
    neutralField S G η (List.ofFn fun i => (-1, greenProjection S (q i))) (greenProjection S t) =
      ∑ i, twoHoleElectronKernel S G η (t-q i) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, Finset.univ_eq_empty, Finset.sum_empty]
    have h := congrFun (neutralField_superpose S hG η [] []) (greenProjection S t)
    simp only [List.nil_append, Pi.add_apply] at h
    exact add_left_cancel (show _ + _ = _ + 0 from h.symm.trans (add_zero _).symm)
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    have h := congrFun (neutralField_superpose S hG η [(-1, greenProjection S (q 0))]
      (List.ofFn fun i : Fin n => (-1, greenProjection S (q i.succ)))) (greenProjection S t)
    simp only [List.cons_append, List.nil_append, Pi.add_apply] at h
    rw [h, single_field, ih (fun i => q i.succ)]

/-- Regular ionic and other fixed scalar corrections may be included in the external field.
The selected tag–tag field is separate from this frozen spectator multiplier. -/
def twoHoleFrozenField (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (ionic : Phys → Phys)
    {n : ℕ} (q : Fin n → Phys) (t : Phys) : Phys :=
  ionic t + neutralField S G η (List.ofFn fun i => (-1, greenProjection S (q i))) (greenProjection S t)

theorem twoHoleFrozenField_spectator_fderiv (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (ionic : Phys → Phys) {n : ℕ} (q : Fin n → Phys) (i : Fin n) (t : Phys) :
    fderiv ℝ (fun z => twoHoleFrozenField S G η ionic (Function.update q i z) t) (q i) =
      -fderiv ℝ (twoHoleElectronKernel S G η) (t-q i) := by
  classical
  let K := twoHoleElectronKernel S G η
  let B := ionic t + ∑ j ∈ Finset.univ.erase i, K (t-q j)
  have eqn : (fun z => twoHoleFrozenField S G η ionic (Function.update q i z) t) = fun z => B + K (t-z) := by
    funext z
    rw [twoHoleFrozenField, twoHole_electronField_eq_sum S hG, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have eqrest : (∑ j ∈ Finset.univ.erase i, K (t-Function.update q i z j)) =
        ∑ j ∈ Finset.univ.erase i, K (t-q j) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    change ionic t + (K (t-z) + _) = _
    rw [eqrest]; dsimp only [B]; abel
  rw [eqn]
  have hK : Differentiable ℝ K := (twoHole_smearField_smooth S hG η [(-1,0)]).differentiable (by simp)
  have hb := ((hK (t-q i)).hasFDerivAt.comp (q i) ((hasFDerivAt_id (q i)).const_sub t)).const_add B
  refine hb.fderiv.trans ?_
  ext y
  simp [K]


/-- Joint smoothness in the displaced spectator and the observation position on the patch.
The regular ionic contribution needs smoothness only on this observation patch. -/
theorem twoHoleFrozenField_slot_contDiffOn (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {ionic : Phys → Phys} {O : Set Phys} (hi : ContDiffOn ℝ 1 ionic O)
    {n : ℕ} (q : Fin n → Phys) (i : Fin n) (U : Set Phys) :
    ContDiffOn ℝ 1 (fun yt : Phys × Phys => twoHoleFrozenField S G η ionic
      (Function.update q i yt.1) yt.2) (U ×ˢ O) := by
  simp_rw [twoHoleFrozenField, twoHole_electronField_eq_sum S hG]
  apply (hi.comp contDiff_snd.contDiffOn (fun _ (h : _ ∈ U ×ˢ O) => h.2)).add
  apply ContDiff.contDiffOn
  apply ContDiff.sum
  intro j _
  have hu : ContDiff ℝ 1 (fun yt : Phys × Phys => Function.update q i yt.1 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Phys) j).contDiff.comp ((contDiff_update 1 q i).comp contDiff_fst)
  exact ((twoHole_smearField_smooth S hG η [(-1,0)]).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp (contDiff_snd.sub hu)

/-- A physical inverse-sixth-power tail is dominated by the smooth periodic count kernel,
using any physical lift of the displacement. -/
theorem twoHoleCountKernel_ge_physical (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c y : Phys) :
    ((1 + (Real.pi * ‖toCoordCLM Λ‖ * ‖y-c‖)^2)⁻¹)^3 ≤
      twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) y) := by
  let S := Λ.supercell l hl
  let u := toCoordCLM S (y-c)
  let K := Real.pi * ‖toCoordCLM Λ‖ * ‖y-c‖
  have hl0 : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hc (i : Fin 3) : |(l:ℝ)*Real.sin (Real.pi*u i)| ≤ K := by
    rw [abs_mul, abs_of_pos hl0]
    have hb : |u i| ≤ ‖toCoordCLM S‖ * ‖y-c‖ :=
      (norm_le_pi_norm u i).trans ((toCoordCLM S).le_opNorm _)
    calc
      _ ≤ (l:ℝ) * |Real.pi*u i| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hl0.le
      _ ≤ (l:ℝ)*(Real.pi*(‖toCoordCLM S‖*‖y-c‖)) := by rw [abs_mul, abs_of_pos Real.pi_pos]; gcongr
      _ = K := by rw [toCoordCLM_supercell_norm]; dsimp [K]; field_simp
  have hcoord (i : Fin 3) : (1 + K^2)⁻¹ ≤
      (1 + (l:ℝ)^2 * circleSinSq (greenProjection S y i - greenProjection S c i))⁻¹ := by
    have hc' : greenProjection S y i - greenProjection S c i = ((u i : ℝ) : UnitAddCircle) :=
      (congrFun (physicalProjection_sub S y c) i).symm
    rw [hc', circleSinSq_coe, ← mul_pow]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact add_le_add (le_refl (1:ℝ)) ((sq_abs ((l:ℝ)*Real.sin (Real.pi*u i))).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hc i) 2)
  change ((1 + K^2)⁻¹)^3 ≤ ∏ i, _
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (by positivity : 0 ≤ (1+K^2)⁻¹))
      (fun i _ => hcoord i)

/-- Shifting the observation point within its fixed patch costs a constant depending
only on the primitive lattice and patch radius. Any periodic displacement may be used. -/
theorem twoHoleCountKernel_ge_on_patch (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l)
    (c t v : Phys) {r : ℝ} (ht : t ∈ closedBall c r) :
    ((1 + ‖v‖^2)⁻¹)^3 ≤ (1 + 2*(Real.pi*‖toCoordCLM Λ‖)^2*(1+r^2))^3 *
      twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) (t+v)) := by
  let D := Real.pi*‖toCoordCLM Λ‖
  let K := 1+2*D^2*(1+r^2)
  have hr := mem_closedBall.mp ht
  rw [dist_eq_norm] at hr
  have hd : ‖t+v-c‖ ≤ ‖v‖+r := by
    rw [show t+v-c = v+(t-c) by abel]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hr)
  have he : 1+(D*‖t+v-c‖)^2 ≤ K*(1+‖v‖^2) := by
    have hs := (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans add_sq_le
    have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg D)
    dsimp only [K]
    nlinarith [mul_nonneg (sq_nonneg D) (mul_nonneg (sq_nonneg r) (sq_nonneg ‖v‖)), sq_nonneg D, sq_nonneg ‖v‖]
  have h : (1+‖v‖^2)⁻¹ ≤ K*(1+(D*‖t+v-c‖)^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact he
  change _ ≤ K^3*_
  calc
    _ ≤ (K*(1+(D*‖t+v-c‖)^2)⁻¹)^3 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (twoHoleCountKernel_ge_physical Λ l hl c (t+v)) (by dsimp [K]; positivity)

/-- The constant squared Hessian background of order `l⁻⁶` also fits the count kernel. -/
theorem twoHoleCountKernel_ge_supercell_background (l : ℕ) (hl : 1 ≤ l) (c q : Cell) :
    ((l:ℝ)⁻¹)^6 ≤ 8 * twoHoleCountKernel l c q := by
  have hlr : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hpos : 0 < (l:ℝ) := zero_lt_one.trans_le hlr
  have hf (i : Fin 3) : (1+(l:ℝ)^2)⁻¹ ≤ (1+(l:ℝ)^2*circleSinSq (q i-c i))⁻¹ := by
    unfold circleSinSq
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    have hb := Real.sin_sq_le_one (Real.pi*‖q i-c i‖)
    exact add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) hb)
  have hprod : ((1+(l:ℝ)^2)⁻¹)^3 ≤ twoHoleCountKernel l c q := by
    simpa only [twoHoleCountKernel, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => (by positivity : 0 ≤ (1+(l:ℝ)^2)⁻¹))
        (fun i _ => hf i)
  have h : ((l:ℝ)^2)⁻¹ ≤ 2*(1+(l:ℝ)^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [one_le_pow₀ hlr (n := 2)]
  calc
    _ = (((l:ℝ)^2)⁻¹)^3 := by simp only [inv_pow, ← pow_mul]
    _ ≤ (2*(1+(l:ℝ)^2)⁻¹)^3 := pow_le_pow_left₀ (by positivity) h _
    _ = 8*((1+(l:ℝ)^2)⁻¹)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by norm_num)

/-- With a squared physical bound on the single-electron Hessian, the configuration-gradient
bound sums the actual spectator derivatives with no factor equal to the number of particles. -/
theorem twoHoleFrozenField_gradient_le_count (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) (η : NeutralSmear)
    (ionic : Phys → Phys) (c R t : Phys) {n : ℕ} (q : Fin n → Phys) {C : ℝ} (hC : 0 ≤ C)
    (kernel : ∀ i, ‖fderiv ℝ (twoHoleElectronKernel (Λ.supercell l hl) G η) (t-q i)‖^2 ≤
      C * (twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) (q i)) +
           twoHoleCountKernel l (greenProjection (Λ.supercell l hl) R) (greenProjection (Λ.supercell l hl) (q i)))) :
    ∑ i, ‖fderiv ℝ (fun z => twoHoleFrozenField (Λ.supercell l hl) G η ionic (Function.update q i z) t) (q i)‖^2 ≤
      C * twoHoleCountMajorant l (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R)
        (fun i => greenProjection (Λ.supercell l hl) (q i)) := by
  simp_rw [twoHoleFrozenField_spectator_fderiv _ hG, norm_neg]
  exact (Finset.sum_le_sum (fun i _ => kernel i)).trans <| by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC

end ThermalCrystals.Ground
