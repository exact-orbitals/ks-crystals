import ThermalCrystals.Ground.OneHoleNuclearFibreCoulomb
import ThermalCrystals.SharedTaggedHessianRelocProfile

/-! # Signed replacement cost on the original spectator law

The common bank disappears by the tagged swap. The remaining integral
uses the original gated vector. Finiteness of this one price also gives
the joint square integrability needed by the column construction.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator Transport
open private qmp_eval_sub qmp_pair_diff from ThermalCrystals.Ground.EmptyShellGreen

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {n : ℕ}
local notation "S" => Λ.supercell l hl
local notation "Ferm" => FermionSpace S n
local notation "Mode" => Lp ℂ 2 (spaceSpinMeasure S)

private theorem signed_meas (E : GroundCell M l hl) (c : Phys) :
    AEStronglyMeasurable (oneHoleNuclear_fibrePotential (n := n) E c) (fermionConfigMeasure S n) := by
  classical
  let _ := M.fintypeSite
  have hG := E.cell.green_eq.1.aestronglyMeasurable
  have shift (i : Fin n) (a : Cell) :
      AEStronglyMeasurable (fun q : SectorConfig n => E.cell.green ((q i).1 - a))
        (fermionConfigMeasure S n) :=
    hG.comp_quasiMeasurePreserving (qmp_eval_sub S i a)
  have pair (i j : Fin n) (h : j < i) :
      AEStronglyMeasurable (fun q : SectorConfig n => E.cell.green ((q i).1 - (q j).1))
        (fermionConfigMeasure S n) :=
    hG.comp_quasiMeasurePreserving (qmp_pair_diff S i j h.ne)
  have pp := Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    Finset.aestronglyMeasurable_fun_sum (Finset.Iio i) fun j hj => pair i j (Finset.mem_Iio.mp hj)
  have nu (i : Fin n) : AEStronglyMeasurable
      (fun q : SectorConfig n => nuclearPotential M l hl E.cell.green (q i).1)
      (fermionConfigMeasure S n) := by
    simp only [nuclearPotential]
    refine Finset.aestronglyMeasurable_fun_sum _ fun t _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun a _ => ?_
    exact (shift i (nucleusCell M l hl t a)).const_mul _
  have ions := Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ => nu i
  have tag := Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ => shift i (cellPoint S c)
  exact ((pp.sub ions).add tag).sub (aestronglyMeasurable_const (b := E.groundEnergy))

private theorem signed_column_bound (E : GroundCell M l hl) (c : Phys)
    (hN : 1 ≤ n) (g : Mode) (θ : C(Cell,ℝ)) (v : Ferm) (s : Fin 2)
    (U : Set Cell) (hm : MeasurableSet U) (supp : ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ U → g t = 0)
    (C : (Fin 3 → ℤ) → Ferm)
    (test : ∀ i (x : Ferm), sectorMemH2 S x.val → inner ℂ x (C i) =
      replacementKernel S (cutoffPlaneWave S θ s i) g (oneHoleNuclear_fibrePotential E c) x v)
    (joint : MemLp (relocKernel S hN (oneHoleNuclear_fibrePotential E c) g θ v) 2
      ((fermionConfigMeasure S n).prod (spaceSpinMeasure S))) (I : Finset (Fin 3 → ℤ)) :
    ENNReal.ofReal (∑ i ∈ I, ‖C i‖^2) ≤ (n : ℝ≥0∞) * ∫⁻ q, ENNReal.ofReal (taggedCount U q) *
      ∫⁻ t, ‖relocKernel S hN (oneHoleNuclear_fibrePotential E c) g θ v (q,t)‖ₑ^2
        ∂spaceSpinMeasure S ∂fermionConfigMeasure S n := by
  obtain ⟨R, hR, sm, bd⟩ := coulomb_columns hN (oneHoleNuclear_fibrePotential E c)
    g θ s v U hm supp joint
  have eq : C = R := funext fun i => oneHoleNuclear_fibre_test_unique (C i) (R i)
    (fun x hx => (test i x hx).trans (hR i x).symm)
  rw [eq]
  refine (ENNReal.ofReal_le_ofReal ((sm.sum_le_tsum I (fun _ _ => sq_nonneg _)).trans bd)).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  refine (ofReal_integral_le_lintegral_of_ae_nonneg _ (.of_forall fun q =>
    mul_nonneg (taggedCount_le U q).1 (integral_nonneg fun _ => sq_nonneg _))).trans
      (lintegral_mono fun q => ?_)
  rw [ENNReal.ofReal_mul (taggedCount_le U q).1]
  gcongr
  refine (ofReal_integral_le_lintegral_of_ae_nonneg _ (.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  simp only [enorm_sq_eq]

/-- One bank, one spin and one gated slice. The right side retains the
signed difference of the whole physical potential, including the tag.
It is an extended integral, so no integrability premise is imposed. -/
theorem oneHoleNuclear_signed_profile_cost (E : GroundCell M l hl) (c : Phys)
    (hN : 1 ≤ n) (θ : C(Cell,ℝ)) (v : Ferm) (s : Fin 2)
    (U : Set Cell) (hm : MeasurableSet U) {J : ℕ} (hJ : 0 < J)
    (g : Fin J → Mode) (supp : ∀ k, ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ U → g k t = 0)
    {P : ℝ} (hP : 0 ≤ P)
    (avg : ∀ᵐ t ∂spaceSpinMeasure S, (J : ℝ)⁻¹ * ∑ k, ‖g k t‖^2 ≤ P)
    (C : Fin J → (Fin 3 → ℤ) → Ferm)
    (test : ∀ k i (x : Ferm), sectorMemH2 S x.val → inner ℂ x (C k i) =
      replacementKernel S (cutoffPlaneWave S θ s i) (g k) (oneHoleNuclear_fibrePotential E c) x v)
    (I : Finset (Fin 3 → ℤ)) :
    ENNReal.ofReal ((J : ℝ)⁻¹ * ∑ k, ∑ i ∈ I, ‖C k i‖^2) ≤
      (n : ℝ≥0∞) * ENNReal.ofReal P *
        ∫⁻ x, ENNReal.ofReal ((1 + taggedCount U x) * (θ (x ⟨0,hN⟩).1)^2) *
          relocProfile S hN (oneHoleNuclear_fibrePotential E c) U x *
          ‖v.val x‖ₑ^2 ∂fermionConfigMeasure S n := by
  let V := oneHoleNuclear_fibrePotential (n := n) E c
  let Γ := ∫⁻ x, ENNReal.ofReal ((1 + taggedCount U x) * (θ (x ⟨0,hN⟩).1)^2) *
    relocProfile S hN V U x * ‖v.val x‖ₑ^2 ∂fermionConfigMeasure S n
  let D := ENNReal.ofReal ((J : ℝ)*P)
  let F k := relocKernel S hN V (g k) θ v
  have hV : AEStronglyMeasurable V (fermionConfigMeasure S n) := signed_meas E c
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have dens : ∀ᵐ t ∂spaceSpinMeasure S, ∑ k, ‖g k t‖ₑ^2 ≤
      (Prod.fst ⁻¹' U).indicator (fun _ => D) t := by
    filter_upwards [avg, ae_all_iff.mpr supp] with t ha hs
    by_cases ht : t ∈ Prod.fst ⁻¹' U
    · rw [Set.indicator_of_mem ht]
      simp only [enorm_sq_eq]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ hj).mp ha)
    · rw [Set.indicator_of_notMem ht]
      have z (k : Fin J) : g k t = 0 := hs k ht
      simp [z]
  have swap (w : SectorConfig n → ℝ≥0∞) (hw : Measurable w)
      (bound : ∀ x t, w (Function.update x ⟨0,hN⟩ t) ≤ ENNReal.ofReal (1 + taggedCount U x)) :
      ∑ k, ∫⁻ q, w q * ∫⁻ t, ‖F k (q,t)‖ₑ^2 ∂spaceSpinMeasure S ∂fermionConfigMeasure S n ≤ D * Γ :=
    relocKernel_swap_bound S hN hV θ v U (fun _ => w) (fun _ => hw) (fun _ => bound)
      g ENNReal.ofReal_ne_top dens
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (J : ℝ)⁻¹),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have scale : ENNReal.ofReal ((J : ℝ)⁻¹) * ((n : ℝ≥0∞) * (D * Γ)) =
      (n : ℝ≥0∞) * ENNReal.ofReal P * Γ := by
    have h : ENNReal.ofReal ((J : ℝ)⁻¹) * D = ENNReal.ofReal P := by
      unfold D
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (J : ℝ)⁻¹), ← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
    calc
      _ = (n : ℝ≥0∞) * (ENNReal.ofReal ((J : ℝ)⁻¹) * D) * Γ := by ring
      _ = _ := by rw [h]
  refine le_trans ?_ scale.le
  apply mul_le_mul_right
  by_cases ht : D * Γ = ⊤
  · have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [ht, ENNReal.mul_top hn']
    exact le_top
  have joint (k : Fin J) : MemLp (F k) 2 ((fermionConfigMeasure S n).prod (spaceSpinMeasure S)) := by
    have hK := relocKernel_aestronglyMeasurable S hN hV (g k) θ v
    refine (memLp_two_iff_integrable_sq_norm hK).mpr ⟨hK.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    simp only [← enorm_sq_eq]
    rw [lintegral_prod _ (hK.aemeasurable.eNorm.pow_const 2)]
    have h := swap (fun _ => 1) measurable_const
      (fun q _ => ENNReal.one_le_ofReal.mpr (by linarith [(taggedCount_le U q).1]))
    simp only [one_mul] at h
    refine lt_of_le_of_lt (le_trans ?_ h) (lt_top_iff_ne_top.mpr ht)
    exact Finset.single_le_sum
      (f := fun j : Fin J => ∫⁻ q, ∫⁻ t, ‖F j (q,t)‖ₑ^2
        ∂spaceSpinMeasure S ∂fermionConfigMeasure S n)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  have total := swap (fun q => ENNReal.ofReal (taggedCount U q)) (measurable_taggedCount hm).ennreal_ofReal
    (fun q t => ENNReal.ofReal_le_ofReal (taggedCount_update_le U q _ t))
  refine le_trans ?_ (mul_le_mul_right total (n : ℝ≥0∞))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    signed_column_bound E c hN (g k) θ v s U hm (supp k) (C k) (test k) (joint k) I

end ThermalCrystals.Ground
