module

public import ThermalCrystals.BoxSlaterPair
public import ThermalCrystals.BoxSlaterDeterminant

/-! # One-body and pair energies of a Slater determinant -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Interacting

/-- The product measure on `n` variables. -/
abbrev prodMeasure {A : Type*} [MeasurableSpace A] (μ : Measure A) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => μ)

private theorem integral_relabel {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (F : (Fin n → A) → ℝ) :
    (∫ x, F (x ∘ σ) ∂prodMeasure μ n) = ∫ x, F x ∂prodMeasure μ n :=
  (measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) σ.symm (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id _)).integral_comp' F

private theorem relabel_square {A : Type*} {n : ℕ} (u : Fin n → A → ℝ) (x) (σ : Equiv.Perm (Fin n)) :
    boxSlater u (x ∘ σ)^2 = boxSlater u x^2 := by
  rw [boxSlater_permute,mul_pow]
  obtain h|h := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [h]

private theorem split_integral {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {n : ℕ} (F : (Fin (n+1) → A) → ℝ) (hF : Integrable F (prodMeasure μ (n+1))) :
    (∀ᵐ z ∂μ, Integrable (fun x => F (Fin.cons z x)) (prodMeasure μ n)) ∧
      (∫ x, F x ∂prodMeasure μ (n+1)) = ∫ z, ∫ x, F (Fin.cons z x) ∂prodMeasure μ n ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0).symm
  have hp : MeasurePreserving e (μ.prod (prodMeasure μ n)) (prodMeasure μ (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  have hi := (hp.integrable_comp_emb e.measurableEmbedding).2 hF
  have val (z : A) (x : Fin n → A) : e (z,x) = Fin.cons z x := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_apply,val] using hi.prod_right_ae
  · rw [← hp.integral_comp' F, integral_prod _ (show Integrable (fun x => F (e x)) _ from hi)]
    simp only [val]

/-- The mean of `∑ V(x_i)` in a Slater determinant is the integral of `V` against its density. The
function `V` may change sign and be unbounded. -/
theorem signed_slater_one {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {n : ℕ} (u : Fin (n+1) → A → ℝ) (hu : ∀ i, MemLp (u i) 2 μ)
    (orth : ∀ i j, (∫ z, u i z*u j z ∂μ) = if i=j then 1 else 0)
    (V : A → ℝ) (hv : ∀ i, Integrable (fun x => V (x i)*boxSlater u x^2) (prodMeasure μ (n+1))) :
    (∫ x, (∑ i, V (x i))*boxSlater u x^2 ∂prodMeasure μ (n+1)) =
      ∫ z, V z * ∑ i, u i z^2 ∂μ := by
  let I (i : Fin (n+1)) := ∫ x, V (x i)*boxSlater u x^2 ∂prodMeasure μ (n+1)
  have same (i) : I i = I 0 := by
    rw [show I i = _ from (integral_relabel μ (Equiv.swap i 0) (fun x => V (x i)*boxSlater u x^2)).symm]
    simp only [Function.comp_apply,Equiv.swap_apply_left,relabel_square,I]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hv i)]
  change (∑ i, I i) = _
  simp only [same,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show I 0 = _ from (split_integral μ _ (hv 0)).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Fin.cons_zero,integral_const_mul]
  have h := boxSlater_density_identity μ u hu orth z
  push_cast
  rw [← h]
  ring

private theorem integral_two {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {n : ℕ} (F : (Fin (n+2) → A) → ℝ) (h : Integrable F (prodMeasure μ (n+2))) :
    (∫ x, F x ∂prodMeasure μ (n+2)) = ∫ z, ∫ y, ∫ x, F (Fin.cons z (Fin.cons y x)) ∂prodMeasure μ n ∂μ ∂μ := by
  obtain ⟨hi,eqn⟩ := split_integral μ F h
  rw [eqn]
  apply integral_congr_ae
  exact hi.mono fun z hz => (split_integral μ _ hz).2

/-- Twice the mean of the pair energy in a Slater determinant is the integral of `V` against the
product of the densities minus the exchange term. -/
theorem signed_slater_pairs {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {n : ℕ} (u : Fin (n+2) → A → ℝ) (hu : ∀ i, MemLp (u i) 2 μ)
    (orth : ∀ i j, (∫ z, u i z*u j z ∂μ) = if i=j then 1 else 0)
    (V : A → A → ℝ) (hv : ∀ i j, i ≠ j → Integrable
      (fun x => V (x i) (x j)*boxSlater u x^2) (prodMeasure μ (n+2))) :
    2*(∫ x, (∑ i, ∑ j ∈ Finset.Iio i, V (x i) (x j))*boxSlater u x^2 ∂prodMeasure μ (n+2)) =
      ∫ z, ∫ y, V z y *((∑ i, u i z^2)*(∑ i, u i y^2) - (∑ i, u i z*u i y)^2) ∂μ ∂μ := by
  classical
  let I (i j : Fin (n+2)) := ∫ x, V (x i) (x j)*boxSlater u x^2 ∂prodMeasure μ (n+2)
  have one : (1 : Fin (n+2)) ≠ 0 := Fin.zero_ne_one.symm
  have same (i j : Fin (n+2)) (hij : i ≠ j) : I i j = I 0 1 := by
    let α := Equiv.swap i 0
    have ha : α j ≠ 0 := fun h => hij.symm (α.injective (h.trans (Equiv.swap_apply_left i 0).symm))
    let σ := (Equiv.swap (α j) 1) * α
    have si : σ i = 0 := by
      change Equiv.swap (α j) 1 (Equiv.swap i 0 i) = 0
      rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ha.symm one.symm]
    have sj : σ j = 1 := Equiv.swap_apply_left _ _
    rw [show I i j = _ from (integral_relabel μ σ (fun x => V (x i) (x j)*boxSlater u x^2)).symm]
    simp only [Function.comp_apply,si,sj,relabel_square,I]
  have hi (i : Fin (n+2)) : Integrable (fun x => ∑ j ∈ Finset.Iio i, V (x i) (x j)*boxSlater u x^2)
      (prodMeasure μ (n+2)) := integrable_finsetSum _ fun j hj => hv i j (Finset.mem_Iio.mp hj).ne'
  conv_lhs => simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp_rw [fun i => integral_finsetSum (Finset.Iio i) (fun j hj => hv i j (Finset.mem_Iio.mp hj).ne')]
  change 2*(∑ i, ∑ j ∈ Finset.Iio i, I i j) = _
  have row (i : Fin (n+2)) : (∑ j ∈ Finset.Iio i, I i j) = (i:ℕ)*I 0 1 := by
    rw [Finset.sum_congr rfl (fun j hj => same i j (Finset.mem_Iio.mp hj).ne')]
    simp [nsmul_eq_mul]
  simp_rw [row]
  rw [← Finset.sum_mul,← mul_assoc]
  have num : (2:ℝ)*(∑ i : Fin (n+2), ((i:ℕ):ℝ)) = (n+2:ℝ)*(n+1) := by
    have h := Finset.sum_range_id_mul_two (n+2)
    rw [Fin.sum_univ_eq_sum_range]
    have hn : 2*(∑ i ∈ Finset.range (n+2), i) = (n+2)*(n+1) := by
      rw [Nat.mul_comm 2,h,show n+2-1=n+1 by omega]
    have hr := congrArg (Nat.cast : ℕ → ℝ) hn
    push_cast at hr
    exact hr
  rw [num,show I 0 1 = _ from integral_two μ _ (hv _ _ one.symm),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change _ * (∫ x, V z y * boxSlater u (Fin.cons z (Fin.cons y x))^2 ∂prodMeasure μ n) = _
  rw [integral_const_mul]
  rw [← boxSlater_pair_density_identity μ u hu orth z y]
  ring

/-- The mean of `∑ V(x_i)`, for every number of electrons. -/
theorem signed_slater_one_all {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {N : ℕ} (u : Fin N → A → ℝ) (hu : ∀ i, MemLp (u i) 2 μ)
    (orth : ∀ i j, (∫ z, u i z*u j z ∂μ) = if i=j then 1 else 0)
    (V : A → ℝ) (hv : ∀ i, Integrable (fun x => V (x i)*boxSlater u x^2) (prodMeasure μ N)) :
    (∫ x, (∑ i, V (x i))*boxSlater u x^2 ∂prodMeasure μ N) =
      ∫ z, V z * ∑ i, u i z^2 ∂μ := by
  cases N with
  | zero => simp
  | succ n => exact signed_slater_one μ u hu orth V hv

/-- The mean of the pair energy, for every number of electrons. -/
theorem signed_slater_pairs_all {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {N : ℕ} (u : Fin N → A → ℝ) (hu : ∀ i, MemLp (u i) 2 μ)
    (orth : ∀ i j, (∫ z, u i z*u j z ∂μ) = if i=j then 1 else 0)
    (V : A → A → ℝ) (hv : ∀ i j, i ≠ j → Integrable
      (fun x => V (x i) (x j)*boxSlater u x^2) (prodMeasure μ N)) :
    2*(∫ x, (∑ i, ∑ j ∈ Finset.Iio i, V (x i) (x j))*boxSlater u x^2 ∂prodMeasure μ N) =
      ∫ z, ∫ y, V z y *((∑ i, u i z^2)*(∑ i, u i y^2) - (∑ i, u i z*u i y)^2) ∂μ ∂μ := by
  cases N with
  | zero => simp
  | succ n =>
    cases n with
    | zero =>
      have empty : Finset.Iio (0 : Fin 1) = ∅ := Finset.Iio_bot
      simp [empty,mul_pow]
    | succ n => exact signed_slater_pairs μ u hu orth V hv

/-- A normalized Slater determinant has total mass one when the positions of the first two
electrons are integrated last. -/
theorem slater_two_total {A : Type*} [MeasurableSpace A] (μ : Measure A) [SigmaFinite μ]
    {n : ℕ} (u : Fin (n+2) → A → ℝ) (hu : ∀ i, MemLp (u i) 2 μ)
    (orth : ∀ i j, (∫ x, u i x*u j x ∂μ) = if i=j then 1 else 0) :
    (∫ x, ∫ y, ∫ z : Fin n → A, boxSlater u (Fin.cons x (Fin.cons y z))^2
      ∂Measure.pi (fun _ => μ) ∂μ ∂μ) = 1 := by
  have total := boxSlater_normalized μ u hu orth
  have integr : Integrable (fun x => boxSlater u x^2) (prodMeasure μ (n+2)) :=
    Integrable.of_integral_ne_zero (total.trans_ne one_ne_zero)
  exact (integral_two μ _ integr).symm.trans total

end ThermalCrystals.Interacting
