module

public import ThermalCrystals.TaggedHessianProjected
public import ThermalCrystals.TaggedHessianRemoval
public import ThermalCrystals.L2Norm

/-! # Bessel's inequality for a kernel in two positions of one electron -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting
private theorem read_kernel {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν] (S : Lattice)
    (W : X × SpaceSpin → ℂ) (hW : MemLp W 2 (ν.prod (spaceSpinMeasure S))) :
    ∃ Y : X → SpinOrbital S,
      (∀ᵐ q ∂ν, ‖Y q‖^2 = ∫ t,‖W (q,t)‖^2 ∂spaceSpinMeasure S) ∧
      ∀ e : SpinOrbital S, let r (q : X) := ∫ t,inner ℂ (e t) (W (q,t)) ∂spaceSpinMeasure S
        MemLp r 2 ν ∧ ∀ᵐ q ∂ν,r q = inner ℂ e (Y q) := by
  classical
  let μ := spaceSpinMeasure S
  let weight (q : X) := ∫ t,‖W (q,t)‖^2 ∂μ
  let Y (q : X) : SpinOrbital S := if h : MemLp (fun t => W (q,t)) 2 μ then h.toLp _ else 0
  have wi := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have rows : ∀ᵐ q ∂ν,MemLp (fun t => W (q,t)) 2 μ := by
    filter_upwards [wi.prod_right_ae,hW.aestronglyMeasurable.prodMk_left] with q hq hm
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hq
  have rep : ∀ᵐ q ∂ν, ⇑(Y q) =ᵐ[μ] fun t => W (q,t) := rows.mono fun q h => by
    simp only [Y,dite_eq_left h]; exact h.coeFn_toLp
  refine ⟨Y,?_,?_⟩
  · filter_upwards [rep] with q h
    rw [←integral_norm_sq_Lp (Y q)]
    exact integral_congr_ae (h.mono fun t ht => congrArg (fun x : ℂ => ‖x‖^2) ht)
  intro e r
  have m (f : SpinOrbital S) : AEStronglyMeasurable (fun z : X × SpaceSpin => f z.2) (ν.prod μ) :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have rowMeas : AEStronglyMeasurable (fun z => inner ℂ (e z.2) (W z)) (ν.prod μ) :=
    (m e).inner hW.aestronglyMeasurable
  have mr : AEStronglyMeasurable r ν := rowMeas.integral_prod_right'
  refine ⟨(memLp_two_iff_integrable_sq_norm mr).mpr ?_,?_⟩
  · have mw : Integrable weight ν := wi.integral_prod_left
    apply (mw.const_mul (‖e‖^2)).mono' (mr.norm.pow 2) _
    filter_upwards [rows] with q hq
    change ‖‖r q‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact inner_test_square e _ hq
  · filter_upwards [rep] with q hq
    rw [L2.inner_def]
    exact integral_congr_ae (hq.symm.mono fun t ht => congrArg (inner ℂ (e t)) ht)

/-- Let `W(q, t)` be a kernel in the new configuration `q` and the old position `t` of an
electron, and let `e` be an orthonormal family in `t`. The coefficients of `W`, projected to the
antisymmetric functions, are square summable, and the sum of their squared norms is at most `n +
1` times the integral of the count in the support `U` times `∫ |W|² dt`. -/
theorem projected_kernel_columns {ι : Type*} (S : Lattice) {n : ℕ} (e : ι → SpinOrbital S)
    (orth : Orthonormal ℂ e) (U : Set Cell) (meas : MeasurableSet U)
    (W : SectorConfig (n+1) × SpaceSpin → ℂ)
    (hW : MemLp W 2 ((fermionConfigMeasure S (n+1)).prod (spaceSpinMeasure S)))
    (support : ∀ᵐ q ∂fermionConfigMeasure S (n+1), (q 0).1 ∉ U → ∀ᵐ t ∂spaceSpinMeasure S,W (q,t)=0)
    (C : SectorConfig (n+1) → ℝ) (hc : Integrable C (fermionConfigMeasure S (n+1)))
    (budget : ∀ᵐ q ∂fermionConfigMeasure S (n+1),
      electronCount U q * (∫ t, ‖W (q,t)‖^2 ∂spaceSpinMeasure S) ≤ C q) :
    ∃ R : ι → FermionSpace S (n+1), (∀ p, MemLp (fun q => ∫ t,inner ℂ (e p t) (W (q,t)) ∂spaceSpinMeasure S) 2 (fermionConfigMeasure S (n+1))) ∧ (∀ p z, inner ℂ z (R p) =
      ((n+1:ℝ):ℂ) * ∫ q, inner ℂ (z.val q) (∫ t,inner ℂ (e p t) (W (q,t)) ∂spaceSpinMeasure S) ∂fermionConfigMeasure S (n+1)) ∧
      Summable (fun p => ‖R p‖^2) ∧ ∑' p,‖R p‖^2 ≤ (n+1:ℝ)*(∫ q,C q ∂fermionConfigMeasure S (n+1)) := by
  classical
  let μ := spaceSpinMeasure S
  let ν := fermionConfigMeasure S (n+1)
  let w q t := W (q,t)
  let read (p) q := ∫ t,inner ℂ (e p t) (w q t) ∂μ
  let weight (q : SectorConfig (n+1)) := ∫ t,‖w q t‖^2 ∂μ
  obtain ⟨Y,hn,reads⟩ := read_kernel ν S W hW
  have norm : ∀ᵐ q ∂ν,‖Y q‖^2 = weight q := hn
  have read_eq (p : ι) : ∀ᵐ q ∂ν,read p q = inner ℂ (e p) (Y q) := (reads (e p)).2
  have mh (p : ι) : MemLp (read p) 2 ν := (reads (e p)).1
  have mw : Integrable weight ν := ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW).integral_prod_left
  let F p := (mh p).toLp (read p)
  let indicator (q : SectorConfig (n+1)) : ℂ := if (q 0).1 ∈ U then 1 else 0
  have head (q : SectorConfig (n+1)) : ‖indicator q‖^2 ≤ 1 := by unfold indicator; split_ifs <;> simp
  have col p : ∀ᵐ q ∂ν,F p q = indicator q * inner ℂ (e p) (Y q) := by
    filter_upwards [(mh p).coeFn_toLp,read_eq p,support] with q h₁ h₂ h₃
    change F p q = read p q at h₁
    by_cases inside : (q 0).1 ∈ U
    · simpa [indicator,inside] using h₁.trans h₂
    · have off : (fun t => inner ℂ (e p t) (w q t)) =ᵐ[μ] 0 := (h₃ inside).mono fun t ht => by simp [w,ht]
      simpa only [indicator,ite_eq_right inside,zero_mul] using h₁.trans ((integral_congr_ae off).trans (integral_zero _ _))
  let cost (q : SectorConfig (n+1)) := electronCount U q*(‖indicator q‖^2*‖Y q‖^2)
  have price : cost ≤ᵐ[ν] C := by
    filter_upwards [budget,norm] with q hq hn
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (head q))
      (by unfold electronCount; positivity)).trans ((congrArg (_ * ·) hn).le.trans hq)
  have measI : Measurable indicator := measurable_const.ite (meas.preimage (measurable_fst.comp (measurable_pi_apply 0))) measurable_const
  have measurableCost : AEStronglyMeasurable cost ν := ((measurable_electronCount meas).aestronglyMeasurable.mul
    ((measI.norm.pow_const 2).aestronglyMeasurable.mul (mw.aestronglyMeasurable.congr (norm.mono fun q h => h.symm))))
  have pos q : 0 ≤ cost q := by dsimp only [cost]; unfold electronCount; positivity
  have integrable := hc.mono' measurableCost (price.mono fun q h => (Real.norm_of_nonneg (pos q)).le.trans h)
  let P := (FermionSpace S (n+1)).orthogonalProjectionOnto
  let R p := ((n+1:ℝ):ℂ) • P (F p)
  obtain ⟨summable,bound⟩ := projected_replacement_bessel S e orth U meas indicator
    (.of_forall fun q h => ite_eq_right h) Y F col integrable
  refine ⟨R,mh,?_,summable,bound.trans (mul_le_mul_of_nonneg_left (integral_mono_ae integrable hc price) (by positivity))⟩
  intro p z
  dsimp only [R,P]
  rw [inner_smul_right z ((FermionSpace S (n+1)).orthogonalProjectionOnto (F p)) ((n+1:ℝ):ℂ),
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def]
  congr 1
  exact integral_congr_ae ((mh p).coeFn_toLp.mono fun q h => congrArg (inner ℂ (z.val q)) h)
end ThermalCrystals.Spectator
