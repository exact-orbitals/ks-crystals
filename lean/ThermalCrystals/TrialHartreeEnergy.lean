import ThermalCrystals.ClampedCoulombEnergy
import ThermalCrystals.OrientedWardIncrement

/-! # Bare Ewald pairings of a periodic trial charge density -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-- Reflection pairs identically with every continuous test even when the chosen
Green representative takes arbitrary values on a null set. -/
private theorem green_reflect_test {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    {f : Cell → ℝ} (hf : Continuous f) :
    (∫ θ, G θ*f (-θ) ∂cellMeasure S) = ∫ θ, G θ*f θ ∂cellMeasure S := by
  obtain ⟨H,hH,_,he⟩ := periodicGreen_exists S
  have left := continuous_green_test hG hH (f := fun θ => f (-θ)) (hf.comp continuous_neg)
  have right := continuous_green_test hG hH hf
  refine left.trans (Eq.trans ?_ right.symm)
  have h := integral_neg_eq_self (fun θ => H θ*f (-θ)) μcell
  simp only [neg_neg] at h
  simp only [cellMeasure, integral_smul_measure, ← h]
  congr 1
  apply integral_congr_ae
  exact he.mono fun x hx => congrArg (· * f x) hx

/-- Evaluating the bare electronic density against a fixed point charge gives
the smooth potential of the density at that point for every allowed kernel. -/
theorem bare_trial_pair_value {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (a : Cell) :
    (∫ θ, G (θ-a)*smearedCharge S η X θ ∂cellMeasure S) = smearedPotential S G η X a := by
  let ρ := smearedCharge S η X
  let F := fun θ => G (θ-a)*ρ θ
  have tr : (∫ θ, F (θ+a) ∂cellMeasure S) = ∫ θ, F θ ∂cellMeasure S := by
    simp only [cellMeasure, integral_smul_measure, integral_add_right_eq_self]
  calc
    _ = ∫ θ, F (θ+a) ∂cellMeasure S := tr.symm
    _ = ∫ θ, G θ*ρ (a+θ) ∂cellMeasure S := by simp [F,add_comm a]
    _ = ∫ θ, G θ*ρ (a-θ) ∂cellMeasure S := by
      have ref := green_reflect_test hG (f := fun t => ρ (a-t))
        ((continuous_of_isSmoothCell (smearedCharge_smooth S η X)).comp (continuous_const.sub continuous_id))
      simpa only [sub_neg_eq_add] using ref
    _ = _ := rfl

/-- The electron–nucleus expectation of the same charge density is controlled
uniformly, including when a trial cloud contains the clamped nucleus. -/
theorem trial_attraction_bound {Λ : Lattice} (M T : NeutralMotif Λ) (η : NeutralSmear)
    {G₁ : Cell → ℝ} (h₁ : IsPeriodicGreen Λ G₁) :
    ∃ C : ℝ, ∀ l (hl : 1 ≤ l) (G : Cell → ℝ) (_ : IsPeriodicGreen (Λ.supercell l hl) G),
      let S := Λ.supercell l hl
      let ρ := smearedCharge S η (clampedCharges T l hl)
      letI := M.fintypeSite
      |∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a *
        ∫ θ, G (θ-toCell (toCoord S (M.nuclearPosition l j a))) * ρ θ ∂cellMeasure S| ≤ C*(l:ℝ)^3 := by
  classical
  let _ := M.fintypeSite
  let p : C(Cell,ℝ) := ⟨_, continuous_of_isSmoothCell (smearedPotential_contDiff Λ h₁ η (motifCharges T))⟩
  refine ⟨(M.q:ℝ)*‖p‖, fun l hl G hG => ?_⟩
  let S := Λ.supercell l hl
  let val (j : Fin 3 → Fin l) (a : M.Site) := toCell (toCoord S (M.nuclearPosition l j a))
  let term (j : Fin 3 → Fin l) (a : M.Site) := M.charge a * p (l • val j a)
  change |∑ j, ∑ a, M.charge a * ∫ θ, G (θ-val j a)*
    smearedCharge S η (clampedCharges T l hl) θ ∂cellMeasure S| ≤ _
  have e (j a) : (∫ θ, G (θ-val j a)*smearedCharge S η (clampedCharges T l hl) θ ∂cellMeasure S) =
      p (l • val j a) := (bare_trial_pair_value hG η _ _).trans (congrFun (clamped_potential_fold T η l hl hG h₁) _)
  simp_rw [e]
  change |∑ j, ∑ a, term j a| ≤ _
  calc
    _ ≤ ∑ j, |∑ a, term j a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3 → Fin l, ∑ a, M.charge a * ‖p‖ := by
      apply Finset.sum_le_sum
      intro j _
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      dsimp only [term]
      rw [abs_mul,abs_of_pos (M.charge_pos a)]
      exact mul_le_mul_of_nonneg_left (p.norm_coe_le_norm _) (M.charge_pos _).le
    _ = _ := by
      rw [← Finset.sum_mul, ← M.charge_sum]
      simp [nsmul_eq_mul,mul_comm]

/-- The self-pairing to be removed from the direct term is nonnegative for the
mean-zero Ewald kernel. This uses the signed kernel through its Fourier multiplier. -/
theorem smooth_trial_pair_nonneg {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) :
    0 ≤ ∫ θ, smearedCharge S η X θ * smearedPotential S G η X θ ∂cellMeasure S := by
  let f := smearedCharge S η X
  let p := smearedPotential S G η X
  let F (x : Cell) : ℂ := f x
  let P (x : Cell) : ℂ := p x
  have hf : MemLp F 2 μcell := (Complex.continuous_ofReal.comp
    (continuous_of_isSmoothCell (smearedCharge_smooth S η X))).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hp : MemLp P 2 μcell := (Complex.continuous_ofReal.comp
    (continuous_of_isSmoothCell (smearedPotential_contDiff S hG η X))).memLp_of_hasCompactSupport (.of_compactSpace _)
  have sums := UnitAddTorus.hasSum_prod_mFourierCoeff (d:=Fin 3) (cellToLp hf) (cellToLp hp)
  have cv (A : Cell → ℂ) (ha : MemLp A 2 μcell) n :
      UnitAddTorus.mFourierCoeff (cellToLp ha : Cell → ℂ) n = coeff A n :=
    (mFourierCoeff_eq_coeff _ _).trans (coeff_congr_ae ha.coeFn_toLp n)
  change HasSum (fun n => (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (cellToLp hf : Cell → ℂ) n) *
    UnitAddTorus.mFourierCoeff (cellToLp hp : Cell → ℂ) n)
    (∫ x, (starRingEnd ℂ) (cellToLp hf x)*cellToLp hp x ∂μcell) at sums
  simp only [cv] at sums
  have val : (∫ x, (starRingEnd ℂ) (cellToLp hf x)*cellToLp hp x ∂μcell) =
      ((∫ x, f x*p x ∂μcell : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hp.coeFn_toLp] with x hx hy
    change (starRingEnd ℂ) (hf.toLp F x)*hp.toLp P x = _
    rw [hx,hy]
    simp [F,P]
  rw [val] at sums
  have realSum := Complex.hasSum_re sums
  have pos (n : Fin 3 → ℤ) : 0 ≤ ((starRingEnd ℂ) (coeff F n)*coeff P n).re := by
    have eqn : coeff P n = ((if n=0 then 0 else 4*Real.pi/(-S.lapSymbol n) : ℝ):ℂ)*coeff F n :=
      smearedPotential_fourier S hG η X n
    let c : ℝ := if n=0 then 0 else 4*Real.pi/(-S.lapSymbol n)
    have hc : 0 ≤ c := by
      have e : 0 ≤ -S.lapSymbol n := by simp [Lattice.lapSymbol,kin_nonneg S 0 n]
      dsimp [c]; split <;> positivity
    rw [eqn]
    change 0 ≤ ((starRingEnd ℂ) (coeff F n)*((c:ℂ)*coeff F n)).re
    rw [← mul_assoc,mul_comm _ (c:ℂ),mul_assoc,← Complex.normSq_eq_conj_mul_self,Complex.re_ofReal_mul]
    exact mul_nonneg hc (Complex.normSq_nonneg _)
  have base : 0 ≤ ∫ θ, f θ*p θ ∂μcell := by
    simpa only [Complex.ofReal_re] using (realSum.tsum_eq ▸ tsum_nonneg pos :
      0 ≤ ((∫ θ, f θ*p θ ∂μcell : ℝ):ℂ).re)
  rw [cellMeasure,integral_smul_measure]
  exact mul_nonneg ENNReal.toReal_nonneg base

end ThermalCrystals.PhysicalBoundary
