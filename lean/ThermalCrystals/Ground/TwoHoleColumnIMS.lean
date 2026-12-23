module

public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.Ground.TwoHoleColumnSum

/-! # The H¹ localization formula for the two-tag held form -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

variable {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ}

/-- The same spectator multiplier on each ensemble component and both tag spins. -/
def twoHoleColumnMult (S : Lattice) (g : Rep n) : ColumnSpace' S n →L[ℂ] ColumnSpace' S n :=
  spectatorMul' S n (fun p => g p.2.2.2)

theorem twoHoleColumnMult_ae (g : Rep n) (v : ColumnSpace' S n) :
    ⇑(twoHoleColumnMult S g v) =ᵐ[twoTagColumnMeasure S n] fun p => (g p.2.2.2 : ℂ) * v p :=
  spectatorMul'_coe (g.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (fun p => g.norm_coe_le_norm p.2.2.2) v

theorem twoHoleSlice_mult (g : Rep n) (v : ColumnSpace' S n) (k : ℕ) (s t : Fin 2) :
    twoHoleSlice (twoHoleColumnMult S g v) k s t = mult S g (twoHoleSlice v k s t) := by
  apply Lp.ext
  have hk := forall_of_count_ae (Measure.ae_ae_of_ae_prod (twoHoleColumnMult_ae g v)) k
  have hs := forall_of_count_ae (Measure.ae_ae_of_ae_prod hk) s
  have ht := forall_of_count_ae (Measure.ae_ae_of_ae_prod hs) t
  filter_upwards [twoHoleSlice_ae (twoHoleColumnMult S g v) k s t, twoHoleSlice_ae v k s t,
    mult_ae S g (twoHoleSlice v k s t), ht] with q h1 h2 h3 h4
  exact h1.trans (h4.trans ((congrArg (fun z : ℂ => (g q : ℂ)*z) h2.symm).trans h3.symm))

private theorem exchange_sums (F : Fin 2 → Fin 2 → Fin n → Fin 3 → ℝ) :
    (∑ s, ∑ t, ∑ i, ∑ j, F s t i j) = ∑ i, ∑ j, ∑ s, ∑ t, F s t i j := by
  calc _ = ∑ p : Fin 2 × Fin 2, ∑ d : Fin n × Fin 3, F p.1 p.2 d.1 d.2 := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ d : Fin n × Fin 3, ∑ p : Fin 2 × Fin 2, F p.1 p.2 d.1 d.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

private theorem hasSum_gradient_cost {g : Rep n} (G : FirstDerivatives S g)
    (v : ColumnSpace' S n) :
    HasSum (fun k => ∑ s : Fin 2, ∑ t : Fin 2, ∑ i, ∑ j,
      ‖mult S (G.d i j) (twoHoleSlice v k s t)‖^2)
      (∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) v‖^2) := by
  have h := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_norm_sq_twoHoleSlice (twoHoleColumnMult S (G.d i j) v)
  refine h.congr_fun fun k => ?_
  simpa only [twoHoleSlice_mult] using (exchange_sums (fun s t i j =>
    ‖mult S (G.d i j) (twoHoleSlice v k s t)‖^2))

/-- A real symmetric C¹ spectator multiplier preserves the fixed exterior form domain. -/
theorem TwoHoleFormDomain.mult {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v)
    {g : Rep n} (G : FirstDerivatives S g)
    (hsym : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) :
    TwoHoleFormDomain c R δ (twoHoleColumnMult S g v) where
  fermion k s t := by rw [twoHoleSlice_mult]; exact mult_mem_fermion g hsym (hv.fermion k s t)
  memH1 k s t := by rw [twoHoleSlice_mult]; exact (G.mult_H1 _ (hv.memH1 k s t)).1
  kin_summable := by
    simp only [twoHoleSlice_mult]
    have h := ((hasSum_gradient_cost G v).summable).add (hv.kin_summable.mul_left (2 * ‖SmoothMultiplier.mult S g‖^2))
    refine Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
      (sectorKin_self_nonneg S _).2) (fun k => ?_) h
    change _ ≤ (∑ s : Fin 2, ∑ t : Fin 2, ∑ i, ∑ j, ‖SmoothMultiplier.mult S (G.d i j) (twoHoleSlice v k s t)‖^2) +
      (2 * ‖SmoothMultiplier.mult S g‖^2) * (∑ s : Fin 2, ∑ t : Fin 2, (sectorKin S (twoHoleSlice v k s t) (twoHoleSlice v k s t)).re)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => G.kinetic_le _ (hv.memH1 k s t)
  exterior := by
    filter_upwards [twoHoleColumnMult_ae g v, hv.exterior] with p he hz hp
    rw [he, hz hp, mul_zero]

theorem kinetic_pair_summable {u v : ColumnSpace' S n} (hu : TwoHoleFormDomain c R δ u)
    (hv : TwoHoleFormDomain c R δ v) : Summable (fun k => ∑ s : Fin 2, ∑ t : Fin 2,
      sectorKin S (twoHoleSlice u k s t) (twoHoleSlice v k s t)) := by
  apply Summable.of_norm_bounded (hu.kin_summable.add hv.kin_summable)
  intro k
  simp only [← Finset.sum_add_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
      norm_sectorKin_le_energy (hu.memH1 k s t) (hv.memH1 k s t)))

private theorem hasSum_re_kinetic {u v : ColumnSpace' S n} (hu : TwoHoleFormDomain c R δ u)
    (hv : TwoHoleFormDomain c R δ v) : HasSum (fun k => ∑ s : Fin 2, ∑ t : Fin 2,
      (sectorKin S (twoHoleSlice u k s t) (twoHoleSlice v k s t)).re) (twoHoleKineticPair u v).re := by
  simpa only [twoHoleKineticPair, Complex.reCLM_apply, Complex.re_sum] using
    Complex.reCLM.hasSum (kinetic_pair_summable hu hv).hasSum

/-- The cost of localizing a vector of the exterior domain is the spectator gradient term summed
over the full column, including both tag spins. -/
theorem twoHoleKineticForm_ims {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v)
    {g : Rep n} (G : FirstDerivatives S g) (hsym : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) :
    twoHoleKineticForm (twoHoleColumnMult S g v) =
      (twoHoleKineticPair v (twoHoleColumnMult S g (twoHoleColumnMult S g v))).re +
      (1/2 : ℝ) * ∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) v‖^2 := by
  have hgv := hv.mult G hsym
  have rhs := (hasSum_re_kinetic hv (hgv.mult G hsym)).add ((hasSum_gradient_cost G v).mul_left (1/2 : ℝ))
  apply (hasSum_re_kinetic hgv hgv).unique
  refine rhs.congr_fun fun k => ?_
  simp only [twoHoleSlice_mult, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by
    simpa only [Finset.mul_sum] using G.ims _ (hv.memH1 k s t)

/-- The localization formula of the held regular form for one real `C¹` multiplier, including
at either regularized centre. The mixed term uses exactly the same Coulomb representative. -/
theorem GroundCell.twoHoleRegularForm_ims {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (hN : M.q*l^3=n+2)
    (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (Z ζ : ℝ) (x y : Phys)
    {v : ColumnSpace' (Λ.supercell l hl) n} (hv : TwoHoleFormDomain c R δ v) {g : Rep n}
    (G : FirstDerivatives (Λ.supercell l hl) g)
    (hsym : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) :
    let mul := twoHoleColumnMult (Λ.supercell l hl) g
    E.twoHoleRegularForm hN green c R Z ζ x y (mul v) =
      (E.twoHoleRegularFormPair hN green c R Z ζ x y v (mul (mul v))).re +
        (1/2 : ℝ) * ∑ i, ∑ j, ‖twoHoleColumnMult (Λ.supercell l hl) (G.d i j) v‖^2 := by
  let L := Λ.supercell l hl
  let mul := twoHoleColumnMult L g
  let V (p : TwoColumnIndex n) := E.twoHoleRegularPotential hN green c R Z ζ x y p.2.2.2
  have pot : (fun p : TwoColumnIndex n => (V p : ℂ) * (starRingEnd ℂ (v p) * mul (mul v) p)) =ᵐ[twoTagColumnMeasure L n]
      fun p => ((V p * ‖mul v p‖^2 : ℝ) : ℂ) := by
    filter_upwards [twoHoleColumnMult_ae g v, twoHoleColumnMult_ae g (mul v)] with p h1 h2
    change mul v p = _ at h1
    change mul (mul v) p = _ at h2
    rw [h2, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    push_cast
    rw [← Complex.conj_mul']
    ring
  have kin := twoHoleKineticForm_ims hv G hsym
  change twoHoleKineticForm (mul v) + (∫ p, V p * ‖mul v p‖^2 ∂twoTagColumnMeasure L n) =
    (twoHoleKineticPair v (mul (mul v)) +
      ∫ p, (V p : ℂ) * (starRingEnd ℂ (v p) * mul (mul v) p) ∂twoTagColumnMeasure L n).re + _
  rw [integral_congr_ae pot, integral_complex_ofReal, Complex.add_re, Complex.ofReal_re]
  linarith

end ThermalCrystals.Ground
