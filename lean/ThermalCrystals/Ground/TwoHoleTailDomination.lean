import ThermalCrystals.Ground.PhysicalConormalFamily
import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-!
# Domination of a conormal gate by a padded gate

The paid Lemma E needs a wider spectator operator `T` that dominates the gate's value,
its transverse cutoff derivatives and the chart form's spectator derivatives. In the physical
chart `T` is the value of a padded conormal gate, with a wider symbol `h` and a wider
y-cutoff `η'`. Pointwise domination of the symbols and cutoffs gives all three bounds.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

local notation "volY" => (volume : Measure Phys)
open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport

private theorem l2sq {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : Lp K 2 μ) : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  rw [← sqrt_integral_sq_lp v, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem l2sq_integrable {X K : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup K] (v : Lp K 2 μ) : Integrable (fun x => ‖v x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)

/-- A summed family of spectator symbols dominated in square sum by one symbol multiplies
to a family of columns dominated in square sum, with no factor of the family size. -/
theorem twoHoleColumnMult_sum_sq_le {S : Lattice} {n : ℕ} {ι : Type*} [Fintype ι] (d : ι → Rep n)
    (h : Rep n) {c : ℝ} (dom : ∀ q, (∑ i, (d i q)^2) ≤ c^2 * (h q)^2) (w : ColumnSpace' S n) :
    (∑ i, ‖twoHoleColumnMult S (d i) w‖^2) ≤ c^2 * ‖twoHoleColumnMult S h w‖^2 := by
  simp_rw [l2sq]
  rw [← integral_finsetSum _ (fun i _ => l2sq_integrable _), ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => l2sq_integrable _))
    ((l2sq_integrable _).const_mul _)
  filter_upwards [Filter.eventually_all.mpr fun i => twoHoleColumnMult_ae (S := S) (d i) w,
    twoHoleColumnMult_ae (S := S) h w] with p hd hh
  simp only [hd, hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul]
  calc (∑ i, (d i p.2.2.2)^2) * ‖w p‖^2 ≤ (c^2 * (h p.2.2.2)^2) * ‖w p‖^2 :=
        mul_le_mul_of_nonneg_right (dom _) (sq_nonneg _)
    _ = _ := by ring

/-- Pointwise domination of two `L²` representatives. -/
theorem lp_norm_sq_le_of_ae {K K' : Type*} [NormedAddCommGroup K] [NormedAddCommGroup K']
    (v : Lp K 2 volY) (v' : Lp K' 2 volY) {c : ℝ} (h : ∀ᵐ y ∂volY, ‖v y‖ ≤ c * ‖v' y‖) :
    ‖v‖^2 ≤ c^2 * ‖v'‖^2 := by
  have hc : ‖v‖ ≤ c * ‖v'‖ := Lp.norm_le_mul_norm_of_ae_le_mul h
  calc ‖v‖^2 ≤ (c*‖v'‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = _ := mul_pow ..

/-- A pointwise smaller spectator symbol multiplies to a smaller column. -/
theorem twoHoleColumnMult_norm_le {S : Lattice} {n : ℕ} {g h : Rep n} {c : ℝ}
    (dom : ∀ q, |g q| ≤ c * |h q|) (w : ColumnSpace' S n) :
    ‖twoHoleColumnMult S g w‖ ≤ c * ‖twoHoleColumnMult S h w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [twoHoleColumnMult_ae g w, twoHoleColumnMult_ae h w] with p hg hh
  rw [hg, hh, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (dom _) (norm_nonneg _)

namespace ColumnEngine.TransverseDomain
variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

omit [CompleteSpace Q] in
/-- A cutoff observation is dominated by a wider mask's value. -/
theorem observe_dom_value (T : K →L[ℂ] K) (f : Phys → ℝ) (mf : MemLp f ∞ volY)
    (TQ' : Q →L[ℂ] Q) (TK' : K →L[ℂ] K) (same' : ∀ q, E (TQ' q)=TK' (E q)) (self' : TK'.adjoint=TK')
    (f' : Phys → ℝ) (smooth' : ContDiff ℝ ∞ f') (compact' : HasCompactSupport f')
    {b c : ℝ} (hb : 0≤b) (dom : ∀ k, ‖T k‖ ≤ c*‖TK' k‖) (cut : ∀ y, |f y| ≤ b*|f' y|)
    (w : Lp K 2 volY) :
    ‖observe T f mf w‖^2 ≤ (b*c)^2*‖(mask E inj mY TQ' TK' same' self' f' smooth' compact').value w‖^2 := by
  apply lp_norm_sq_le_of_ae
  filter_upwards [observe_ae T f mf w, mask_value_ae E inj mY TQ' TK' same' self' f' smooth' compact' w]
    with y e e'
  rw [e, e', norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |f y| * ‖T (w y)‖ ≤ (b*|f' y|) * (c*‖TK' (w y)‖) :=
        mul_le_mul (cut y) (dom _) (norm_nonneg _) (mul_nonneg hb (abs_nonneg _))
    _ = _ := by ring

omit [CompleteSpace Q] in
/-- A mask's value is dominated by a wider mask's value. -/
theorem mask_value_dom (TQ : Q →L[ℂ] Q) (TK : K →L[ℂ] K) (same : ∀ q, E (TQ q)=TK (E q)) (self : TK.adjoint=TK)
    (f : Phys → ℝ) (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (TQ' : Q →L[ℂ] Q) (TK' : K →L[ℂ] K) (same' : ∀ q, E (TQ' q)=TK' (E q)) (self' : TK'.adjoint=TK')
    (f' : Phys → ℝ) (smooth' : ContDiff ℝ ∞ f') (compact' : HasCompactSupport f')
    {b c : ℝ} (hb : 0≤b) (dom : ∀ k, ‖TK k‖ ≤ c*‖TK' k‖) (cut : ∀ y, |f y| ≤ b*|f' y|)
    (w : Lp K 2 volY) :
    ‖(mask E inj mY TQ TK same self f smooth compact).value w‖^2 ≤
      (b*c)^2*‖(mask E inj mY TQ' TK' same' self' f' smooth' compact').value w‖^2 :=
  observe_dom_value E inj mY TK f (smooth.continuous.memLp_top_of_hasCompactSupport compact volume) TQ' TK' same' self' f' smooth' compact' hb dom cut w

omit [CompleteSpace Q] in
/-- A mask's transverse derivatives are dominated by a wider mask's value. -/
theorem mask_derivative_dom (TQ : Q →L[ℂ] Q) (TK : K →L[ℂ] K) (same : ∀ q, E (TQ q)=TK (E q)) (self : TK.adjoint=TK)
    (f : Phys → ℝ) (smooth : ContDiff ℝ ∞ f) (compact : HasCompactSupport f)
    (TQ' : Q →L[ℂ] Q) (TK' : K →L[ℂ] K) (same' : ∀ q, E (TQ' q)=TK' (E q)) (self' : TK'.adjoint=TK')
    (f' : Phys → ℝ) (smooth' : ContDiff ℝ ∞ f') (compact' : HasCompactSupport f')
    {b c : ℝ} (hb : 0≤b) (dom : ∀ k, ‖TK k‖ ≤ c*‖TK' k‖)
    (cut : ∀ j y, |cutoffPartial f j y| ≤ b*|f' y|) (j : Fin 3) (w : Lp K 2 volY) :
    ‖(mask E inj mY TQ TK same self f smooth compact).derivative j w‖^2 ≤
      (b*c)^2*‖(mask E inj mY TQ' TK' same' self' f' smooth' compact').value w‖^2 := by
  apply lp_norm_sq_le_of_ae
  filter_upwards [mask_derivative_ae E inj mY TQ TK same self f smooth compact j w,
    mask_value_ae E inj mY TQ' TK' same' self' f' smooth' compact' w] with y e e'
  rw [e, e', norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |cutoffPartial f j y| * ‖TK (w y)‖ ≤ (b*|f' y|) * (c*‖TK' (w y)‖) :=
        mul_le_mul (cut j y) (dom _) (norm_nonneg _) (mul_nonneg hb (abs_nonneg _))
    _ = _ := by ring

omit [CompleteSpace Q] in
/-- Summed cutoff observations by a dominated family of spectator operators are dominated
by a wider mask's value, with no factor of the family size. -/
theorem observe_sum_dom_value {ι : Type*} [Fintype ι] (T : ι → K →L[ℂ] K) (f : Phys → ℝ)
    (mf : MemLp f ∞ volY)
    (TQ' : Q →L[ℂ] Q) (TK' : K →L[ℂ] K) (same' : ∀ q, E (TQ' q)=TK' (E q)) (self' : TK'.adjoint=TK')
    (f' : Phys → ℝ) (smooth' : ContDiff ℝ ∞ f') (compact' : HasCompactSupport f')
    {b c : ℝ} (dom : ∀ k, (∑ i, ‖T i k‖^2) ≤ c^2*‖TK' k‖^2) (cut : ∀ y, |f y| ≤ b*|f' y|)
    (w : Lp K 2 volY) :
    (∑ i, ‖observe (T i) f mf w‖^2) ≤
      (b*c)^2*‖(mask E inj mY TQ' TK' same' self' f' smooth' compact').value w‖^2 := by
  simp_rw [l2sq]
  rw [← integral_finsetSum _ (fun i _ => l2sq_integrable _), ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => l2sq_integrable _))
    ((l2sq_integrable _).const_mul _)
  filter_upwards [Filter.eventually_all.mpr fun i => observe_ae (T i) f mf w,
    mask_value_ae E inj mY TQ' TK' same' self' f' smooth' compact' w] with y e e'
  simp only [e, e', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  have fb : (f y)^2 ≤ b^2*(f' y)^2 := by
    rw [← sq_abs (f y), ← sq_abs (f' y), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (cut y) 2
  calc (f y)^2 * (∑ i, ‖T i (w y)‖^2) ≤ (b^2*(f' y)^2) * (c^2*‖TK' (w y)‖^2) :=
        mul_le_mul fb (dom _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

end ColumnEngine.TransverseDomain

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "L" => Λ.supercell l hl

/-- The scaled physical spectator derivative is a cutoff observation of the embedded column. -/
theorem conormalSpectatorDerivative_eq_observe {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (g : Rep n) (η : Phys → ℝ) (hη : MemLp η ⊤ volY) (u : supported Q.Carrier mY) :
    Real.sqrt α • conormalSpectatorDerivative (Q:=Q) mY g η hη u =
      observe (twoHoleColumnMult L g) η hη ((conormalTransverseChart Q ha mY).embed u) := by
  let D := observe (twoHoleColumnMult L g) η hη
  let z := (conormalTransverseChart Q ha mY).embed u
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (Real.sqrt α) (conormalSpectatorDerivative (Q:=Q) mY g η hη u),
    conormalSpectatorDerivative_ae (Q:=Q) mY g η hη u,observe_ae (twoHoleColumnMult L g) η hη z,
    embed_ae (conormalEvaluation Q α) mY u] with y es ed eo ez
  change z y=Real.sqrt α • Q.evaluation (u.val y) at ez
  change D z y=η y • (twoHoleColumnMult L g) (z y) at eo
  let T := twoHoleColumnMult L g
  let w := Q.evaluation (u.val y)
  have eq₁ : Real.sqrt α • (conormalSpectatorDerivative (Q:=Q) mY g η hη u) y=Real.sqrt α • (η y • T w) :=
    congrArg ((Real.sqrt α) • ·) ed
  have eq₂ : D z y=η y • T (Real.sqrt α • w) := eo.trans (congrArg (fun t => η y • T t) ez)
  have rearrange : Real.sqrt α • (η y • T w)=η y • T (Real.sqrt α • w) := by
    rw [T.map_smul_of_tower,smul_comm (Real.sqrt α)]
  exact es.trans (eq₁.trans (rearrange.trans eq₂.symm))


/-- The padded gate dominates the value of the gate. -/
theorem conormalGate_value_dom {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g h : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (d' : FirstDerivatives L h) (sh : ∀ (π : Equiv.Perm (Fin n)) q, h (q ∘ π)=h q)
    {η η' : Phys → ℝ} (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (sm' : ContDiff ℝ ∞ η') (cp' : HasCompactSupport η')
    {b c : ℝ} (hb : 0≤b) (dom : ∀ q, |g q| ≤ c * |h q|) (cut : ∀ y, |η y| ≤ b*|η' y|)
    (v : Lp (ColumnSpace' L n) 2 volY) :
    ‖(conormalGate Q ha mY d sg η sm cp).value v‖^2 ≤
      (b*c)^2 * ‖(conormalGate Q ha mY d' sh η' sm' cp').value v‖^2 :=
  mask_value_dom _ _ mY _ _ _ _ η sm cp _ _ _ _ η' sm' cp' hb (twoHoleColumnMult_norm_le dom) cut v


/-- The padded gate dominates the transverse cutoff derivatives of the gate. -/
theorem conormalGate_derivative_dom {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g h : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π)=g q)
    (d' : FirstDerivatives L h) (sh : ∀ (π : Equiv.Perm (Fin n)) q, h (q ∘ π)=h q)
    {η η' : Phys → ℝ} (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η)
    (sm' : ContDiff ℝ ∞ η') (cp' : HasCompactSupport η')
    {b c : ℝ} (hb : 0≤b) (dom : ∀ q, |g q| ≤ c * |h q|) (cut : ∀ j y, |cutoffPartial η j y| ≤ b*|η' y|)
    (j : Fin 3) (v : Lp (ColumnSpace' L n) 2 volY) :
    ‖(conormalGate Q ha mY d sg η sm cp).derivative j v‖^2 ≤
      (b*c)^2 * ‖(conormalGate Q ha mY d' sh η' sm' cp').value v‖^2 :=
  mask_derivative_dom _ _ mY _ _ _ _ η sm cp _ _ _ _ η' sm' cp' hb (twoHoleColumnMult_norm_le dom) cut j v


/-- **Loss domination.** The square-summed spectator derivatives of the physical chart form
are dominated by the padded gate, uniformly in the number of spectators. -/
theorem conormalSpectatorDerivative_sum_dom {α : ℝ} (ha : 0<α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g h : Rep n} (d : FirstDerivatives L g)
    (d' : FirstDerivatives L h) (sh : ∀ (π : Equiv.Perm (Fin n)) q, h (q ∘ π)=h q)
    {η η' : Phys → ℝ} (hη : MemLp η ⊤ volY) (sm' : ContDiff ℝ ∞ η') (cp' : HasCompactSupport η')
    {b c : ℝ} (dom : ∀ q, (∑ i, ∑ j, (d.d i j q)^2) ≤ c^2 * (h q)^2) (cut : ∀ y, |η y| ≤ b*|η' y|)
    (u : supported Q.Carrier mY) :
    (∑ i : Fin (n*3), ‖Real.sqrt α • conormalSpectatorDerivative (Q:=Q) mY
        (d.d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) η hη u‖^2) ≤
      (b*c)^2 * ‖(conormalGate Q ha mY d' sh η' sm' cp').value
        ((conormalTransverseChart Q ha mY).embed u)‖^2 := by
  simp_rw [conormalSpectatorDerivative_eq_observe Q ha mY _ η hη u]
  refine observe_sum_dom_value (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY
    (fun i : Fin (n*3) => twoHoleColumnMult L (d.d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))
    η hη (conormalSpectatorMap Q d' sh) (twoHoleColumnMult L h) _ _ η' sm' cp' ?_ cut _
  intro k
  apply twoHoleColumnMult_sum_sq_le _ h _ k
  intro q
  calc (∑ i : Fin (n*3), (d.d (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 q)^2)
      = ∑ p : Fin n × Fin 3, (d.d p.1 p.2 q)^2 :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    _ = ∑ i, ∑ j, (d.d i j q)^2 := Fintype.sum_prod_type _
    _ ≤ _ := dom q

end GroundCell
end ThermalCrystals.Ground
