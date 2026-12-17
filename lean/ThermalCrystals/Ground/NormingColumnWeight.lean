import ThermalCrystals.Ground.NormingResolventWeight
import ThermalCrystals.Ground.TwoHoleColumnIMS

/-! # Physical multiplier costs and separated columns for the frozen two-hole resolvent -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
variable {S : Lattice} {n : ℕ}

private theorem norm_sq_column (u : ColumnSpace' S n) :
    ‖u‖^2 = ∫ p, ‖u p‖^2 ∂columnMeasure' S n := by
  simpa only [Lp.toLp_coeFn] using norm_sq_toLp (Lp.memLp u)

/-- The IMS gradient cost on the full exterior column includes all spectator indices
and components; the bound uses the pointwise total gradient and retains its constant. -/
theorem normingColumn_gradient_cost {g : Rep n} (G : FirstDerivatives S g) (u : ColumnSpace' S n)
    (L : ℝ) (bound : ∀ q, (∑ i, ∑ j, (G.d i j q)^2) ≤ L*(g q)^2) :
    (∑ i, ∑ j, ‖twoHoleColumnMult S (G.d i j) u‖^2) ≤ L*‖twoHoleColumnMult S g u‖^2 := by
  let μ := columnMeasure' S n
  let cost (a : Rep n) (p : ColumnIndex' n) := (a p.2.2.2)^2 * ‖u p‖^2
  have rep (a : Rep n) : (fun p => ‖twoHoleColumnMult S a u p‖^2) =ᵐ[μ] cost a := by
    filter_upwards [twoHoleColumnMult_ae a u] with p hp
    simp [hp,cost,norm_mul,mul_pow,Real.norm_eq_abs]
  have hi (a : Rep n) : Integrable (cost a) μ := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (twoHoleColumnMult S a u))).congr (rep a)
  have norm (a : Rep n) : ‖twoHoleColumnMult S a u‖^2 = ∫ p, cost a p ∂μ :=
    (norm_sq_column _).trans (integral_congr_ae (rep a))
  simp_rw [norm]
  rw [←integral_const_mul]
  calc _ = ∫ p, ∑ i, ∑ j, cost (G.d i j) p ∂μ := by
             rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (G.d i j)))]
             simp only [integral_finsetSum _ (fun j _ => hi (G.d _ j))]
       _ ≤ _ := by
         apply integral_mono (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi (G.d i j))))
           ((hi g).const_mul L)
         intro p
         simp only [cost,← Finset.sum_mul,← mul_assoc]
         exact mul_le_mul_of_nonneg_right (bound _) (sq_nonneg _)

/-- The weighted IMS inequality for the native regular form, with its kinetic factor 1/2. -/
theorem GroundCell.twoHoleRegularForm_weighted {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl) (hN : M.q*l^3=n+2)
    (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (Z ζ : ℝ) (x y : Phys)
    {c R : Cell} {δ : ℝ} {v : ColumnSpace' (Λ.supercell l hl) n} (hv : TwoHoleFormDomain c R δ v)
    {g : Rep n} (G : FirstDerivatives (Λ.supercell l hl) g)
    (symmetric : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) (α : ℝ)
    (bound : ∀ q, (∑ i, ∑ j, (G.d i j q)^2) ≤ α^2*(g q)^2) :
    let W := twoHoleColumnMult (Λ.supercell l hl) g
    E.twoHoleRegularForm hN green c R Z ζ x y (W v) ≤
      (E.twoHoleRegularFormPair hN green c R Z ζ x y v (W (W v))).re + α^2/2*‖W v‖^2 := by
  dsimp only
  rw [E.twoHoleRegularForm_ims hN green Z ζ x y hv G symmetric]
  linarith only [normingColumn_gradient_cost G v (α^2) bound]

end ThermalCrystals.Ground
