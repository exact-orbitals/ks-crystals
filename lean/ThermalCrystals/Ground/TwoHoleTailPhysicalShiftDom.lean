import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticFactor
import ThermalCrystals.Ground.NormingFormMultiplier
import ThermalCrystals.Ground.TwoHoleTailPhysicalMaskFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalScaledMask

/-!
# Full graph-norm domination of the shifted physical gate

The y-source mass `yMass` carries the shifted gate `J₂ = η_h(y) · g_j(q)` of pad `j` (cutoff moved
by the step, spectator symbol unchanged). `physical_yMass_le_wider_sections` needs it dominated by
the wider gate `J' = η'(y) · g_{j+1}(q)` in the **full** graph norm:
`‖χ r • J₂ f‖² ≤ B ‖ψ r • J'.full f‖²`.

`physical_shift_full_dom` proves this from
* a division-free spectator factor `m · g_{j+1} = g_j` with `|m| ≤ 1` and slot gradients
  `Σ |∂ m|² ≤ Lm` (for the rung gates: `twoHoleGateRep_factor`, `twoHoleGate_first_sq_le`);
* the transverse margin `η_h η' = η_h` (`η'` one on the support of `η_h`);
* sup bounds `|η_h| ≤ A`, `|∂η_h| ≤ A'` (unchanged by the shift).

The constant is `B = A² (4 + Lm) + 6 A'² α + 2 A²`: the spectator factor costs `4 + Lm` on the
norming carrier (`normingExteriorForm_multiplier`, the IMS with the complementary multiplier),
at most `1` on the column space and the embedding at most `√α`. Nothing depends on the step.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain LiftRegularity
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C)
local notation "L" => Λ.supercell l hl
local notation "volY" => (volume : Measure Phys)

/-- The lifted spectator multipliers compose like their symbols. -/
theorem conormalSpectatorMap_comp {a b c : Rep n} (da : FirstDerivatives L a)
    (sa : ∀ (π : Equiv.Perm (Fin n)) q, a (q ∘ π) = a q) (db : FirstDerivatives L b)
    (sb : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q) (dc : FirstDerivatives L c)
    (sc : ∀ (π : Equiv.Perm (Fin n)) q, c (q ∘ π) = c q) (fac : ∀ q, a q * b q = c q)
    (u : Q.Carrier) :
    conormalSpectatorMap Q da sa (conormalSpectatorMap Q db sb u) = conormalSpectatorMap Q dc sc u := by
  apply physicalEvaluation_injective Q
  change Q.evaluation _ = Q.evaluation _
  rw [conormalSpectatorMap_act, conormalSpectatorMap_act, conormalSpectatorMap_act,
    columnMult_apply_of_symbol_factor fac]

/-- **The norming IMS bound of a spectator multiplier.** `|g| ≤ 1` and `Σ |∂g|² ≤ Lg` give
`‖g‖_{Q → Q} ≤ √(4 + Lg)`. -/
theorem norm_conormalSpectatorMap_le {g : Rep n} (d : FirstDerivatives L g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) (range : ∀ q, |g q| ≤ 1)
    {Lg : ℝ} (hLg : 0 ≤ Lg) (bound : ∀ q, ∑ i, ∑ j, (d.d i j q)^2 ≤ Lg) :
    ‖conormalSpectatorMap Q d sg‖ ≤ Real.sqrt (4 + Lg) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  obtain ⟨v, hv, size⟩ := Γ.normingExteriorForm_multiplier Q d range sg bound u
  have e : conormalSpectatorMap Q d sg u = v := by
    apply physicalEvaluation_injective Q
    change Q.evaluation _ = Q.evaluation _
    rw [conormalSpectatorMap_act, hv]
  rw [e]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  have ev : ‖Q.evaluation u‖ ≤ ‖u‖ :=
    (Q.evaluation.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  have sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 ev
  linarith only [size, mul_le_mul_of_nonneg_left sq hLg]

/-- The normalized evaluation has norm at most `√α`. -/
theorem norm_conormalEvaluation_le (α : ℝ) : ‖conormalEvaluation Q α‖ ≤ Real.sqrt α := by
  unfold conormalEvaluation
  refine (norm_smul_le (Real.sqrt α) Q.evaluation).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg α)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg α) Q.contractive

theorem conormalEvaluation_act (α : ℝ) {g : Rep n} (d : FirstDerivatives L g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q) (u : Q.Carrier) :
    conormalEvaluation Q α (conormalSpectatorMap Q d sg u) =
      twoHoleColumnMult L g (conormalEvaluation Q α u) := by
  change Real.sqrt α • Q.evaluation (conormalSpectatorMap Q d sg u) =
    twoHoleColumnMult L g (Real.sqrt α • Q.evaluation u)
  rw [conormalSpectatorMap_act, ContinuousLinearMap.map_smul_of_tower]

/-- The constant for the second, kinetic integrand of the drift mass. -/
theorem physical_embed_sq_le {α : ℝ} (ha : 0 < α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) :
    ‖(conormalTransverseChart Q ha mY).embed‖ ^ 2 ≤ α :=
  supported_embed_sq_le (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY
    ha.le (norm_conormalEvaluation_le Q α)

/-- **Full graph-norm domination of the shifted gate by the wider gate.** The shifted pad-`j` gate
`(η_h, g)` is dominated by the pad-`(j+1)` gate `(η', g')` in the full graph norm, given the
division-free factor `m · g' = g` and the transverse margin. The constant does not depend on the
shift. -/
theorem physical_shift_full_dom {α : ℝ} (ha : 0 < α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g g' m : Rep n} (d : FirstDerivatives L g) (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives L g') (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    (dm : FirstDerivatives L m) (sm : ∀ (π : Equiv.Perm (Fin n)) q, m (q ∘ π) = m q)
    (fac : ∀ q, m q * g' q = g q) (range : ∀ q, |m q| ≤ 1)
    {Lm : ℝ} (hLm : 0 ≤ Lm) (bound : ∀ q, ∑ i, ∑ j, (dm.d i j q)^2 ≤ Lm)
    (ηh η' : Phys → ℝ) (sηh : ContDiff ℝ ∞ ηh) (cηh : HasCompactSupport ηh)
    (sη' : ContDiff ℝ ∞ η') (cη' : HasCompactSupport η')
    (flat : ∀ y, ηh y * η' y = ηh y)
    {A A' : ℝ} (hA : ∀ y, |ηh y| ≤ A) (hA' : ∀ y i, |cutoffPartial ηh i y| ≤ A')
    (χ ψ : ℝ → ℝ) (hχψ : ∀ r, |χ r| ≤ ψ r) :
    ScaledMaskDom (conormalGate Q ha mY d sg ηh sηh cηh).full
      (conormalGate Q ha mY d' sg' η' sη' cη').full χ ψ
      (A ^ 2 * (4 + Lm) + 6 * (A' ^ 2 * α) + 2 * A ^ 2) :=
  scaled_mask_dom_of_factor (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY
    (conormalSpectatorMap Q dm sm) (twoHoleColumnMult L m) (conormalEvaluation_act Q α dm sm)
    (isSelfAdjoint_twoHoleColumnMult L m).adjoint_eq ηh sηh cηh
    (conormalSpectatorMap Q d' sg') (twoHoleColumnMult L g') (conormalEvaluation_act Q α d' sg')
    (isSelfAdjoint_twoHoleColumnMult L g').adjoint_eq η' sη' cη'
    (conormalSpectatorMap Q d sg) (twoHoleColumnMult L g) (conormalEvaluation_act Q α d sg)
    (isSelfAdjoint_twoHoleColumnMult L g).adjoint_eq
    (conormalSpectatorMap_comp Q dm sm d' sg' d sg fac) flat hA hA' hLm ha.le
    (norm_conormalSpectatorMap_le Q dm sm range hLm bound) (norm_twoHoleColumnMult_le_one (Λ := Λ) (l := l) (hl := hl) range)
    (norm_conormalEvaluation_le Q α) χ ψ hχψ

end ThermalCrystals.Ground.GroundCell
