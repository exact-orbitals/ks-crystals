import ThermalCrystals.Ground.OneHoleJetLiftHigher
import ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge

/-! # Three-dimensional readout of the differentiated one-hole increment

The only new radial column is the physical radial derivative minus the
normalization term d/r and plus the logarithmic derivative of the gauge.
The derivative on the test cutoff is charged to the undifferentiated
column. The direction cosine on the remaining column is contractive.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private realModeCoefficient_sub from ThermalCrystals.Ground.PhysicalModeRadialMultiplier
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
open private id_on_column realMode_local_map from ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private lift_direction_le from ThermalCrystals.Ground.OneHoleJetLiftDrift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

/-- Radial derivative in physical dimension three, including both scalar
corrections. Only its mass on the support ball is used in the estimate. -/
def oneHoleRadialRow (d : ℕ) (κ : ℝ) (q : Column 3 H) (g : Fin 3 → Column 3 H) :
    Column 3 H :=
  jetColumn (radialGradientField (fun i => g i)) - (parentPrimaryPole (d : ℝ) q - κ • q)

private theorem radial_coeff (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ)
    (q : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN q (fun i => g i)) :
    ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)),
      realModeCoefficient ⟨d,a⟩ (oneHoleRadialRow d κ q g) ‖X‖ =
        realModeCoefficient ⟨d,a⟩ (radialGradientField (fun i => g i)) ‖X‖ -
          ((d : ℝ) / ‖X‖ - κ) • realModeCoefficient ⟨d,a⟩ q ‖X‖ := by
  let r := radialGradientField (fun i => ⇑(g i))
  let t := parentPrimaryPole (d : ℝ) q - κ • q
  have hr : ⇑(jetColumn r) =ᵐ[volume] fun x => (1 : ℝ) • r x := by
    simp only [one_smul]
    exact jetColumn_ae (radialGradientField_memLp (fun i => Lp.memLp (g i)))
  have ht : ⇑t =ᵐ[volume] fun x => ((d : ℝ) / ‖x‖ - κ) • q x := by
    filter_upwards [Lp.coeFn_sub (parentPrimaryPole (d : ℝ) q) (κ • q),
      parentPrimaryPole_ae (d : ℝ) q g weak, Lp.coeFn_smul κ q] with x sub pole sm
    exact sub.trans (by simp only [Pi.sub_apply,pole,sm,Pi.smul_apply,sub_smul,div_eq_mul_inv,mul_smul])
  have a₀ := realModeCoefficient_sub ⟨d,a⟩ (jetColumn r) t
  have a₁ := realModeCoefficient_radial_mul ⟨d,a⟩ (fun _ => 1) (jetColumn r) r hr
  have a₂ := realModeCoefficient_radial_mul ⟨d,a⟩ (fun b => (d : ℝ) / b - κ) t q ht
  filter_upwards [ae_lifted_radius d a₀, ae_lifted_radius d a₁, ae_lifted_radius d a₂]
    with X e h k
  exact e.trans (by rw [h,k,one_smul])

private theorem radial_gauge_algebra (κ b r t u : ℝ) (v w : H) :
    (κ*b) • (u • (r • v)) + u • (b • (r • (w - t • v))) =
      b • (u • (r • (w - (t-κ) • v))) := by
  module

-- First identify the ungated radial derivative. The weak derivative is
-- that of the normalized coefficient, before cutting off or regauging.
private theorem radial_jet_rule (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ)
    (q : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN q (fun i => g i)) :
    let f := jetColumn (normalizedRealMode d a q)
    let v := jetColumn (normalizedRealMode d a (oneHoleRadialRow d κ q g))
    ∃ df : Fin (2*d+3) → Column (2*d+3) H,
      HasHilbertWeakGradientN f (fun i => df i) ∧
      ∀ i, ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)),
        (κ * cuspDirection i X) • (cuspGauge κ X • f X) + cuspGauge κ X • df i X =
          cuspDirection i X • (cuspGauge κ X • v X) := by
  intro f v
  refine Exists.elim (normalizedRealMode_gradient d a q g weak) (fun df data => ?_)
  refine ⟨df,data.1,?_⟩
  intro i
  let s := oneHoleRadialRow d κ q g
  have vf : ⇑f =ᵐ[volume] normalizedRealMode d a q := jetColumn_ae (realMode_form_mass d a q).1
  have vv : ⇑v =ᵐ[volume] normalizedRealMode d a s := jetColumn_ae (realMode_form_mass d a s).1
  filter_upwards [data.2 i, vf, vv, radial_coeff d a κ q g weak] with X t r p c
  have dr : df i X = cuspDirection i X • (‖X‖⁻¹^d •
      (realModeCoefficient ⟨d,a⟩ (radialGradientField (fun j => g j)) ‖X‖ -
        ((d : ℝ)/‖X‖) • realModeCoefficient ⟨d,a⟩ q ‖X‖)) := t
  have rv : v X = ‖X‖⁻¹^d • realModeCoefficient ⟨d,a⟩ (oneHoleRadialRow d κ q g) ‖X‖ := p
  rw [dr, r, rv, c]
  exact radial_gauge_algebra κ (cuspDirection i X) (‖X‖⁻¹^d) ((d : ℝ)/‖X‖)
    (cuspGauge κ X) (realModeCoefficient ⟨d,a⟩ q ‖X‖)
    (realModeCoefficient ⟨d,a⟩ (radialGradientField (fun j => g j)) ‖X‖)

section
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem cut_direction_bound (i : Fin n) (φ : Cutoff n) (v b : Column n Y)
    {U : Set (Space n)} (inside : tsupport (⇑φ) ⊆ U)
    (read : ∀ᵐ X ∂volume, X ∈ U → v X = cuspDirection i X • b X) :
    ‖cutColumn φ v‖ ≤ ‖cutColumn φ b‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutColumn_ae φ v, cutColumn_ae φ b, read] with X h k e
  have hv : cutColumn φ v X = φ X • v X := h
  have hb : cutColumn φ b X = φ X • b X := k
  rw [hv,hb]
  by_cases hx : X ∈ U
  · rw [e hx, smul_comm (φ X) (cuspDirection i X), norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (lift_direction_le i X)
  · have hz : φ X = 0 := image_eq_zero_of_notMem_tsupport (fun t => hx (inside t))
    rw [hz, zero_smul, zero_smul]

private theorem cut_gauge_gradient (hn : 2 ≤ n) (κ : ℝ)
    (f v : Column n Y) (df : Fin n → Column n Y)
    (wf : HasHilbertWeakGradientN f (fun i => df i))
    (rule : ∀ i, ∀ᵐ X ∂(volume : Measure (Space n)),
      (κ * cuspDirection i X) • (cuspGauge κ X • f X) + cuspGauge κ X • df i X =
        cuspDirection i X • (cuspGauge κ X • v X))
    (χ φ : Cutoff n) {U : Set (Space n)}
    (plateau : ∀ x ∈ U, ⇑χ =ᶠ[𝓝 x] fun _ => 1) (inside : tsupport (⇑φ) ⊆ U) :
    ∃ dp : Fin n → Column n Y,
      HasHilbertWeakGradientN (cutColumn φ (cuspSourceColumn κ χ f)) (fun i => dp i) ∧
      ∀ i, ‖dp i‖ ≤ ‖cutColumn (cutDeriv i φ) (cuspSourceColumn κ χ f)‖ +
        ‖cutColumn φ (cuspSourceColumn κ χ v)‖ := by
  let I := ContinuousLinearMap.id ℝ Y
  let w := energyOf I f df (by dsimp only [I]; rw [id_on_column]; exact wf)
  have base : energyValue I w = f := id_on_column f
  have grad (i : Fin n) : energyGradient I i w = df i := gradient_rowsOf _ _ _
  refine Exists.elim (exists_cusp_on_plateau hn I κ χ w U plateau) (fun u data => ?_)
  have same (ψ : Cutoff n) (sub : tsupport (⇑ψ) ⊆ U) :
      cutColumn ψ (energyValue I u) = cutColumn ψ (cuspSourceColumn κ χ f) := by
    apply Lp.ext
    filter_upwards [cutColumn_ae ψ (energyValue I u),cutColumn_ae ψ (cuspSourceColumn κ χ f),
      data.2.1,cuspSourceColumn_plateau κ χ f U plateau] with X e b h t
    rw [e,b]
    change ψ X • energyValue I u X = ψ X • cuspSourceColumn κ χ f X
    by_cases hx : X ∈ U
    · rw [h hx,base,t hx]
    · have hz : ψ X = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (sub h))
      rw [hz,zero_smul,zero_smul]
  have cut := cutColumn_gradient φ (energyValue I u) (fun i => energyGradient I i u)
    (energyValue_gradient I u)
  rw [same φ inside] at cut
  refine ⟨fun i => cutColumn (cutDeriv i φ) (energyValue I u) +
    cutColumn φ (energyGradient I i u), cut, ?_⟩
  intro i
  have sub : tsupport (cutDeriv i φ) ⊆ U :=
    (tsupport_fderiv_apply_subset (f := ⇑φ) ℝ (EuclideanSpace.single i (1:ℝ))).trans inside
  have read : ∀ᵐ X ∂volume, X ∈ U →
      energyGradient I i u X = cuspDirection i X • cuspSourceColumn κ χ v X := by
    filter_upwards [data.2.2 i,rule i,cuspSourceColumn_plateau κ χ v U plateau] with X h t p hx
    rw [h hx, base, grad i, p hx]
    exact t
  exact (norm_add_le _ _).trans (add_le_add (le_of_eq (congrArg norm (same _ sub)))
    (cut_direction_bound i φ _ _ inside read))

end

/-- The gauged radial row pays every Cartesian derivative with coefficient
one, plus the test-cutoff derivative of the original source. -/
theorem oneHole_radial_row_gradient (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ)
    (q : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN q (fun i => g i))
    {R : ℝ} (χ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (inside : tsupport (⇑φ) ⊆ ball 0 R) :
    let P := fun f : Column 3 H => cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a f))
    ∃ dp : Fin (2*d+3) → Column (2*d+3) H,
      HasHilbertWeakGradientN (cutColumn φ (P q)) (fun i => dp i) ∧
      ∀ i, ‖dp i‖ ≤ ‖cutColumn (cutDeriv i φ) (P q)‖ +
        ‖cutColumn φ (P (oneHoleRadialRow d κ q g))‖ := by
  intro P
  refine Exists.elim (radial_jet_rule d a κ q g weak) (fun df data => ?_)
  exact cut_gauge_gradient (n := 2*d+3) (by omega) κ (jetColumn (normalizedRealMode d a q))
    (jetColumn (normalizedRealMode d a (oneHoleRadialRow d κ q g))) df data.1 data.2
    χ φ plateau inside

/-- Scalar subtraction commutes with the normalized harmonic projection. -/
private theorem normalized_sub (d : ℕ) (a : Fin (2*d+1)) (t : ℝ) (A P : Column 3 H) :
    ∀ᵐ X ∂volume, normalizedRealMode d a (A - t • P) X =
      normalizedRealMode d a A X - t • normalizedRealMode d a P X := by
  have mult : ⇑(t • P : Column 3 H) =ᵐ[volume] fun x => t • P x := Lp.coeFn_smul t P
  have sub := realModeCoefficient_sub ⟨d,a⟩ A (t • P)
  have rad := realModeCoefficient_radial_mul ⟨d,a⟩ (fun _ => t) (t • P : Column 3 H) P mult
  filter_upwards [ae_lifted_radius d sub,ae_lifted_radius d rad] with X e h
  simp only [normalizedRealMode,e,h,smul_sub,smul_comm (‖X‖⁻¹ ^ d) t]

private theorem gauged_proj_read (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) {R : ℝ}
    (χ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (s : Column 3 H) :
    ∀ᵐ X ∂volume, X ∈ ball 0 R →
      cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a s)) X =
        cuspGauge κ X • normalizedRealMode d a s X := by
  filter_upwards [cuspSourceColumn_plateau κ χ (jetColumn (normalizedRealMode d a s))
    (ball 0 R) plateau, jetColumn_ae (show MemLp (normalizedRealMode d a s) 2 volume from
      (realMode_form_mass d a s).1)] with X h e hx
  exact (h hx).trans (congrArg (cuspGauge κ X • ·) e)

/-- Cutoff payment for the radial row in terms of its physical ball mass. -/
theorem oneHole_radial_row_mass (d : ℕ) (a : Fin (2*d+1)) {Z : ℝ} (hZ : 0 ≤ Z)
    {R B D : ℝ} (χ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (inside : tsupport (⇑φ) ⊆ ball 0 R) (hφ : ∀ X, |φ X| ≤ D)
    (s : Column 3 H) (hB : 0 ≤ B)
    (mass : (∫⁻ x in ball (0 : Phys) R, ‖s x‖ₑ ^ 2) ≤ ENNReal.ofReal B) :
    let κ := oneHoleCuspRate Z d
    ‖cutColumn φ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a s)))‖ ≤
      Real.sqrt (D^2 * ((partialWaveArea d).toReal * Real.exp (κ * R)^2 * B)) := by
  intro κ
  have e := oneHole_lift_projected_cut_le Z hZ s (ContinuousLinearMap.id ℂ H)
    d a hB mass χ plateau φ inside hφ
  let u := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a s))
  have eq : ((ContinuousLinearMap.id ℂ H).restrictScalars ℝ).compLpL 2 volume u = u :=
    Lp.ext (((ContinuousLinearMap.id ℂ H).restrictScalars ℝ).coeFn_compLpL u)
  change ‖cutColumn φ (((ContinuousLinearMap.id ℂ H).restrictScalars ℝ).compLpL 2 volume u)‖^2 ≤ _ at e
  rw [eq] at e
  exact Real.le_sqrt_of_sq_le e

-- Subtract the scalar part on the physical column before taking the
-- angular coefficient. The spectator operator K stays outside the product.
private theorem increment_parent_read {R : ℝ} (t : ℝ) (K : H →L[ℝ] H)
    (P A u : Column 3 H) (v : Phys → H) (X : Phys → H → H)
    (rep : ∀ᵐ x ∂volume, x ∈ ball 0 R → u x = -K (X x (v x)))
    (read : ∀ᵐ x ∂volume, x ∈ ball 0 R → P x = v x)
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 R → A x = (t : ℂ) • P x - X x (P x)) :
    ∀ᵐ x ∂volume, x ∈ ball 0 R → u x = K ((A - t • P : Column 3 H) x) := by
  filter_upwards [rep,read,act,Lp.coeFn_sub A (t • P),Lp.coeFn_smul t P] with x h e k s m hx
  have minus : (A - t • P : Column 3 H) x = A x - t • P x := by
    rw [s, Pi.sub_apply, m, Pi.smul_apply]
  rw [h hx, minus, k hx, Complex.coe_smul, sub_right_comm, sub_self, zero_sub, map_neg, e hx]

private theorem increment_gauge_cut (d : ℕ) (a : Fin (2*d+1)) (κ t : ℝ)
    (K : H →L[ℝ] H) (P A u : Column 3 H) (F V : Column (2*d+3) H)
    {R : ℝ} (χ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (localRep : ∀ᵐ x ∂volume, x ∈ ball 0 R → u x = K ((A - t • P : Column 3 H) x))
    (val : ∀ᵐ X ∂volume, X ∈ ball 0 R → V X = cuspGauge κ X • normalizedRealMode d a P X)
    (src : F = cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a A))) :
    tagMaskedColumn φ K (F - t • V) =
      cutColumn φ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a u))) := by
  subst F
  let f := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a u))
  let g := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a A))
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae φ K (g - t • V),cutColumn_ae φ f,
    Lp.coeFn_sub g (t • V),Lp.coeFn_smul t V,val,gauged_proj_read d a κ χ plateau A,
    realMode_local_map d a K (A - t • P) u R localRep,normalized_sub d a t A P,
    gauged_proj_read d a κ χ plateau u] with X e h s m v r j k proj
  change tagMaskedColumn φ K (g - t • V) X = cutColumn φ f X
  rw [e,h]
  change φ X • K ((g - t • V : Column (2*d+3) H) X) = φ X • f X
  by_cases hx : X ∈ ball (0 : PartialWaveSpace d) R
  · have hf : f X = cuspGauge κ X • normalizedRealMode d a u X := proj hx
    have hg : g X = cuspGauge κ X • normalizedRealMode d a A X := r hx
    rw [s,Pi.sub_apply,m,Pi.smul_apply,v hx,hg,hf,j hx,k,smul_comm t (cuspGauge κ X),
      ← smul_sub,map_smul]
  · have hz : φ X = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (inside h))
    rw [hz,zero_smul,zero_smul]

/-- The exact residual in the higher forcing estimate is a projection
of the negative increment multiplying the same quarter-width column. -/
theorem oneHole_increment_projection {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {c : Phys} {δ Z R shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile}
    {Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
      (δ / 4 / (l : ℝ)) shift} {d : ℕ} {a : Fin (2*d+1)} {χ : Cutoff (2*d+3)}
    {w : energyGraph (2*d+3) (Q.evaluation.restrictScalars ℝ)}
    {F : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))}
    (mode : OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F) (hR : 0 < R)
    (K : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℝ]
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (u : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l))) :
    let S := Λ.supercell l hl
    let z := cellPoint S c
    let b := oneHoleSmoothMask S (spectators M l) z (δ / 4 / (l : ℝ))
    let t := shift + oneHoleNuclearPart M l hl g z 0
    let I := Q.evaluation.restrictScalars ℝ
    (∀ᵐ x ∂volume, x ∈ ball 0 R →
      u x = -K (columnMult S (E.oneHoleIncrementRep η hη c x) (b (E.chartColumn c x)))) →
    ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R →
      tagMaskedColumn φ K (F - t • energyValue I w) =
        cutColumn φ (cuspSourceColumn (oneHoleCuspRate Z d) χ (jetColumn (normalizedRealMode d a u))) := by
  intro S z b t I rep φ inside
  refine Exists.elim mode.source (fun P byPair => ?_)
  refine Exists.elim byPair (fun A byGrad => ?_)
  refine Exists.elim byGrad (fun du row => ?_)
  let κ := oneHoleCuspRate Z d
  have localRep := increment_parent_read (R := R) t K P A u
    (fun x => b (E.chartColumn c x)) (fun x v => columnMult S (E.oneHoleIncrementRep η hη c x) v)
    rep row.2.1 row.2.2.1
  have val : ∀ᵐ X ∂volume, X ∈ ball 0 R →
      energyValue I w X = cuspGauge κ X • normalizedRealMode d a P X := by
    have hv := oneHole_lift_value_of_chart E c d a Z hR b P row.2.1
    filter_upwards [mode.value,hv] with X e h hx using (e hx).trans (h hx).symm
  have src : F = cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a A)) :=
    row.2.2.2.trans (congrArg (cuspSourceColumn κ χ) (oneHole_lift_remove_pole Z P A du row.1 d a))
  exact increment_gauge_cut d a κ t K P A u F (energyValue I w) χ φ mode.plateau inside
    localRep val src

end LiftRegularity

end ThermalCrystals.Ground
