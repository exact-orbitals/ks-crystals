import ThermalCrystals.Ground.OneHoleJetLiftTagGauge
import ThermalCrystals.Ground.OneHoleJetLiftRow

/-! # The physical quarter-width column in the degree-independent gauge -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode

private theorem gauged_plateau (R : ℝ) (hR : 0 < R) :
    ∃ χ : Cutoff 3, ∀ x ∈ ball (0 : Phys) R, ⇑χ =ᶠ[𝓝 x] fun _ => 1 := by
  let core : ContDiffBump (0 : Phys) := ⟨R,2*R,hR,by linarith⟩
  exact ⟨⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩,
    fun _ hx => core.eventuallyEq_one_of_mem_ball hx⟩

private theorem gauged_test {S : Lattice} {n : ℕ} (r : ℝ) (x y a : ColumnSpace S n)
    (h : r + (1/2 : ℝ) * inner ℝ x a = inner ℝ y a) :
    r + (1/2 : ℝ) * @inner ℝ (ColumnSpace S n)
        (InnerProductSpace.complexToReal : InnerProductSpace ℝ (ColumnSpace S n)).toInner x a =
      @inner ℝ (ColumnSpace S n)
        (InnerProductSpace.complexToReal : InnerProductSpace ℝ (ColumnSpace S n)).toInner y a := by
  let native : InnerProductSpace ℝ (ColumnSpace S n) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (ColumnSpace S n) := InnerProductSpace.complexToReal
  rw [same_real_inner native restricted x a, same_real_inner native restricted y a] at h
  exact h

private theorem gauged_action {S : Lattice} {n : ℕ} (r t : ℝ) (g : Rep n) (p : ColumnSpace S n) :
    r • ((t : ℂ) • p - columnMult S g p) =
      (t : ℂ) • (r • p) - columnMult S g (r • p) := by
  rw [smul_sub, smul_comm r (t : ℂ), ← gateCLM_apply, ← gateCLM_apply,
    ContinuousLinearMap.map_smul_of_tower]

-- Use the same ambient P on both sides of the gauge. Neither the chart
-- realization nor its restriction of scalars is unfolded in these identities.
private theorem gauged_values {S : Lattice} {n : ℕ} {s R : ℝ}
    (sub : ball (0 : Phys) R ⊆ ball 0 s) (Z t : ℝ)
    (f : Phys → ColumnSpace S n) (β : Phys → Rep n)
    (P V B A : Column 3 (ColumnSpace S n))
    (read : ∀ᵐ x ∂volume, x ∈ ball 0 s → P x = f x)
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 s →
      B x = (t : ℂ) • P x - columnMult S (β x) (P x))
    (ev : ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = cuspGauge Z x • P x)
    (src : ∀ᵐ x ∂volume, x ∈ ball 0 R → A x = cuspGauge Z x • B x) :
    (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = cuspGauge Z x • f x) ∧
    (∀ᵐ x ∂volume, x ∈ ball 0 R →
      A x = (t : ℂ) • V x - columnMult S (β x) (V x)) := by
  constructor
  · filter_upwards [ev, read] with x e h hx
    exact (e hx).trans (congrArg (fun p : ColumnSpace S n => cuspGauge Z x • p) (h (sub hx)))
  · filter_upwards [ev, act, src] with x e h q hx
    have left := (q hx).trans
      (congrArg (fun p : ColumnSpace S n => cuspGauge Z x • p) (h (sub hx)))
    have right := congrArg (fun p : ColumnSpace S n => (t : ℂ) • p - columnMult S (β x) p)
      (e hx).symm
    exact left.trans ((gauged_action (cuspGauge Z x) t (β x) (P x)).trans right)

private theorem gauge_fixed_column {S : Lattice} {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (I : F →L[ℝ] ColumnSpace S n) (inj : Function.Injective I)
    (D : F → Prop) {s R : ℝ} (sub : ball (0 : Phys) R ⊆ ball 0 s) (Z t : ℝ)
    (χ : Cutoff 3) (plateau : ∀ x ∈ ball (0 : Phys) R, ⇑χ =ᶠ[𝓝 x] fun _ => 1)
    (f : Phys → ColumnSpace S n) (β : Phys → Rep n)
    (u : Column 3 F) (du : Fin 3 → Column 3 (ColumnSpace S n))
    (B : Column 3 (ColumnSpace S n))
    (row :
      let P := I.compLpL 2 volume u
      HasHilbertWeakGradientN P (fun i => du i) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 s → P x = f x) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 s →
        B x = (t : ℂ) • P x - columnMult S (β x) (P x)) ∧
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 s →
        ∀ a : F, D a → inner ℝ (∫ x, φ x • u x) a +
          (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I a) =
          inner ℝ (∫ x, φ x • (parentPrimaryPole Z P + B) x) (I a)) :
    ∃ (v : energyGraph 3 I) (A : Column 3 (ColumnSpace S n)),
      (∀ᵐ x ∂volume, x ∈ ball 0 R →
        energyValue I v x = cuspGauge Z x • f x) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 R →
        A x = (t : ℂ) • energyValue I v x - columnMult S (β x) (energyValue I v x)) ∧
      ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
        (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
        EnergyEquationAt I v θ (originalDriftForcing I Z (⇑A) v) 0 := by
  let P := I.compLpL 2 volume u
  refine Exists.elim (oneHole_tag_cusp_equation I inj D Z R χ plateau
    u du B row.1 (fun φ sm cp inside a ha =>
      gauged_test (inner ℝ (∫ x, φ x • u x) a) (modeKinetic φ (fun i => du i))
        (∫ x, φ x • (parentPrimaryPole Z P + B) x) (I a)
        (row.2.2.2 φ sm cp (inside.trans sub) a ha))) (fun v gauged => ?_)
  have val := gauged_values sub Z t f β P (energyValue I v) B (cuspSourceColumn Z χ B)
    row.2.1 row.2.2.1 gauged.1 (cuspSourceColumn_plateau Z χ B (ball 0 R) plateau)
  exact ⟨v, cuspSourceColumn Z χ B, val.1, val.2, gauged.2⟩

/-- Remove the Coulomb pole on the full physical column, retaining
the tested half gate, shift and increment of the original row. -/
theorem oneHole_tag_gauged_row {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ (r : ℝ) (L : ℕ), 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let I := Q.evaluation.restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        ∃ (v : energyGraph 3 I) (A : Column 3 (ColumnSpace S n)),
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            energyValue I v x = cuspGauge Z x • b (E.chartColumn c x)) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            A x = (t : ℂ) • energyValue I v x -
              columnMult S (E.oneHoleIncrementRep η hη c x) (energyValue I v x)) ∧
          ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
            (∀ᵐ x ∂volume, OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ))
              (Q.evaluation (energyTransverse I θ x))) →
            EnergyEquationAt I v θ (originalDriftForcing I Z (⇑A) v) 0 := by
  refine Exists.elim (oneHole_lift_physical_row_half M c hc hδ η hη hr hfit hclear)
    (fun s rows => ?_)
  refine Exists.elim rows (fun L data => ?_)
  refine ⟨min s (r_obs/4),L,lt_min data.1 (by positivity),
    (min_le_left _ _).trans data.2.1,min_le_right _ _,?_⟩
  intro R hR le l hl hL E g shift Q S n z b I t
  have sub : ball (0 : Phys) R ⊆ ball 0 s := ball_subset_ball (le.trans (min_le_left _ _))
  refine Exists.elim (gauged_plateau R hR) (fun χ plateau => ?_)
  as_aux_lemma =>
    let D := fun a : Q.Carrier => OneHoleLiftTest z (δ / 2 / (l : ℝ)) (δ / 4 / (l : ℝ))
      (Q.evaluation a)
    refine Exists.elim (data.2.2.2 l hl hL E g shift Q) (fun u gradients => ?_)
    refine Exists.elim gradients (fun du sources => ?_)
    refine Exists.elim sources (fun B row => ?_)
    exact gauge_fixed_column (F := Q.Carrier) (S := S) (n := n)
      I Q.evaluation_injective' D sub Z t χ plateau
      (fun x => b (E.chartColumn c x)) (E.oneHoleIncrementRep η hη c) u du B row

end ThermalCrystals.Ground
