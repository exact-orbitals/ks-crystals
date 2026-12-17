import ThermalCrystals.Ground.OneHoleJetLiftAxisGauge
import ThermalCrystals.Ground.OneHoleJetLiftPoleProduct
import ThermalCrystals.Ground.OneHoleJetLiftTraceSymbols

/-! # Pre-cell two-derivative budgets on the unprojected row

The coordinate cutoff is allowed to vary under a common budget. The
regular multiplier is estimated at one additional field power, exactly
as in the physical product before gauging.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private reciprocal_bound reciprocal_action from ThermalCrystals.Ground.OneHoleJetLiftKinetic
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
attribute [local instance] InnerProductSpace.complexToReal

theorem oneHole_axis_two {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ p q m : ℕ,
      ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let K := (oneHoleLiftGateMap S z (δ / 2 / (l : ℝ)) W (m+3)).restrictScalars ℝ
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        ∃ v : Column 3 (ColumnSpace S n), OneHolePhysicalTwo v B ∧
          ∀ᵐ x ∂volume, x ∈ ball 0 r → v x = K (cuspGauge Z x • b (E.chartColumn c x)) := by
  obtain ⟨R,hR,hcR,ho,raw⟩ := oneHole_tag_second_budget M c hc hδ η hη hr hfit hclear
  let core : ContDiffBump (0 : Phys) := ⟨R/2,3*R/4,by positivity,by linarith⟩
  let φ : Cutoff 3 := ⟨core,core.contDiff,core.hasCompactSupport,fun _ _ => trivial⟩
  have inside : tsupport (⇑φ) ⊆ ball 0 R := by
    change tsupport (⇑core) ⊆ ball (0 : Phys) R
    rw [core.tsupport_eq]
    exact closedBall_subset_ball (by change 3*R/4 < R; linarith)
  obtain ⟨D,cap⟩ := cut_budget_two φ
  have le := half_le_self hR.le
  refine ⟨R/2,by positivity,le.trans hcR,le.trans ho,?_⟩
  intro p q m
  obtain ⟨T,L,hT,pay⟩ := raw p q m
  have hD := (abs_nonneg _).trans (cap.1 0)
  refine ⟨oneHoleGaugeTwoCost Z R D T,L,
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le hD) hT).trans (le_max_left _ _),?_⟩
  intro l hl hL E S n z W K b
  obtain ⟨u,two,read⟩ := pay l hl hL E
  refine ⟨_,oneHole_axis_gauge_two Z φ inside cap two,?_⟩
  have flat : ∀ x ∈ ball (0:Phys) (R/2), ⇑φ =ᶠ[𝓝 x] fun _ => 1 :=
    fun _ hx => core.eventuallyEq_one_of_mem_ball hx
  filter_upwards [cuspSourceColumn_plateau Z φ u _ flat,read] with x a colRead hx
  have traced : u x = K (b (E.chartColumn c x)) := colRead (ball_subset_ball le hx)
  exact (a hx).trans ((congrArg (fun y : ColumnSpace S n => cuspGauge Z x • y) traced).trans
    (map_smul K (cuspGauge Z x) (b (E.chartColumn c x))).symm)

open private LiftRegularity.coord_sub_read from ThermalCrystals.Ground.OneHoleJetLiftCoordinateSource

private theorem axis_increment_mask {S : Lattice} {n : ℕ}
    (K L J : ColumnSpace S n →L[ℝ] ColumnSpace S n)
    (cancel : ∀ (u : Rep n) (y : ColumnSpace S n),
      L (columnMult S u (J y)) = K (columnMult S u y))
    (φ : Cutoff 3) (β : Phys → Rep n) (g : Phys → ColumnSpace S n)
    (W A V u : Column 3 (ColumnSpace S n)) (t : ℝ) {R r : ℝ}
    (le : R ≤ r) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (read : ∀ᵐ x ∂volume, x ∈ ball 0 R → V x = g x)
    (rep : ∀ᵐ x ∂volume, x ∈ ball 0 r → W x = J (g x))
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 R → A x = (t : ℂ) • V x - columnMult S (β x) (V x))
    (eq : ∀ᵐ x ∂volume, u x = -(φ x • L (columnMult S (β x) (W x)))) :
    tagMaskedColumn φ K (A - t • V) = u := by
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae φ K (A - t • V),eq,
    LiftRegularity.coord_sub_read A V t (fun x y => columnMult S (β x) y) act,
    read,rep] with x masked hu step rd hw
  have left : tagMaskedColumn φ K (A - t • V) x = φ x • K ((A - t • V : Column 3 (ColumnSpace S n)) x) := masked
  rw [left,hu]
  by_cases hx : x ∈ ball (0 : Phys) R
  · have diff : (A - t • V : Column 3 (ColumnSpace S n)) x = -columnMult S (β x) (V x) :=
      step hx
    have link : L (columnMult S (β x) (W x)) = K (columnMult S (β x) (V x)) := by
      rw [rd hx,hw (ball_subset_ball le hx)]
      exact cancel (β x) (g x)
    rw [diff,map_neg,smul_neg,link]
  · have off : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (inside h))
    rw [off,zero_smul,zero_smul,neg_zero]

/-- A and V are the source and the value of the actual gauged row.
The weight is m+4, leaving m+3 on the reciprocal-field column. -/
theorem oneHole_axis_increment_two {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs/4 ∧ ∀ (p q m : ℕ) (D : ℝ),
    ∃ (B : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      let K := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p q)
        (m+4)).restrictScalars ℝ
      let β := E.oneHoleIncrementRep η hη c
      ∀ (R t : ℝ), R ≤ r → ∀ (V A : Column 3 (ColumnSpace S n)),
        (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = cuspGauge Z x • b (E.chartColumn c x)) →
        (∀ᵐ x ∂volume, x ∈ ball 0 R → A x = (t : ℂ) • V x - columnMult S (β x) (V x)) →
        ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ ball 0 R → OneHoleCutBudget φ D →
          let P := tagMaskedColumn φ K (A - t • V)
          OneHoleGradient P (3*B) ∧ OneHoleHessian P (9*B) := by
  refine Exists.elim (oneHole_axis_two M c hc hδ η hη hr hfit hclear) (fun r top => ?_)
  refine Exists.elim (oneHole_trace_symbol_bounds M c hc hδ η hη hr hfit hclear
    top.1 top.2.2.1) (fun C bySymbol => ?_)
  refine Exists.elim bySymbol (fun L₁ symbols => ?_)
  refine Exists.elim (oneHole_lift_increment_half M c hc hδ η hη hr hfit hclear)
    (fun N byValue => ?_)
  refine Exists.elim byValue (fun L₂ value => ?_)
  refine ⟨r,top.1,top.2.1,top.2.2.1,?_⟩
  intro p q m D
  refine Exists.elim (top.2.2.2 (p+1) q m) (fun T byPaid => ?_)
  refine Exists.elim byPaid (fun L₃ paid => ?_)
  refine ⟨D*C*T,max L₁ (max L₂ L₃),?_⟩
  intro l hl hL E S n z a b K β R t le V A read act φ inside cap P
  have l₁ := (max_le_iff.mp hL).1
  have lim := max_le_iff.mp (max_le_iff.mp hL).2
  as_aux_lemma =>
    refine Exists.elim (paid.2 l hl lim.2 E) (fun W row => ?_)
    have jet := symbols.2 l hl l₁ E
    let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) q)
      (m+3)).restrictScalars ℝ
    let L := (gateCLM S n (oneHoleSmoothRep z a n *
      E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
    let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
    let df := fun i => E.oneHoleLowerWord η hη c [i]
    let dd := fun i j => E.oneHoleLowerWord η hη c [j, i]
    have zero (x : Phys) (hx : x ∈ ball 0 r) (y : ColumnSpace S n) :
        ‖L (columnMult S (β x) y)‖ ≤ N*‖x‖*‖y‖ :=
      reciprocal_bound E η hη c r_obs z a (β x) (mul_nonneg value.1 (norm_nonneg x))
        (fun u hu => value.2 l hl lim.1 E u hu x ((mem_ball_zero_iff.mp hx).trans_le top.2.2.1)) y
    refine Exists.elim (oneHole_cut_product_pole Z L φ β df dd
      (E.continuous_oneHoleIncrementRep η hη c)
      (fun i => E.oneHoleLowerWord_continuous η hη c [i])
      (fun i j => E.oneHoleLowerWord_continuous η hη c [j, i])
      (fun i => E.oneHoleIncrementRep_line η hη c i)
      (fun i j => E.oneHoleLowerWord_line η hη c [i] j)
      value.1 symbols.1 (inside.trans (ball_subset_ball le)) cap jet.1 jet.2.1 jet.2.2.1
      zero W row.1) (fun u out => ?_)
    have same : P = u := axis_increment_mask K L J (reciprocal_action E η hη c r_obs z a p q m)
      φ β (fun x => cuspGauge Z x • b (E.chartColumn c x)) W A V u t le inside read row.2 act out.1
    rw [same]
    exact ⟨out.2.2.1,out.2.2.2.1⟩

end ThermalCrystals.Ground
