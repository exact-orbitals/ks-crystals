import ThermalCrystals.Ground.OneHoleJetLiftAxisComm

/-! # Remaining lower row in the fifth physical test

On the actual signed increment, all translated coefficient terms from
the principal product are included in T. The only unevaluated norm in
this physical estimate is the double difference of the eight lower terms.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private LiftRegularity.diff_add from ThermalCrystals.Ground.OneHoleJetLiftPairBound
open private cut_budget_two from ThermalCrystals.Ground.OneHoleJetLiftTwo
attribute [local instance] InnerProductSpace.complexToReal

private theorem axis_entry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {W : Column 3 H} {X : ℝ} (col : OneHolePhysicalThree W X)
    (p : Fin 3 → Fin 3 → Column 3 H) (hp : OneHoleHessianRows W p) (a b : Fin 3) :
    ‖p a b‖ ≤ X ∧ OneHoleGradient (p a b) X := by
  obtain ⟨g,q,w,d,_,_,c,t⟩ := col
  obtain ⟨f,h,k⟩ := hp
  have same : f a = g a := tendsto_nhds_unique
    (difference_tendsto _ _ h a) (difference_tendsto _ _ w a)
  have ka := k a
  rw [same] at ka
  have eq : p a b = q a b := tendsto_nhds_unique
    (difference_tendsto _ _ ka b) (difference_tendsto _ _ (d a) b)
  rw [eq]
  exact ⟨c a b,t a b⟩

private theorem axis_double_add_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : Column 3 H) {g : Column 3 H} {T : ℝ} (hg : OneHoleHessian g T)
    (i k : Fin 3) (s h : ℝ) :
    ‖oneHoleDouble i k s h (f + g)‖ ≤ ‖oneHoleDouble i k s h f‖ + T := by
  have split : oneHoleDouble i k s h (f + g) =
      oneHoleDouble i k s h f + oneHoleDouble i k s h g := by
    simp only [oneHoleDouble, LiftRegularity.diff_add]
  rw [split]
  exact (norm_add_le (oneHoleDouble i k s h f) (oneHoleDouble i k s h g)).trans
    (add_le_add le_rfl (oneHole_double_le hg i k s h))

/-- Apply to the U and P of oneHole_double_tag. Both the H³ cost X
and the full principal Hessian cost T are chosen before the cell. -/
theorem oneHole_axis_remainder {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ R : ℝ, 0 < R ∧ R ≤ ρ_c ∧ R ≤ r_obs/4 ∧
    ∀ χ ζ : Cutoff 3, tsupport (⇑χ) ⊆ ball 0 R → tsupport (⇑ζ) ⊆ ball 0 (r_obs/4) →
      (∀ x ∈ tsupport (⇑χ), ζ x = 1) → ∀ p q m : ℕ,
    ∃ (X T : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      let K := (oneHoleLiftGateMap S z a
        (E.oneHoleWeightRep η hη c r_obs ((p+1 : ℕ) : ℝ) q) (m+5)).restrictScalars ℝ
      let L := (gateCLM S n (oneHoleSmoothRep z a n *
        E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
      let β := E.oneHoleIncrementRep η hη c
      ∀ U : Column 3 (ColumnSpace S n),
        (∀ᵐ x ∂volume, x ∈ tsupport (⇑χ) → U x = cuspGauge Z x • b (E.chartColumn c x)) →
        let W := tagMaskedColumn χ K U
        let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
        let d := fun i => E.oneHoleLowerWord η hη c [i]
        let dd := fun i j => E.oneHoleLowerWord η hη c [j, i]
        ∀ P : Column 3 (ColumnSpace S n),
        (∀ᵐ x ∂volume, P x = oneHoleSignedTagOp L β x (W x)) →
        OneHolePhysicalThree W X ∧
        ∃ (g : Fin 3 → Column 3 (ColumnSpace S n))
          (p' z' : Fin 3 → Fin 3 → Column 3 (ColumnSpace S n)),
          HasHilbertWeakGradientN W (fun i => g i) ∧
          (∀ i, HasHilbertWeakGradientN (g i) (fun j => p' i j)) ∧
          let lo := oneHoleDoubleLower L ζ β d dd W g
          OneHoleHessianRows (cutColumn ζ P) (fun u v => lo u v + z' u v) ∧
          ∀ u v, (∀ᵐ x ∂volume, z' u v x = oneHoleSignedCompactOp L ζ β x (p' u v x)) ∧
            OneHoleHessian (z' u v) T ∧ ∀ (i k : Fin 3) (s h : ℝ),
              ‖oneHoleDouble i k s h (lo u v + z' u v)‖ ≤ ‖oneHoleDouble i k s h (lo u v)‖ + T := by
  refine Exists.elim (oneHole_axis_principal M c hc hδ η hη hr hfit hclear)
    (fun R radius => ?_)
  refine ⟨R,radius.1,radius.2.1,radius.2.2.1,?_⟩
  intro χ ζ inside sub flat p q m
  refine Exists.elim (radius.2.2.2 χ ζ inside sub flat p q m) (fun X byMass => ?_)
  refine Exists.elim byMass (fun B byBound => ?_)
  refine Exists.elim byBound (fun L₂ axes => ?_)
  refine Exists.elim (oneHole_trace_symbol_bounds M c hc hδ η hη hr hfit hclear
    (by positivity : 0 < r_obs/4) le_rfl) (fun C bySymbol => ?_)
  refine Exists.elim bySymbol (fun L₁ symbols => ?_)
  refine Exists.elim (oneHole_axis_step M c hc hδ η hη hr hfit hclear ζ sub)
    (fun J byStep => ?_)
  refine Exists.elim byStep (fun L₃ steps => ?_)
  obtain ⟨D,cap⟩ := cut_budget_two ζ
  refine ⟨X,oneHoleAxisCommCost D C J X B,max L₁ (max L₂ L₃),?_⟩
  intro l hl hL E S n z a b K L β U rep W e d dd P read
  obtain ⟨l₁,l₂,l₃⟩ :=
    (show L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l by simpa only [max_le_iff] using hL)
  obtain ⟨cost,paid⟩ := axes l hl l₂ E U rep
  have hW : ∃ T : ℝ, OneHoleHessian W T := by
    obtain ⟨g,p₀,w,d₀,_,_,bd,_⟩ := cost
    exact ⟨X,g,p₀,w,d₀,bd⟩
  refine Exists.elim (oneHole_double_increment_hessian E η hη c ζ L W P hW read)
    (fun g byGrad => ?_)
  refine Exists.elim byGrad (fun p' byRows => ?_)
  refine Exists.elim byRows (fun z' data => ?_)
  have hp : OneHoleHessianRows W p' := ⟨g,data.1,data.2.1⟩
  have act := data.2.2.2
  have pay := symbols.2 l hl l₁ E
  refine ⟨cost,g,p',z',data.1,data.2.1,data.2.2.1,?_⟩
  intro u v
  obtain ⟨m₀,grad⟩ := axis_entry cost p' hp u v
  have hz := oneHole_axis_comm L ζ β d dd
    (E.continuous_oneHoleIncrementRep η hη c)
    (fun i => E.oneHoleLowerWord_continuous η hη c [i])
    (fun i j => E.oneHoleLowerWord_continuous η hη c [j, i])
    (fun i => E.oneHoleIncrementRep_line η hη c i)
    (fun i j => E.oneHoleLowerWord_line η hη c [i] j)
    symbols.1 sub cap pay.1 pay.2.1 pay.2.2.1 steps.1 (p' u v) (z' u v) m₀ grad (act u v).1
    (steps.2 l hl l₃ E) (paid p' hp u v)
  exact ⟨(act u v).1,hz,axis_double_add_le _ hz⟩

end ThermalCrystals.Ground
