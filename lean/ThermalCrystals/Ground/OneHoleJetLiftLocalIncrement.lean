import ThermalCrystals.Ground.OneHoleJetLiftLocalSigned
import ThermalCrystals.Ground.OneHoleJetLiftTraceSymbols

/-! # A single derivative of the physical gauged increment

Only the first product rule is needed in the equation for the third
tag derivative. Use the signed gradient on the column carrying p+1.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private reciprocal_action from ThermalCrystals.Ground.OneHoleJetLiftKinetic
open private LiftRegularity.coord_cut_eq from ThermalCrystals.Ground.OneHoleJetLiftCoordinateSource
open private LiftRegularity.cutProduct LiftRegularity.cutProduct_weak LiftRegularity.cutDiff
  LiftRegularity.cutDiff_le LiftRegularity.SymbolBound from
  ThermalCrystals.Ground.OneHoleJetLiftProductSecond

private theorem local_increment_gradient {S : Lattice} {n : ℕ}
    (L : ColumnSpace S n →L[ℝ] ColumnSpace S n) (φ : Cutoff 3)
    (β : Phys → Rep n) (df : Fin 3 → Phys → Rep n)
    (cf : Continuous β) (cd : ∀ i, Continuous (df i))
    (line : ∀ i x, HasLineDerivAt ℝ β (df i x) x (EuclideanSpace.single i (1:ℝ)))
    {r C D T : ℝ} (hC : 0 ≤ C) (inside : tsupport (⇑φ) ⊆ ball 0 r)
    (cap : OneHoleCutBudget φ D) (pv : LiftRegularity.SymbolBound L r C β)
    (pd : ∀ i, LiftRegularity.SymbolBound L r C (df i))
    (W : Column 3 (ColumnSpace S n)) (bw : ‖W‖ ≤ T) (grad : OneHoleGradient W T) :
    OneHoleGradient (LiftRegularity.cutProduct L φ β W) (3*(D*C*T)) := by
  obtain ⟨g,weak,bg⟩ := grad
  exact ⟨LiftRegularity.cutDiff L φ β df W g,
    LiftRegularity.cutProduct_weak L φ β df cf cd line W g weak,
    LiftRegularity.cutDiff_le L φ β df cf cd W g hC inside cap.1 cap.2.1 pv pd bw bg⟩

private theorem local_increment_cut {S : Lattice} {n : ℕ}
    (K L J : ColumnSpace S n →L[ℝ] ColumnSpace S n)
    (cancel : ∀ (u : Rep n) (y : ColumnSpace S n),
      L (columnMult S u (J y)) = K (columnMult S u y))
    (φ : Cutoff 3) (β : Phys → Rep n) (cf : Continuous β)
    (g : Phys → ColumnSpace S n) (W A V : Column 3 (ColumnSpace S n))
    (t : ℝ) {r B : ℝ} (inside : tsupport (⇑φ) ⊆ ball 0 r)
    (read : ∀ᵐ x ∂volume, x ∈ ball 0 r → V x = g x)
    (rep : ∀ᵐ x ∂volume, x ∈ ball 0 r → W x = J (g x))
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 r → A x = (t : ℂ) • V x - columnMult S (β x) (V x))
    (bound : OneHoleGradient (LiftRegularity.cutProduct L φ β W) B) :
    OneHoleGradient (tagMaskedColumn φ K (A - t • V)) B := by
  have link : ∀ᵐ x ∂volume, x ∈ ball 0 r →
      L (columnMult S (β x) (W x)) = K (columnMult S (β x) (V x)) := by
    filter_upwards [read,rep] with x rd rw₀ hx
    rw [rd hx,rw₀ hx]
    exact cancel (β x) (g x)
  rw [LiftRegularity.coord_cut_eq K L φ β cf W A V t inside act link]
  exact bound

/-- The three terms are the derivative of the physical increment,
the cutoff loss and the signed physical gradient, all on the same gate. -/
theorem oneHole_tag_local_increment {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ s : ℝ, 0 < s ∧ s ≤ ρ_c ∧ s ≤ r_obs/4 ∧
    ∀ R : ℝ, 0 < R → R ≤ s → ∀ r : ℝ, 0 < r → r < R → ∀ (p q m : ℕ) (D : ℝ),
    ∃ (B : ℝ) (L₀ : ℕ), ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := cellPoint S c
      let a := δ / 2 / (l : ℝ)
      let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
      let K := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs p q)
        (m+4)).restrictScalars ℝ
      let β := E.oneHoleIncrementRep η hη c
      ∀ (t : ℝ) (V A : Column 3 (ColumnSpace S n)),
        (∀ᵐ x ∂volume, x ∈ ball 0 r → V x = cuspGauge Z x • b (E.chartColumn c x)) →
        (∀ᵐ x ∂volume, x ∈ ball 0 r → A x = (t : ℂ) • V x - columnMult S (β x) (V x)) →
        ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ ball 0 r → OneHoleCutBudget φ D →
          OneHoleGradient (tagMaskedColumn φ K (A - t • V)) (3*B) := by
  refine Exists.elim (oneHole_tag_local_signed M c hc hδ η hη hr hfit hclear)
    (fun s top => ?_)
  refine ⟨s,top.1,top.2.1,top.2.2.1,?_⟩
  intro R hR le r pos lt p q m D
  refine Exists.elim (oneHole_trace_symbol_bounds M c hc hδ η hη hr hfit hclear
    pos (lt.le.trans (le.trans top.2.2.1))) (fun C bySymbol => ?_)
  refine Exists.elim bySymbol (fun L₁ symbols => ?_)
  refine Exists.elim (top.2.2.2 R hR le r pos lt (p+1) q (m+2)) (fun T byPaid => ?_)
  refine Exists.elim byPaid (fun L₂ paid => ?_)
  refine ⟨D*C*T,max L₁ L₂,?_⟩
  intro l hl hL E S n z a b K β t V A read act φ inside cap
  have lim := max_le_iff.mp hL
  refine Exists.elim (paid.2 l hl lim.2 E) (fun W row => ?_)
  have jet := symbols.2 l hl lim.1 E
  let J := (oneHoleLiftGateMap S z a (E.oneHoleWeightRep η hη c r_obs ((p+1:ℕ):ℝ) q)
    (m+3)).restrictScalars ℝ
  let L := (gateCLM S n (oneHoleSmoothRep z a n *
    E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  let df := fun i => E.oneHoleLowerWord η hη c [i]
  have cf : Continuous β := E.continuous_oneHoleIncrementRep η hη c
  have cd (i) : Continuous (df i) := E.oneHoleLowerWord_continuous η hη c [i]
  refine local_increment_cut K L J (reciprocal_action E η hη c r_obs z a p q m)
    φ β cf (fun x => cuspGauge Z x • b (E.chartColumn c x)) W A V t inside read row.2.2 act ?_
  exact local_increment_gradient L φ β df cf cd
    (fun i => E.oneHoleIncrementRep_line η hη c i) symbols.1 inside cap
    jet.1 jet.2.1 W row.1 row.2.1

end ThermalCrystals.Ground
