import ThermalCrystals.Ground.PhysicalConormalGroundRow

/-! # The homogeneous interior equation for the physical ground chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ComplexConjugate Topology
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "K" => ColumnSpace' S ns
local notation "μ" => (volume : Measure Phys)
local notation "P" => Phys × Phys

private theorem square_read_transport {ι V : Type*} (act : ι → V → V) (J I : ι) (eq : J=I) (v : V)
    (pred : V → Prop) (h : pred (act I (act I v))) : pred (act J (act J v)) := eq.symm ▸ h

/-- The original ground column satisfies every narrower interior row. The
spectator plateau, the two tag plateaus and the reference Γ form are enough;
the equation and its true mass, drift and Coulomb terms follow from Γ. -/
theorem twoColumn_conormal_native_row (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) {δ C α : ℝ}
    (ha : 0<α) {green : GreenLocalRepresentative S Γ.cell.green} {hN : N=ns+2}
    (Q : Γ.NormingExteriorForm hN green (greenProjection S c) (greenProjection S R) δ C)
    (cut : FieldTagCutoffs S) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S)) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let T := twoHoleSmoothMask S ns X Y δ
    let u := Γ.conormalGroundJet hn c R cut T ζ
    let E := conormalEvaluation Q α
    let G := conormalTransverseChart Q ha mY
    ∀ (w : GraphColumn E mY) (D : Fin 3 → Lp (Lp K 2 μ) 2 μ),
      HasHilbertWeakGradient (lpValue (B:=Lp K 2 μ) (graphColumnKinetic E (conormalEvaluation_injective Q ha) mY w))
        (fun i => lpValue (B:=Lp K 2 μ) (D i)) →
      (∀ᵐ x ∂μ, (lpValue (B:=K) (graphColumnValue E mY w x) =ᵐ[μ] fun y => u.value (x,y)) ∧
        (∀ i, lpValue (B:=K) (graphColumnDy E mY w i x) =ᵐ[μ] fun y => u.dy i (x,y)) ∧
        ∀ i, lpValue (B:=K) (lpValue (B:=Lp K 2 μ) (D i) x) =ᵐ[μ] fun y => u.dx i (x,y)) →
      ∀ {g : Rep ns} (d : FirstDerivatives S g) (sg : ∀ (π : Equiv.Perm (Fin ns)) q, g (q ∘ π)=g q)
        (_plateau : ∀ q, twoHoleSmoothRep ns X Y δ q*g q=g q)
        (η : Phys → ℝ) (sm : ContDiff ℝ ∞ η) (cp : HasCompactSupport η) (s : ConormalInteriorStep G),
        s.J=conormalGate Q ha mY d sg η sm cp → s.vel.row=radialVelocity 0 → s.Z=Z → s.ζ=ζ → s.κ=C+ζ^2/2 →
        (∀ x∈s.U, cut.χ=ᶠ[𝓝 (x+c)] fun _ => 1) → (∀ y, η y≠0 → cut.η=ᶠ[𝓝 (y+R)] fun _ => 1) →
        (∀ x∈s.U, ∀ f h, s.F₀.val x f h=α • ∫ y in Y₀,
          referenceChartPair Q ((G.spectator f).val y) ((G.spectator h).val y) (x,y)) → s.Row w := by
  intro X Y Z ζ T u E G w D weak read g d sg plateau η sm cp s gate radial cz cs ck px py ref φ sφ cφ inside v
  let W := s.J.full (s.J.full v)
  let p := conormalSquaredProbe E mY g η v
  let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge ζ z.2
  let bare := fun z : P => T (Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2))
  let q := fun z : P => m z • conj (Γ.twoHoleRegularFormPair hN green X Y Z ζ z.1 z.2 (bare z) (φ z.1 • p.1 z.2))
  have onx : ∀ x, φ x≠0 → cut.χ=ᶠ[𝓝 (x+c)] fun _ => 1 := fun x nz => px x (inside (subset_tsupport φ nz))
  have dom (f : Q.Carrier) := (conormalEvaluation_domain Q ha _).2 ⟨f,rfl⟩
  have law : u.Tested Z ζ φ p.1 p.2 q :=
    Γ.twoColumn_conormal_ground_test hn c R Z ζ δ green cut ix iy d sg plateau E dom mY v sφ cφ sm cp onx py
  let tested (h : graph (embed E mY)) := (lpValue (B:=K) (G.kinetic h) =ᵐ[μ] p.1) ∧
    ∀ i, lpValue (B:=K) (G.dy i h) =ᵐ[μ] p.2 i
  have squared : tested W := square_read_transport (fun j : G.Mask => fun f => j.full f) s.J (conormalGate Q ha mY d sg η sm cp) gate v tested
    (conormal_gate_squared_readout Q ha mY d sg η sm cp v)
  have actual (z : P) : u.value z=m z • bare z := Γ.conormalGroundJet_value hn c R cut T ζ z
  have us : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, E ((G.spectator (lpValue (B:=graph (embed E mY)) w x)).val y)=m (x,y) • bare (x,y) := by
    filter_upwards [read] with x hx
    filter_upwards [embed_ae E mY (G.spectator (lpValue (B:=graph (embed E mY)) w x)),hx.1] with y he hv
    exact he.symm.trans (hv.trans (actual (x,y)))
  have vs : ∀ᵐ y ∂μ, E ((G.spectator W).val y)=p.1 y := by
    filter_upwards [embed_ae E mY (G.spectator W),squared.1] with y he hv
    exact he.symm.trans hv
  have mass := law.2.2.2.2.1
  change Integrable (fun z : P => inner ℂ (φ z.1 • p.1 z.2) (u.value z)) volume at mass
  have tr := conormal_original_spectator_integral ha.le Q mY (fun x => G.spectator (lpValue (B:=graph (embed E mY)) w x)) (G.spectator W) inside us vs
    (fun x => s.F₀.val x W (lpValue (B:=graph (embed E mY)) w x)) (fun x hx => ref x hx W (lpValue (B:=graph (embed E mY)) w x)) law.2.1 (by simpa only [←actual] using mass)
  apply ConormalGaugedJet.row_of_tested s w D u weak read radial Z ζ C cz cs ck sφ cφ inside W p.1 p.2 q squared.1 squared.2 law
  have massEq : (∫ z : P, inner ℂ (φ z.1 • p.1 z.2) (m z • bare z)) =
      ∫ z : P, inner ℂ (φ z.1 • p.1 z.2) (u.value z) :=
    integral_congr_ae (.of_forall fun z => congrArg (inner ℂ (φ z.1 • p.1 z.2)) (actual z).symm)
  change (∫ x : Phys, φ x • s.F₀.val x W (lpValue (B:=graph (embed E mY)) w x))=
    (∫ z : P, q z)+(C:ℂ)*(∫ z : P, inner ℂ (φ z.1 • p.1 z.2) (u.value z))
  exact Eq.trans (b:=(∫ z : P, q z)+(C:ℂ)*(∫ z : P, inner ℂ (φ z.1 • p.1 z.2) (m z • bare z))) tr
    (congrArg (fun v : ℂ => (∫ z : P, q z)+(C:ℂ)*v) massEq)

end ThermalCrystals.Ground.GroundCell
