import ThermalCrystals.Ground.NormingPhysicalPair

/-! # Joint finite propagation for the original two-hole count and field amplitude -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol

private theorem vanish_on_receivers {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (z : Lp ℂ 2 μ) (b : Set α) (hb : MeasurableSet b)
    (pair : ∀ u : Lp ℂ 2 μ, (∀ᵐ x ∂μ, u x ≠ 0 → x ∈ b) → inner ℂ u z = 0) :
    ∀ᵐ x ∂μ, x ∈ b → z x = 0 := by
  let hw := (Lp.memLp z).indicator hb.nullMeasurableSet
  let w := hw.toLp _
  have rep : ⇑w =ᵐ[μ] b.indicator z := hw.coeFn_toLp
  have supp : ∀ᵐ x ∂μ, w x ≠ 0 → x ∈ b := rep.mono fun x hx hn => by
    by_contra h
    exact hn (hx.trans (indicator_of_notMem h _))
  have same : inner ℂ w w = inner ℂ w z := by
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [rep] with x hx
    by_cases xb : x ∈ b <;> simp [hx,xb]
  have wz : w = 0 := inner_self_eq_zero.mp (same.trans (pair w supp))
  have zero : ⇑w =ᵐ[μ] fun _ => 0 := by rw [wz]; exact Lp.coeFn_zero ..
  filter_upwards [rep,zero] with x hx h0
  intro xb
  simpa only [indicator_of_mem xb] using hx.symm.trans h0

/-- The Hilbert-valued wave filters see a single forbidden set: either a spectator
is too near the holes, or the joint count/field energy exceeds the upper threshold.
Both the plateau width and the starting supercell are chosen before the ensemble. -/
theorem normingWavePower_physical_support (Λ : Lattice) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r₁ r₂ a : ℝ) (ha : 0<a) :
    ∃ d > (0:ℝ), ∃ l₀ : ℕ, ∀ {l n : ℕ} (_hl₀ : l₀ ≤ l) {hl : 1≤l} {M : NeutralMotif Λ}
      (E : GroundCell M l hl) (hN : M.q*l^3=n+2) (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
      (c R : Phys) {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V),
      O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ → ∀ {I J : Phys → Phys},
      ContDiffOn ℝ 1 I O → ContDiffOn ℝ 1 J V → ∀ (K τ δ shift : ℝ), 1≤K → 0<τ → τ≤Real.sqrt 2*d →
      let S := Λ.supercell l hl
      let c₀ := greenProjection S c
      let R₀ := greenProjection S R
      let energy := fun p : ColumnIndex' n =>
        (twoHoleCountMajorant l c₀ R₀ (fun i => (p.2.2.2 i).1))^2 +
        (patchAmplitude S E.cell.green η I J O V (fun i => (p.2.2.2 i).1))^2
      ∀ {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
        (ι : Q →L[ℂ] ColumnSpace' S n), ‖ι‖ ≤ 1 →
        (∀ z, TwoHoleFormDomain c₀ R₀ δ z ↔ ∃ w, ι w = z) →
        (∀ z θ, inner ℂ z θ = E.twoHoleShiftedFormPair hN green c₀ R₀ shift 0 0 (ι z) (ι θ)) →
        ∀ v : ColumnSpace' S n,
        (∀ᵐ p ∂columnMeasure' S n, v p ≠ 0 → twoHoleSymbol c₀ R₀ (2*(a/(l:ℝ))) n p = 1 ∧ energy p ≤ 2*K^2) →
        ∀ᵐ p ∂columnMeasure' S n, (twoHoleSymbol c₀ R₀ (a/(l:ℝ)) n p = 0 ∨ 8*K^2 ≤ energy p) →
          normingWavePower ι τ 0 v p = 0 ∧ normingWavePower ι τ 1 v p = 0 := by
  obtain ⟨B,hB,l₀,budget⟩ := norming_physical_pair_cost Λ η hη r₁ r₂
  obtain ⟨d,hd,barriers⟩ := norming_joint_barrier Λ a B ha hB
  refine ⟨d,hd,l₀,?_⟩
  intro l n hl₀ hl M E hN green c R O V hO hV Oc VR I J hI hJ K τ δ shift hK hτ reach S c₀ R₀ energy Q _ _ _ ι hc dom form v src
  let hH := E.cell.green_eq
  let hs := countSmooth S l c₀ R₀ n
  let hm := patchAmplitude_smooth (n := n) hH η hI hJ hO hV
  let s := rep S _ hs
  let m := rep S _ hm
  let f := normingPhysicalPair s m
  let F := normingPairDerivatives (first hs) (first hm)
  have sym (k : Fin 2) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) : f k (q ∘ π) = f k q := by
    fin_cases k
    · exact twoHoleCountMajorant_perm l c₀ R₀ (fun i => (q i).1) π
    · exact patchAmplitude_perm hH η hI hJ hO hV π q
  have cost (q : SectorConfig n) := budget l hl₀ hl hH c R hO hV Oc VR hI hJ q
  obtain ⟨ψ,D,symm,unit,low,high⟩ := barriers l hl n 2 c₀ R₀ f F 0 K hK sym cost
  have square (p : ColumnIndex' n) : normingJointSquare f p.2.2.2 = energy p := by
    change (∑ k, (f k p.2.2.2)^2) = _
    rw [Fin.sum_univ_two]
    rfl
  let bad : Set (ColumnIndex' n) := {p | twoHoleSymbol c₀ R₀ (a/(l:ℝ)) n p = 0 ∨ 8*K^2 ≤ energy p}
  have em : Measurable energy := by
    have e : (fun p : ColumnIndex' n => normingJointSquare f p.2.2.2) = energy := funext square
    rw [←e]
    exact (normingJointSquare f).continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have bm : MeasurableSet bad :=
    (measurableSet_eq_fun (measurable_twoHoleSymbol ..) measurable_const).union (measurableSet_le measurable_const em)
  have pair (u : ColumnSpace' S n) (recv : ∀ᵐ p ∂columnMeasure' S n, u p ≠ 0 → p ∈ bad) :
      inner ℂ u (normingWavePower ι τ 0 v) = 0 ∧ inner ℂ u (normingWavePower ι τ 1 v) = 0 := by
    apply E.normingWavePower_physical_separation hN green ι hc dom form ψ D symm unit u v hτ reach
    · filter_upwards [src] with p hp
      intro nz
      exact low p (hp nz).1 ((square p).trans_le (hp nz).2)
    · filter_upwards [recv] with p hp
      intro nz
      exact high p ((hp nz).imp_right fun h => h.trans_eq (square p).symm)
  filter_upwards [vanish_on_receivers _ bad bm (fun u h => (pair u h).1),
    vanish_on_receivers _ bad bm (fun u h => (pair u h).2)] with p h0 h1
  exact fun h => ⟨h0 h,h1 h⟩

end ThermalCrystals.Ground
