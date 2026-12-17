import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRegular

/-! # Balance the signed first receiver equation on one compact product -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open TopZero
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource

variable {n : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "IdH" => ContinuousLinearMap.id ℝ H
local notation "Z" => Space n × Phys
local notation "partX" => twoHoleTheoremM_part

private theorem letter_real_energy (κ ζ : ℝ) (φ : Space n → ℝ) (β : Phys → ℝ)
    (U : Z → ℂ) (dx : Fin n → Z → ℂ) (dy : Fin 3 → Z → ℂ) (q f : Z → ℂ)
    (law : energy κ ζ φ β U dx dy q = pair φ β f) :
    (1/2:ℝ) * (∑ i, (pair (partX i φ) β (dx i)).re) +
      (∑ i, (pair φ β (fun z => liftDriftComponent κ i z.1 • dx i z)).re) -
      κ^2/2 * (pair φ β U).re +
      ((1/2:ℝ) * (∑ t, (pair (partX t β) φ (fun z => dy t z.swap)).re) +
        (∑ t, (pair β φ (fun z => liftDriftComponent ζ t z.1 • dy t z.swap)).re) -
        ζ^2/2 * (pair φ β U).re) + (pair φ β q).re = (pair φ β f).re := by
  have eq := congrArg Complex.reCLM law
  unfold energy kinetic at eq
  rw [pair_swap φ β U] at eq
  simp only [map_add,map_sub,map_smul,map_sum,smul_eq_mul] at eq
  exact eq

/-- The shift is restored before subtracting the derivative form.
The y kinetic term and B₀ are absorbed together by the varying graph.
The y chart error is part of the ordinary forcing. -/
private theorem letter_close (g x X' dx DX' dy DY' Yh y err M M' s S' q B₀ Bₖ κ ζ C O : ℝ)
    (law : (1/2:ℝ) * X' + DX' - κ^2/2 * M' + (Yh + DY' - ζ^2/2 * M') + q = S')
    (hx : X' = x) (hdx : DX' = dx) (hdy : DY' = dy) (hm : M' = M) (hs : S' = s)
    (hy : Yh = y + err) (regular : q + C * M' = Bₖ + B₀) (graph : g = B₀ + y)
    (ord : O = s + (κ^2/2 + (C + ζ^2/2)) * M - dx - dy - err) :
    g + (1/2:ℝ) * x = O - Bₖ := by
  subst hx hdx hdy hm hs hy ord graph
  linear_combination law - regular

/-- The ordinary forcing tested against one vector, term by term. -/
private theorem letter_ord {G U ι₁ ι₂ : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fintype ι₁] [Fintype ι₂]
    (P : G →L[ℝ] U) (T : G →L[ℝ] G) (c : U) (S v e : G) (X : ι₁ → G) (D : ι₂ → G) (a : ℝ) :
    inner ℝ (P (T (S + a • v - ∑ i, X i - ∑ t, D t) - e)) c =
      inner ℝ (P (T S)) c + a * inner ℝ (P (T v)) c - ∑ i, inner ℝ (P (T (X i))) c -
        ∑ t, inner ℝ (P (T (D t))) c - inner ℝ (P e) c := by
  simp only [map_sub,map_add,map_smul,map_sum,inner_sub_left,inner_add_left,sum_inner,
    real_inner_smul_left]

/-- Apply this once at each compact test. Both derivatives in the
tested energy and the signed regular pairing refer to the same U.
The source is paired with the once-gated test. -/
theorem m1_letter_balance (hn : 2 < n) (κ ζ C : ℝ) («ω» : Cutoff 3) (k : Fin 3)
    (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (B₀ Bₖ : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (form : ∀ u v : E, inner ℝ u v = secondTagVaryingPair I B₀ (R u) (R v))
    (A : E →L[ℝ] E) (P : H →L[ℝ] H)
    (Y : Z → H) (W : Fin 3 → Column n (energyGraph 3 IdH))
    (DX : Fin n → Column n (Column 3 H)) (u : Column n (Column 3 Q))
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ) (θ : Q)
    {U : Z → ℂ} {dx : Fin n → Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ i, MemLp (dy i) 2 volume)
    (wx : HasMixedWeakGradientX U dx) (wy : HasMixedWeakGradientY U dy)
    (q f : Z → ℂ) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let K := P.compLpL 2 (volume : Measure Phys)
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let z := R.symm (yGraphTest I ψ sy cy θ)
    let β := -yTestDerivative k (⇑«ω» * ψ)
    let V := fun j => (energyValue (n := 3) IdH).compLpL 2 volume (W j)
    J.comp A = K.comp J → K.toLinearMap.IsSymmetric →
    ∀ w : energyGraph n J,
      K.compLpL 2 volume (energyValue J w) = (tagCutMap «ω»).compLpL 2 volume (V k) →
      HasHilbertWeakGradientN (V k) (fun i => DX i) →
      (∀ j, ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (V j x y) (P (I θ)) = (dy j (x,y)).re) →
      energy κ ζ φ β U dx dy q = pair φ β f →
      (pair φ β f).re = inner ℝ (probe b ((tagCutMap «ω»).compLpL 2 volume (topZeroSlices Y)))
        (J (A z)) →
      (pair φ β q).re + C * (pair φ β U).re =
        inner ℝ (secondTagFormAction Bₖ (probe b u)) (energyTransverse I (R (A z))) +
        inner ℝ (secondTagFormAction B₀ (energyTransverse I (R (probe b (energyTransverse J w)))))
          (energyTransverse I (R (A (A z)))) →
      inner ℝ (probe b (energyTransverse J w)) (A (A z)) +
        (1/2:ℝ) * (∑ i, inner ℝ (∫ x, partX i φ x • energyGradient J i w x) (J (A (A z)))) =
      inner ℝ (probe b (m1LetterOrdinary hn κ ζ C «ω» k Y W DX)) (J (A z)) -
        inner ℝ (secondTagFormAction Bₖ (probe b u)) (energyTransverse I (R (A z))) := by
  intro J K b z β V cmp sym w val weak read law src reg
  let a := P (I θ)
  let t := yGraphTest IdH ψ sy cy a
  have rep : ⇑(J (A z)) =ᵐ[volume] fun y => ψ y • a := (m1_flux_test I R A P «ω» sy cy θ cmp).1
  have test : energyValue IdH t = J (A z) :=
    Lp.ext ((yGraphTest_value IdH ψ sy cy a).trans rep.symm)
  have mass : (pair φ β U).re = inner ℝ
      (probe b ((tagCutMap «ω»).compLpL 2 volume (V k))) (J (A z)) :=
    m1_letter_mass wy k (my k) sx cx «ω» sy cy (V k) a (J (A z)) rep (read k)
  have x (i : Fin n) : (pair (partX i φ) β (dx i)).re =
      inner ℝ (∫ x, partX i φ x • energyGradient J i w x) (J (A (A z))) := by
    have e : J (A (A z)) = K (J (A z)) := DFunLike.congr_fun cmp (A z)
    refine Eq.trans ?_ (congrArg (inner ℝ (∫ x, partX i φ x • energyGradient J i w x)) e).symm
    exact m1_letter_x wx wy k (my k) i (twoHoleTheoremM_part_smooth i sx) (cx.fderiv_apply ℝ _)
      «ω» sy cy (V k) a (J (A z)) rep
      ((read k).mono fun _ h => h.mono fun _ e ix iy => e (twoHoleTheoremM_part_support i φ ix) iy)
      J K sym w val
  have y : (1/2:ℝ) * (∑ j, (pair (partX j β) φ (fun r => dy j r.swap)).re) =
      (1/2:ℝ) * (∑ j, inner ℝ (energyGradient IdH j
          (cutEnergy IdH «ω» (probe (H := energyGraph 3 IdH) b (W k))))
        (energyGradient IdH j t)) +
      inner ℝ (probe (H := Column 3 H) b ((topZeroChartErrorMap IdH «ω»).compLpL 2 volume (W k)))
        (J (A z)) :=
    (m1_letter_y wy k (my k) sx cx «ω» sy cy (W k) a (read k)).trans (congrArg (HAdd.hAdd _)
      (congrArg (inner ℝ (probe (H := Column 3 H) b
        ((topZeroChartErrorMap IdH «ω»).compLpL 2 volume (W k)))) test))
  have driftX (i : Fin n) :
      (pair φ β (fun r => liftDriftComponent κ i r.1 • dx i r)).re =
        inner ℝ (probe b ((tagCutMap «ω»).compLpL 2 volume (x_component hn κ i (DX i)))) (J (A z)) :=
    m1_letter_x_drift hn κ i wx wy (mx i) k (my k) sx cx «ω» sy cy (V k) DX weak a (J (A z)) rep (read k)
  have driftY (j : Fin 3) :
      (pair β φ (fun r => liftDriftComponent ζ j r.1 • dy j r.swap)).re =
        inner ℝ (probe b ((tagCutMap «ω»).compLpL 2 volume
          ((m1DriftStep IdH ζ j k).compLpL 2 volume (W j)))) (J (A z)) := by
    refine m1_letter_drift «ω» k j ζ sx.continuous cx sy cy (my j) (W j) a (J (A z)) rep ?_
    filter_upwards [read j,(energyValue IdH).coeFn_compLpL (W j)] with r h e
    change V j r = energyValue IdH (W j r) at e
    rw [← e]
    exact h
  have graph := m1_letter_varying I R B₀ form A P «ω» b (W k) sy cy θ cmp sym w val
  have hx := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => x i
  have hdx := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => driftX i
  have hdy := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => driftY j
  exact letter_close _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ κ ζ C _
    (letter_real_energy κ ζ φ β U dx dy q f law) hx hdx hdy mass src y reg graph
    (letter_ord (probe b) ((tagCutMap «ω»).compLpL 2 volume) (J (A z)) (topZeroSlices Y) (V k)
      ((topZeroChartErrorMap IdH «ω»).compLpL 2 volume (W k)) (fun i => x_component hn κ i (DX i))
      (fun t => (m1DriftStep IdH ζ t k).compLpL 2 volume (W t)) (κ^2/2 + (C + ζ^2/2)))

end ThermalCrystals.Ground.LiftRegularity
