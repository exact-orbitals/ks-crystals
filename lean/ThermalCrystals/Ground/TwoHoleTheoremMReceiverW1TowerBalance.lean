import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerY

/-! # Signed compact product on the sharp paired graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open TopZero
open private flux_coeff from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxDrift
open private flux_product_integral from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxPair
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

variable {n p : ℕ} {H Q E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys
local notation "part" => twoHoleTheoremM_part

/-- The globally square-integrable representative may differ from the
physical row outside the support. Apply once to the G1 source and once
to each bounded radial coefficient times a measured first derivative. -/
theorem m1_tower_pair_test {φ : Space n → ℝ} (sx : Continuous φ) (cx : HasCompactSupport φ)
    {τ : Phys → ℝ} (st : Continuous τ) (ct : HasCompactSupport τ)
    {f : Z → ℂ} (mf : MemLp f 2 volume) {v : Z → H} (mv : MemLp v 2 volume)
    (s : Z → H) (a : H)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport τ → inner ℝ (v (x,y)) a = (f (x,y)).re)
    (agree : ∀ᵐ r : Z ∂volume, r.1 ∈ tsupport φ → r.2 ∈ tsupport τ → v r = s r) :
    (pair φ τ f).re = inner ℝ (∫ r : Z, (φ r.1 * τ r.2) • s r) a := by
  have eq : (∫ r : Z, (φ r.1 * τ r.2) • v r) = ∫ r : Z, (φ r.1 * τ r.2) • s r := by
    apply integral_congr_ae
    filter_upwards [agree] with r h
    by_cases x : r.1 ∈ tsupport φ
    · by_cases y : r.2 ∈ tsupport τ
      · rw [h x y]
      · rw [image_eq_zero_of_notMem_tsupport y,mul_zero,zero_smul,zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport x,zero_mul,zero_smul,zero_smul]
  rw [← eq,← flux_product_integral mv sx cx st ct,← pair_swap φ τ f]
  symm
  refine topZero_contract_pair st ct sx cx (topZeroSlices v) a (fun r => f r.swap)
    (pair_integrable st ct sx cx (swap_lp mf)) ?_
  filter_upwards [read,topZeroSlices_ae mv] with x hx ex
  filter_upwards [hx,ex] with y hy ey
  intro iy ix
  rw [ey]
  exact hy ix iy

private theorem paired_sum (g x y r e M s q B₀ B₂ Bk Bj ζ C : ℝ)
    (law : ((C + ζ^2/2) * M - x) + (y + r - ζ^2/2 * M) + q = s)
    (reg : q + C * M = B₂ + Bk + Bj + B₀)
    (graph : g = B₀ + y + e) :
    g = s + x - r + e - B₂ - Bk - Bj := by
  linear_combination law - reg + graph

/-- This is the compact equality consumed by m1_mode_product_of_flux.
The mixed jet Y measures the mode. S is the once-gated source. The
input reg combines the physical reference shift with the four terms
of m1_tower_seed_matrix. No higher graph enters the kinetic terms. -/
theorem m1_tower_pair_balance (hn : 2 < n) (κ ζ C : ℝ) (j k : Fin 3) (ξ : Cutoff n) («ω» : Cutoff 3)
    (I : Q →L[ℝ] H) (inj : Function.Injective I) (R : E ≃L[ℝ] energyGraph 3 I)
    (B₀ B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (form : ∀ u v : E, inner ℝ u v = secondTagVaryingPair I B₀ (R u) (R v))
    (A : E →L[ℝ] E) (B : Q →L[ℝ] Q) (P : H →L[ℝ] H) (act : I.comp B = P.comp I)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (flat : ∀ x ∈ tsupport φ, ξ x = 1)
    {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ) (θ : Q)
    {U : Z → ℂ} {dx : Fin n → Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (mu : MemLp U 2 volume) (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ i, MemLp (dy i) 2 volume)
    (wx : HasMixedWeakGradientX U dx) (wy : HasMixedWeakGradientY U dy)
    {Y : List (Fin n) → List (Fin 3) → Z → H} (measured : IsMixedSobolevJet p 2 Y)
    {T : List (Fin n) → Space n → Column 3 H} (jet : IsHilbertSobolevJet 1 T)
    (S : Z → H) (q f : Z → ℂ) (u uj uk : Column n (Column 3 Q)) :
    let J := (energyValue I).comp R.toContinuousLinearMap
    let K := P.compLpL 2 (volume : Measure Phys)
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let z := R.symm (yGraphTest I ψ sy cy θ)
    let v := R (A z)
    let a := P (I θ)
    let h := cutColumn ξ (topZeroSlices (Y [] [j,k]))
    let τ := yTestDerivative k (yTestDerivative j (⇑«ω» * ψ))
    let test := energyTransverse I v
    J.comp A = K.comp J → K.toLinearMap.IsSymmetric →
    ∀ w : energyGraph n J,
      K.compLpL 2 volume (energyValue J w) = m1_box ξ «ω» (Y [] [j,k]) →
      K.compLpL 2 volume (energyValue J w) = jetColumn (T []) →
      (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (Y [] [] (x,y)) a = (U (x,y)).re) →
      (∀ i, ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (Y [] [i] (x,y)) a = (dy i (x,y)).re) →
      energy κ ζ φ τ U dx dy q = pair φ τ f →
      (pair φ τ f).re = inner ℝ (∫ r : Z, (φ r.1 * τ r.2) • S r) a →
      (pair φ τ q).re + C * (pair φ τ U).re =
        inner ℝ (secondTagFormAction B₂ (probe b u)) test +
        inner ℝ (secondTagFormAction Bk (probe b uj)) test +
        inner ℝ (secondTagFormAction Bj (probe b uk)) test +
        inner ℝ (secondTagFormAction B₀ (energyTransverse I (R (probe b (energyTransverse J w)))))
          (energyTransverse I (R (A (A z)))) →
      inner ℝ (probe b (energyTransverse J w)) (A (A z)) =
        inner ℝ (∫ r : Z, (φ r.1 * τ r.2) • S r) a +
        inner ℝ (m1ModeKinetic κ (C+ζ^2/2) T φ) (energyValue I v) -
        (∑ i, inner ℝ (∫ r : Z, (φ r.1 * τ r.2) • liftDriftComponent ζ i r.2 • Y [] [i] r) a) +
        inner ℝ (probe b h) (m1ChartTest I «ω» v) -
        inner ℝ (secondTagFormAction B₂ (probe b u)) test -
        inner ℝ (secondTagFormAction Bk (probe b uj)) test -
        inner ℝ (secondTagFormAction Bj (probe b uk)) test := by
  intro J K b z v a h τ test cmp sym w val kineticVal read edge law src reg
  have st : ContDiff ℝ ∞ τ := yTestDerivative_smooth k (yTestDerivative_smooth j («ω».contDiff.mul sy))
  have cm : HasCompactSupport (⇑«ω» * ψ) := cy.mul_left
  have ct : HasCompactSupport τ := (cm.fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
  have sj : tsupport (yTestDerivative j (⇑«ω» * ψ)) ⊆ tsupport (⇑«ω») :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tsupport_mul_subset_left
  have sub : tsupport τ ⊆ tsupport (⇑«ω») := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sj
  have drift (i : Fin 3) :
      (pair τ φ (fun r => liftDriftComponent ζ i r.1 • dy i r.swap)).re =
        inner ℝ (∫ r : Z, (φ r.1 * τ r.2) • liftDriftComponent ζ i r.2 • Y [] [i] r) a := by
    let c := fun r : Z => liftDriftComponent ζ i r.2
    have mc := flux_coeff (n := n) ζ i
    have sw : pair τ φ (fun r => liftDriftComponent ζ i r.1 • dy i r.swap) =
        pair φ τ (fun r => c r • dy i r) := pair_swap φ τ (fun r => c r • dy i r)
    rw [sw]
    refine m1_tower_pair_test sx.continuous cx st.continuous ct (mc.smul (my i))
      (mc.smul (measured.memLp [] [i] (by simp) (by simp)))
      (fun r => c r • Y [] [i] r) a ?_ (.of_forall fun _ _ _ => rfl)
    filter_upwards [edge i] with x hx
    filter_upwards [hx] with y hy
    intro ix iy
    simp only [Pi.smul_apply',real_inner_smul_left,Complex.smul_re,smul_eq_mul,hy ix (sub iy)]
  have rep : ⇑(energyValue I v) =ᵐ[volume] fun y => ψ y • a :=
    (m1_flux_test I R A P «ω» sy cy θ cmp).1
  have x : (kinetic κ φ τ U dx).re =
      (C+ζ^2/2) * (pair φ τ U).re - inner ℝ (m1ModeKinetic κ (C+ζ^2/2) T φ) (energyValue I v) :=
    m1_tower_pair_x hn κ (C+ζ^2/2) j k ξ «ω» mu wx mx sx cx flat sy cy measured jet
      (kineticVal.symm.trans val) a (energyValue I v) rep read
  have graph := m1_tower_pair_y j k ξ «ω» I inj R B₀ form A B P act mu wy sx cx flat sy cy θ
    measured read cmp sym w val
  have bottom := congrArg Complex.re law
  rw [energy,Complex.add_re,Complex.add_re,x,src] at bottom
  simp only [kinetic,pair_swap φ τ U,Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul,
    Complex.re_sum,drift] at bottom
  exact paired_sum _ _ _ _ _ _ _ _ _ _ _ _ ζ C bottom reg graph

end ThermalCrystals.Ground.LiftRegularity
