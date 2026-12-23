module

public import ThermalCrystals.Ground.TwoTagJointCorePair
public import ThermalCrystals.Ground.TwoTagJointSmoothKinetic

/-! The signed kinetic pairings of the cusp-gauged two-tag column equal the six gradient pairings on
the compact test core. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff

namespace ThermalCrystals.Ground
open ColumnRegularity Interacting LiftRegularity
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys
local notation "C6" => Euclid 6
local notation "μ6" => (volume : Measure C6)
local notation "μP" => (volume : Measure P)

set_option maxHeartbeats 4500000 in
/-- Both signed kinetic terms may be replaced by the six derivative
pairings on the compact Cartesian core. A hypothesis on the scalar support
keeps the cutoffs off the tested region; no regular-form or angular-tail
conclusion is implicit in this identity. -/
theorem twoColumn_yGauge_core_kinetic (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (c R : Phys) (ζ : ℝ) (cut : FieldTagCutoffs S) (T : K →L[ℂ] K)
    (A : Q →L[ℂ] K) {U : Set C6} {D : Q → Prop}
    (pt : ∀ z ∈ U, (cut.χ =ᶠ[𝓝 ((jointTagCoords z).1+c)] fun _ => 1) ∧
      (cut.η =ᶠ[𝓝 ((jointTagCoords z).2+R)] fun _ => 1))
    {p : ProductChartGraph 6 Q K} (hp : p ∈ productChartCore A U D) :
    let ux := fun (i : Fin 3) (z : P) =>
      cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1 + c)) (d (z.1 + c)) i z.2
    let u := Fin.addCases (motive := fun _ => P → K) ux uy
    let k := Γ.gaugedTaggedKinetics hn c R ζ cut T
    (2 : ℂ)⁻¹ * (∑ j : Fin 6, ∫ z : C6, ⟪(p.2 j) z, u j (jointTagCoords z)⟫_ℂ) =
      ∫ z : C6, ⟪A (p.1 z), (k (jointTagCoords z)).1 + (k (jointTagCoords z)).2⟫_ℂ := by
  classical
  intro ux f d uy u k
  let s : P → K := fun z => -((k z).1 + (k z).2)
  have norms := Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut
  have mu (j : Fin 6) : MemLp (u j) 2 μP := by
    refine Fin.addCases (motive := fun j : Fin (3+3) => MemLp (u j) 2 μP) ?_ ?_ j
    · intro i
      simpa only [u, Fin.addCases_left] using norms.2.1 i
    · intro i
      simpa only [u, Fin.addCases_right] using norms.2.2 i
  have prod := Γ.twoColumn_yGauge_product_integrable hn c R 0 ζ cut T (fun _ => 0) MemLp.zero
  have mkx : MemLp (fun z : P => (k z).1) 2 μP := (prod.1 _ (Or.inl rfl)).1
  have mky : MemLp (fun z : P => (k z).2) 2 μP := (prod.1 _ (Or.inr (Or.inr (Or.inl rfl)))).1
  have ms : MemLp s 2 μP := (mkx.add mky).neg
  let I (a : ProductChartGraph 6 Q K) := twoTagCorePair A
    ((ms.comp_measurePreserving jointTagCoords_preserving).toLp _)
    (fun j => ((mu j).comp_measurePreserving jointTagCoords_preserving).toLp _) a
  have read (a : ProductChartGraph 6 Q K) :
      I a = (∫ z : C6, ⟪s (jointTagCoords z), A (a.1 z)⟫_ℂ) +
        (2 : ℂ)⁻¹ * ∑ j : Fin 6, ∫ z : C6, ⟪u j (jointTagCoords z), (a.2 j) z⟫_ℂ :=
    twoTagCorePair_eq_integrals A s u ms mu a
  have atoms : ∀ a ∈ productChartJetAtoms A U D, I a = 0 := by
    rintro a ⟨φ, hφ, cφ, inside, v, _hv, va, ga⟩
    let ψ : P → ℂ := φ ∘ jointTagCoords.symm
    let w : P → K := fun z => ψ z • A v
    have smooth : ContDiff ℝ ∞ ψ := hφ.comp jointTagCoords.symm.contDiff
    have comp : HasCompactSupport ψ :=
      cφ.comp_isClosedEmbedding jointTagCoords.symm.toHomeomorph.isClosedEmbedding
    have sw : ContDiff ℝ ∞ w := smooth.smul contDiff_const
    have cw : HasCompactSupport w := comp.smul_right
    have plateau (z : P) (nz : w z ≠ 0) :
        (cut.χ =ᶠ[𝓝 (z.1+c)] fun _ => 1) ∧ (cut.η =ᶠ[𝓝 (z.2+R)] fun _ => 1) := by
      have nz' : φ (jointTagCoords.symm z) ≠ 0 := by
        intro h
        change ψ z = 0 at h
        exact nz (by simp only [w, h, zero_smul])
      simpa only [jointTagCoords.apply_symm_apply] using
        pt (jointTagCoords.symm z) (inside (subset_tsupport _ nz'))
    have kin := Γ.twoColumn_yGauge_jointSmooth_kinetic hn c R ζ cut T w sw cw plateau
    have mw := (jointSmooth_test sw cw).1
    have ha : ∀ᵐ z : C6 ∂μ6, A (a.1 z) = w (jointTagCoords z) := by
      filter_upwards [va] with z h
      simp only [h, w, ψ, Function.comp_apply, jointTagCoords.symm_apply_apply, map_smul]
    have hx (i : Fin 3) : ∀ᵐ z : C6 ∂μ6,
        (a.2 (Fin.castAdd 3 i)) z = jointSmoothDX w i (jointTagCoords z) := by
      filter_upwards [ga (Fin.castAdd 3 i)] with z h
      exact h.trans ((twoTagCore_pairAtom_rows hφ (A v) z).1 i).symm
    have hy (i : Fin 3) : ∀ᵐ z : C6 ∂μ6,
        (a.2 (Fin.natAdd 3 i)) z = jointSmoothDY w i (jointTagCoords z) := by
      filter_upwards [ga (Fin.natAdd 3 i)] with z h
      exact h.trans ((twoTagCore_pairAtom_rows hφ (A v) z).2 i).symm
    let e := jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have value :
        (∫ z : C6, ⟪s (jointTagCoords z), A (a.1 z)⟫_ℂ) =
          ∫ z : P, ⟪s z, w z⟫_ℂ := by
      rw [← jointTagCoords_preserving.integral_comp e]
      exact integral_congr_ae (ha.mono fun z h => congrArg (inner ℂ (s (jointTagCoords z))) h)
    have dx (i : Fin 3) :
        (∫ z : C6, ⟪u (Fin.castAdd 3 i) (jointTagCoords z), (a.2 (Fin.castAdd 3 i)) z⟫_ℂ) =
          ∫ z : P, ⟪ux i z, jointSmoothDX w i z⟫_ℂ := by
      rw [← jointTagCoords_preserving.integral_comp e]
      apply integral_congr_ae
      filter_upwards [hx i] with z h
      simp only [u, Fin.addCases_left, h]
    have dy (i : Fin 3) :
        (∫ z : C6, ⟪u (Fin.natAdd 3 i) (jointTagCoords z), (a.2 (Fin.natAdd 3 i)) z⟫_ℂ) =
          ∫ z : P, ⟪uy i z, jointSmoothDY w i z⟫_ℂ := by
      rw [← jointTagCoords_preserving.integral_comp e]
      apply integral_congr_ae
      filter_upwards [hy i] with z h
      simp only [u, Fin.addCases_right, h]
    have kx := congrArg (starRingEnd ℂ) kin.1
    have ky := congrArg (starRingEnd ℂ) kin.2
    simp only [map_mul, map_inv₀, map_ofNat, map_sum, ← integral_conj, inner_conj_symm] at kx ky
    rw [read, value, Fin.sum_univ_add (a := 3) (b := 3)]
    simp only [dx, dy, s, inner_neg_left, inner_add_left]
    rw [integral_neg, integral_add (jointPair_integrable mkx mw) (jointPair_integrable mky mw), mul_add]
    linear_combination kx + ky
  have h0 : I p = 0 := twoTagCorePair_zero_of_atoms A _ _ atoms hp
  rw [read] at h0
  have h := congrArg (starRingEnd ℂ) h0
  simp only [map_add, map_mul, map_inv₀, map_ofNat, map_sum, map_zero, ← integral_conj,
    inner_conj_symm, s, inner_neg_right, integral_neg] at h
  linear_combination h

end GroundCell
end ThermalCrystals.Ground
