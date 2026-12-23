module

public import ThermalCrystals.Ground.MultiplierCutoffQuadratic
public import ThermalCrystals.Ground.MultiplierShiftedEnergy

/-! # The integral of the mixed held form on the ground column -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier ColumnRegularity
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "P" => TwoColumnIndex (N-2)
local notation "K" => ColumnSpace' S (N-2)
local notation "X" => Euclid 6
local notation "μ" => (volume : Measure X)
local notation "ν" => twoTagColumnMeasure S (N-2)

set_option maxHeartbeats 1200000 in
/-- At a fixed observation, Fubini turns the mixed-form estimate into
the positive signed pairing on exactly the masked joint measure. -/
theorem twoColumn_shifted_pair (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (σ : ℝ)
    (cut : FieldTagCutoffs S) {δ a C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (gx : ∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius S))
    (gy : ∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius S))
    (sx : tsupport cut.χ ⊆ closedBall c a) (sy : tsupport cut.η ⊆ closedBall R a)
    (field count : Rep (N-2)) (dm : FirstDerivatives S field) (ds : FirstDerivatives S count)
    (one : ∀ q, 1 ≤ count q)
    (pm : ∀ (π : Equiv.Perm (Fin (N-2))) q, field (q ∘ π) = field q)
    (ps : ∀ (π : Equiv.Perm (Fin (N-2))) q, count (q ∘ π) = count q)
    (t : FieldTest) :
    let x := greenProjection S c
    let y := greenProjection S R
    let Q (v : K) (w : Phys × Phys) := Γ.twoHoleRegularForm (n:=N-2) (by omega) green x y
       (twoHoleSiteCharge M l hl x) (twoHoleSiteCharge M l hl y) w.1 w.2 v+σ*‖v‖^2
    (∀ u : K, TwoHoleFormDomain x y δ u → ∀ w : Phys × Phys, ‖w‖ ≤ a → ‖u‖^2 ≤ Q u w) →
    (∀ u v : K, TwoHoleFormDomain x y δ u → TwoHoleFormDomain x y δ v →
      ∀ w : Phys × Phys, ‖w‖ ≤ a →
      let entry := fun p : P => (field p.2.2.2:ℂ)*(conj (u p)*v p)
      Integrable entry ν ∧ ‖∫ p, entry p ∂ν‖ ≤ C*(Real.sqrt (Q u w)*Real.sqrt (Q v w))) →
    let q := fun b => Γ.fieldCutoffQuadratic hn green c R σ cut (t.spectatorCutoff b x y δ field count one)
    (∀ b, 0 ≤ᵐ[μ] q b) ∧ (t.pair (fun w : X × P => field w.2.2.2.2) (fun w => count w.2.2.2.2)
      (Γ.twoColumnFieldMeasure hn cut x y (2*δ)) ≤
      ENNReal.ofReal (C*Real.sqrt (∫ z, q false z ∂μ)*Real.sqrt (∫ z, q true z ∂μ))) := by
  intro x y Q hpos hpair q
  let g b := t.spectatorCutoff b x y δ field count one
  let G b := t.spectatorCutoffFirst b x y δ field count dm ds one
  let v b := Γ.fieldCutoffVector hn cut (g b)
  let m := jointTagCutoff cut.χ cut.η
  let J := twoHoleSmoothRep (N-2) x y (2*δ)
  let mark := fun w : X × P => m w.1*J w.2.2.2.2
  let raw := Γ.twoColumnChartEntry hn
  let M₀ := fun w : X × P => field w.2.2.2.2
  let S₀ := fun w : X × P => count w.2.2.2.2
  let ψ := fun b (w : X × P) => t.value b (M₀ w) (S₀ w) • (mark w • raw w)
  let wtag (z : X) : Phys × Phys := ((jointTagCoords z).1-c,(jointTagCoords z).2-R)
  have admiss b := Γ.fieldCutoffVector_domain hn cut x y hδ (g b) (G b)
    (t.spectatorCutoff_perm b x y δ field count one pm ps) (t.spectatorCutoff_padded b x y hδ field count one)
  have near {z : X} (h : m z ≠ 0) : ‖wtag z‖ ≤ a := by
    have ne : cut.χ (jointTagCoords z).1 ≠ 0 ∧ cut.η (jointTagCoords z).2 ≠ 0 := mul_ne_zero_iff.mp h
    exact max_le (mem_closedBall_iff_norm.mp (sx (subset_tsupport _ ne.1)))
      (mem_closedBall_iff_norm.mp (sy (subset_tsupport _ ne.2)))
  have outside {z : X} (e : m z = 0) (b : Bool) : q b z = 0 := by
    have vz : v b z = 0 := by change twoHoleColumnMult S _ (m z • _) = 0; rw [e,zero_smul,map_zero]
    change Q (v b z) (wtag z) = 0
    rw [vz]
    have zero := Γ.twoHoleShiftedForm_smul (n:=N-2) (by omega) green x y σ (wtag z).1 (wtag z).2 (0:K) 0
    simpa only [Q,zero_smul,norm_zero,zero_pow (by decide : 2≠0),zero_mul] using zero
  have pos b : 0 ≤ᵐ[μ] q b := by
    filter_upwards [admiss b] with z dom
    by_cases e : m z=0
    · exact (outside e b).ge
    · exact (sq_nonneg ‖v b z‖).trans (hpos (v b z) dom (wtag z) (near e))
  have iq b := (Γ.fieldCutoffQuadratic_integral hn green c R σ cut (g b) (G b)
    (t.spectatorCutoff_perm b x y δ field count one pm ps) gx gy).1
  have coord : Measurable (fun w : X × P => w.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine ⟨pos,t.masked_shifted_pair μ ν mark raw M₀ S₀ (Γ.memLp_twoColumnChartEntry_mask hn cut J)
    (field.continuous.measurable.comp coord) (count.continuous.measurable.comp coord) q iq pos hC ?_⟩
  intro ψ₀
  have ve b : ∀ᵐ z ∂μ, ∀ᵐ p ∂ν, ψ b (z,p) = v b z p := by
    filter_upwards [Γ.fieldCutoffVector_ae hn cut (g b)] with z eqn
    filter_upwards [eqn] with p eqp
    rw [eqp]
    change t.value b (field p.2.2.2) (count p.2.2.2) • ((m z*J p.2.2.2) • raw (z,p)) =
      (m z*(J p.2.2.2*t.value b (field p.2.2.2) (count p.2.2.2))) • raw (z,p)
    rw [smul_smul]
    congr 1
    ring
  filter_upwards [admiss false,admiss true,ve false,ve true] with z df dt vf vt
  change |∫ p : P, (inner ℂ (ψ false (z,p)) (M₀ (z,p) • ψ true (z,p))).re ∂ν| ≤ _
  by_cases e : m z=0
  · simp [ψ,mark,e]
    positivity
  have h := hpair _ _ df dt _ (near e)
  let entry (p : P) := (field p.2.2.2:ℂ)*(conj (v false z p)*v true z p)
  have eqn : (fun p : P => (inner ℂ (ψ false (z,p)) (M₀ (z,p) • ψ true (z,p))).re) =ᵐ[ν]
      fun p => (entry p).re := by
    filter_upwards [vf,vt] with p f t'
    rw [f,t']
    apply congrArg Complex.re
    change inner ℂ (v false z p) ((field p.2.2.2) • v true z p) = _
    simp [entry,RCLike.inner_apply,Complex.real_smul,mul_assoc,mul_comm]
  have ie : Integrable entry (ν) := h.1
  rw [integral_congr_ae eqn]
  have re : (∫ p, (entry p).re ∂ν) = (∫ p, entry p ∂ν).re := integral_re ie
  rw [re]
  exact (Complex.abs_re_le_norm _).trans (h.2.trans_eq (mul_assoc ..).symm)

end GroundCell
end ThermalCrystals.Ground
