module

public import ThermalCrystals.Ground.ConormalTagFormEquation

/-! # Transferring the primitive tag and pole sources to a shorter word -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)

/-- The weak tagged Hamiltonian paired with a compact scalar test. -/
def conormalTagPair (Z : ℝ) (φ : Phys → ℝ) (u : Phys → H) := ∫ x : Phys, tagCoulombTest Z φ x • u x

/-- The signed Coulomb potential paired with a compact scalar test. -/
def conormalPolePair (Z : ℝ) (φ : Phys → ℝ) (u : Phys → H) := Z • ∫ x : Phys, φ x • (‖x‖⁻¹ • u x)

/-- Moving a conormal generator from the smooth test back onto the preceding
column. The point Coulomb source includes the dilation correction and
uses the divided gradient in Hardy space on a chart through the origin. -/
theorem ConormalGenerator.transport_tag_pole [TopologicalSpace.SeparableSpace H] (V : ConormalGenerator)
    (U : Set Phys) (Z : ℝ) {u v : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 μ) (hg : ∀ j, MemLp (g j) 2 μ) (hw : HasHilbertWeakGradient u g)
    (actual : v=ᵐ[μ] V.ofGradient g) (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (inside : tsupport φ⊆U) :
    -conormalTagPair Z (V.adjointTest φ) u = conormalTagPair Z φ v -
      V.radialDegree • ((2:ℝ) • conormalTagPair Z φ u + conormalPolePair Z φ u) ∧
    -conormalPolePair Z (V.adjointTest φ) u = conormalPolePair Z φ v - V.radialDegree • conormalPolePair Z φ u := by
  let d := V.radialDegree
  let p := fun x : Phys => ‖x‖⁻¹ • u x
  let q := fun x : Phys => ‖x‖⁻¹ • v x
  have hT := V.coulomb_source U Z hu hg hw (fun ψ => conormalTagPair Z ψ u) (fun _ _ _ _ => rfl) φ hs hc inside
  have tv : conormalTagPair Z φ v=conormalTagPair Z φ (V.ofGradient g) := integral_congr_ae (actual.mono fun x e => congrArg (tagCoulombTest Z φ x • ·) e)
  constructor
  · rw [tv]
    change conormalTagPair Z φ (V.ofGradient g) = -conormalTagPair Z (V.adjointTest φ) u + V.radialDegree • ((2:ℝ) • conormalTagPair Z φ u+conormalPolePair Z φ u) at hT
    rw [hT,add_sub_cancel_right]
  · have weak : V.WeakDerivativeOn U u v := by
      intro ψ s c inU
      exact (V.weakDerivative_ofGradient U hu hg hw ψ s c inU).trans (congrArg Neg.neg (integral_congr_ae (actual.symm.mono fun x e => congrArg (ψ x • ·) e)))
    have mp : MemLp p 2 μ := column_div_radius_memLp hu hg hw
    have mq : MemLp q 2 μ := (V.div_radius_memLp hg).ae_eq (actual.symm.mono fun x e => congrArg (‖x‖⁻¹ • ·) e)
    have ip := (mp.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport (V.adjointTest_smooth hs).continuous
      (hc.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support _))
    have ip₀ := (mp.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hs.continuous hc
    have idp : Integrable (fun x => d • (φ x • p x)) μ := ip₀.smul d
    have pole := V.pole_weak U weak (mp.locallyIntegrable (by norm_num)) (mq.locallyIntegrable (by norm_num)) hs hc inside
    have ex : (∫ x, V.adjointTest φ x • p x)-d • (∫ x, φ x • p x) = -∫ x, φ x • q x := by
      rw [←integral_smul,←integral_sub ip idp]
      apply Eq.trans _ pole
      apply integral_congr_ae (.of_forall fun x => ?_)
      simp only [ConormalGenerator.adjointTest,d,p,smul_smul,←sub_smul]
      congr 1;ring
    change -(Z • (∫ x, V.adjointTest φ x • p x)) = Z • (∫ x, φ x • q x) - d • (Z • (∫ x, φ x • p x))
    rw [smul_comm d Z,←smul_sub,←smul_neg]
    apply congrArg (Z • ·)
    have read : (∫ x, φ x • q x) = -((∫ x, V.adjointTest φ x • p x)-d • (∫ x, φ x • p x)) := by rw [ex,neg_neg]
    rw [read];abel

end ThermalCrystals.Ground.ColumnRegularity
