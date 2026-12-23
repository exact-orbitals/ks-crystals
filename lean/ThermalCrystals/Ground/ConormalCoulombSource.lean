module

public import ThermalCrystals.Ground.ConormalHardySource
public import ThermalCrystals.EuclideanWeyl
public import ThermalCrystals.EuclideanCalculus

/-! # The distributional x-source for each physical conormal generator -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff Laplacian
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The negative of the formal adjoint of the conormal derivative. -/
def ConormalGenerator.adjointTest (V : ConormalGenerator) (φ : Phys → ℝ) (x : Phys) :=
  V.testDerivative φ x + V.div*φ x

theorem ConormalGenerator.adjointTest_smooth (V : ConormalGenerator) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (V.adjointTest φ) := (V.testDerivative_smooth hφ).add (contDiff_const.mul hφ)

theorem ConormalGenerator.adjointTest_support (V : ConormalGenerator) (φ : Phys → ℝ) :
    tsupport (V.adjointTest φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have h₀ := image_eq_zero_of_notMem_tsupport h
  have h₁ := image_eq_zero_of_notMem_tsupport (fun hs => h (V.testDerivative_support φ hs))
  exact hx (by simp [ConormalGenerator.adjointTest,h₀,h₁])

theorem ConormalGenerator.laplacian_adjointTest (V : ConormalGenerator) {φ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Phys) :
    Δ (V.adjointTest φ) x = V.adjointTest (Δ φ) x+2*V.radialDegree*Δ φ x := by
  have h2 (h : ContDiff ℝ ∞ φ) : ContDiffAt ℝ 2 φ x := (h.of_le (by norm_num)).contDiffAt
  have h₀ := (V.testDerivative_smooth hφ).contDiffAt (x := x) |>.of_le (by norm_num : (2:ℕ∞ω) ≤ ∞)
  change Δ (V.testDerivative φ + (V.div:ℝ) • φ) x = _
  have hdiv : ContDiffAt ℝ 2 ((V.div:ℝ) • φ) x := (h2 hφ).const_smul V.div
  rw [h₀.laplacian_add hdiv,InnerProductSpace.laplacian_smul _ (h2 hφ)]
  cases V with
  | dilation => simp [ConormalGenerator.adjointTest,dilation_laplacian_commutator hφ,ConormalGenerator.radialDegree]; ring
  | rotation j => simp [ConormalGenerator.adjointTest,rotation_laplacian_commutator j hφ,ConormalGenerator.radialDegree]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The column paired with the Laplacian of the scalar tag test. -/
def tagLapPair (φ : Phys → ℝ) (u : Phys → H) := ∫ x, Δ φ x • u x
/-- The Coulomb-weighted column paired with the scalar tag test. -/
def tagPolePair (φ : Phys → ℝ) (u : Phys → H) := ∫ x, φ x • (‖x‖⁻¹ • u x)

omit [CompleteSpace H] in
theorem tag_pair_eq (Z : ℝ) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {u : Phys → H} (hu : LocallyIntegrable u volume)
    (hr : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹ • u x) volume) :
    (∫ x, tagCoulombTest Z φ x • u x) = (-(1/2):ℝ) • tagLapPair φ u - Z • tagPolePair φ u := by
  have h₁ : Integrable (fun x => Δ φ x • u x) := hu.integrable_smul_left_of_hasCompactSupport
    (contDiff_laplacian hφ).continuous (hc.of_isClosed_subset (isClosed_tsupport _) tsupport_laplacian_subset)
  have h₂ : Integrable (fun x : Phys => φ x • (‖x‖⁻¹ • u x)) := hr.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have hk : Integrable (fun x : Phys => (-(1/2):ℝ) • (Δ φ x • u x)) := h₁.smul (-(1/2):ℝ)
  have hv : Integrable (fun x : Phys => Z • (φ x • (‖x‖⁻¹ • u x))) := h₂.smul Z
  rw [tagLapPair,tagPolePair,←integral_smul,←integral_smul,←integral_sub hk hv]
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [tagCoulombTest,smul_smul,←sub_smul]
  congr 1
  ring

/-- In a local weak equation Lₓu=S, the first conormal column solves
Lₓ(Vu)=V S for a rotation and Lₓ(Λu)=ΛS+2Lₓu+(Z/r)u for a dilation. The source
is an arbitrary functional on compact tests. Both zero charge and tests crossing the
centre are included. Only first weak derivatives of the preceding column are assumed. -/
theorem ConormalGenerator.coulomb_source [TopologicalSpace.SeparableSpace H] (V : ConormalGenerator)
    (U : Set Phys) (Z : ℝ) {u : Phys → H} {g : Fin 3 → Phys → H}
    (hu : MemLp u 2 (volume : Measure Phys)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient u g) (S : (Phys → ℝ) → H)
    (eqn : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x : Phys, tagCoulombTest Z ψ x • u x) = S ψ)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hU : tsupport φ ⊆ U) :
    (∫ x : Phys, tagCoulombTest Z φ x • V.ofGradient g x) =
      -S (V.adjointTest φ)+V.radialDegree • ((2:ℝ) • S φ + Z • ∫ x : Phys, φ x • (‖x‖⁻¹ • u x)) := by
  let v := V.ofGradient g
  let A := V.adjointTest φ
  have hA := V.adjointTest_smooth hφ
  have sc : HasCompactSupport A := hc.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support φ)
  have sd := (V.adjointTest_support φ).trans hU
  have hi := hu.locallyIntegrable (by norm_num)
  have hv := V.ofGradient_locallyIntegrable hg
  have hr := (column_div_radius_memLp hu hg hw).locallyIntegrable (by norm_num)
  have hvr := (V.div_radius_memLp hg).locallyIntegrable (by norm_num)
  have d := V.weakDerivative_ofGradient U hu hg hw
  have hcΔ : HasCompactSupport (Δ φ) := hc.of_isClosed_subset (isClosed_tsupport _) tsupport_laplacian_subset
  have iΔ : Integrable (fun x => Δ φ x • u x) :=
    hi.integrable_smul_left_of_hasCompactSupport (contDiff_laplacian hφ).continuous hcΔ
  have iAΔ : Integrable (fun x : Phys => V.adjointTest (Δ φ) x • u x) :=
    hi.integrable_smul_left_of_hasCompactSupport (V.adjointTest_smooth (contDiff_laplacian hφ)).continuous
      (hcΔ.of_isClosed_subset (isClosed_tsupport _) (V.adjointTest_support _))
  have iP : Integrable (fun x : Phys => φ x • (‖x‖⁻¹ • u x)) := hr.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have iAP : Integrable (fun x : Phys => A x • (‖x‖⁻¹ • u x)) := hr.integrable_smul_left_of_hasCompactSupport hA.continuous sc
  have lap : tagLapPair A u = -tagLapPair φ v + (2*V.radialDegree) • tagLapPair φ u := by
    have h₀ := d (Δ φ) (contDiff_laplacian hφ) hcΔ (tsupport_laplacian_subset.trans hU)
    have h₁ : Integrable (fun x : Phys => (2*V.radialDegree) • (Δ φ x • u x)) := iΔ.smul _
    change (∫ x : Phys, V.adjointTest (Δ φ) x • u x) = -tagLapPair φ v at h₀
    rw [←h₀,tagLapPair,tagLapPair,←integral_smul,←integral_add iAΔ h₁]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [A,V.laplacian_adjointTest hφ,smul_smul,add_smul]
  have pole : tagPolePair A u = -tagPolePair φ v + V.radialDegree • tagPolePair φ u := by
    have hp := V.pole_weak U d hr hvr hφ hc hU
    change (∫ x : Phys, (V.testDerivative φ x + (V.div-V.radialDegree)*φ x) • (‖x‖⁻¹ • u x)) = -tagPolePair φ v at hp
    rw [←hp,tagPolePair,tagPolePair,←integral_smul]
    have h₁ : Integrable (fun x : Phys => V.radialDegree • (φ x • (‖x‖⁻¹ • u x))) := iP.smul _
    have h₂ : Integrable (fun x : Phys => (V.testDerivative φ x+(V.div-V.radialDegree)*φ x) • (‖x‖⁻¹ • u x)) := by
      refine (iAP.sub h₁).congr (.of_forall fun x => ?_)
      change A x • (‖x‖⁻¹ • u x)-V.radialDegree • (φ x • (‖x‖⁻¹ • u x)) = _
      dsimp only [A,ConormalGenerator.adjointTest]
      module
    rw [←integral_add h₂ h₁]
    apply integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [A,ConormalGenerator.adjointTest]
    module
  rw [←eqn A hA sc sd,←eqn φ hφ hc hU,tag_pair_eq Z hφ hc hv hvr,
    tag_pair_eq Z hA sc hi hr,tag_pair_eq Z hφ hc hi hr,lap,pole]
  change _ = -(_-_) + _ • ((2:ℝ) • (_-_) + Z • tagPolePair φ u)
  module

end ThermalCrystals.Ground.ColumnRegularity
