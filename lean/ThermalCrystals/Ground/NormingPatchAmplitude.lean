module

public import ThermalCrystals.Ground.MultiplierSymbols
public import ThermalCrystals.Ground.NormingFieldCutoff

/-! # The two-patch field amplitude on the spectator torus -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

namespace SpectatorSymbol
variable {S : Lattice} {n : ℕ}

/-- The total regularized electric field at an observation point for a spectator configuration. -/
def observationField (S : Lattice) (H : Cell → ℝ) (η : NeutralSmear) (ionic : Phys → Phys)
    (y : Fin n → Cell) (t : Phys) : Phys :=
  ionic t + neutralField S H η (List.ofFn fun i => (-1,y i)) (greenProjection S t)

/-- Both observation patches enter the same square root before any truncation. -/
def patchAmplitude (S : Lattice) (H : Cell → ℝ) (η : NeutralSmear) (I J : Phys → Phys)
    (O V : Set Phys) (y : Fin n → Cell) : ℝ :=
  Real.sqrt (1 + ((∫ t in O, ‖observationField S H η I y t‖^2) +
    ∫ t in V, ‖observationField S H η J y t‖^2))

theorem patchAmplitude_lift (H : Cell → ℝ) (η : NeutralSmear) (I J : Phys → Phys) (O V : Set Phys) :
    lift S (patchAmplitude S H η I J O V (n:=n)) =
      twoHoleFieldAmplitude O V (twoHoleSpectatorField S H η I) (twoHoleSpectatorField S H η J) := rfl

private theorem patchIntegral_smooth {H : Cell → ℝ} (hH : IsPeriodicGreen S H) (η : NeutralSmear)
    {I : Phys → Phys} {O : Set Phys} (hI : ContDiffOn ℝ 1 I O) (hO : IsCompact O) :
    ContDiff ℝ 1 (fun q : Fin n → Phys => ∫ t in O, ‖twoHoleSpectatorField S H η I q t‖^2) := by
  let U : Set (Fin n → Phys) := univ
  have field : ContDiffOn ℝ 1 (Function.uncurry (twoHoleSpectatorField S H η I (n:=n))) (U ×ˢ O) := by
    change ContDiffOn ℝ 1 (fun z : (Fin n → Phys) × Phys => I z.2 +
      neutralField S H η (List.ofFn fun i => (-1,greenProjection S (z.1 i))) (greenProjection S z.2)) (U ×ˢ O)
    simp_rw [twoHole_electronField_eq_sum S hH]
    have ionic : ContDiffOn ℝ 1 (fun z : (Fin n → Phys) × Phys => I z.2) (U ×ˢ O) :=
      hI.comp contDiff_snd.contDiffOn (fun x (hx : x ∈ U ×ˢ O) => hx.2)
    apply ionic.add
    apply ContDiffOn.sum
    intro i _
    exact (((twoHole_smearField_smooth S hH η [(-1,0)]).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp
      (contDiff_snd.sub ((contDiff_apply ℝ _ i).comp contDiff_fst))).contDiffOn
  have e : ContDiffOn ℝ 1 (Function.uncurry fun (q : Fin n → Phys) t => ‖twoHoleSpectatorField S H η I q t‖^2)
      (U ×ˢ O) := field.norm_sq ℝ
  exact contDiffOn_univ.mp (ContDiffOn.parametric_integral (μ:=volume) isOpen_univ hO Subset.rfl e hO.measure_lt_top.ne)

theorem patchAmplitude_smooth {H : Cell → ℝ} (hH : IsPeriodicGreen S H) (η : NeutralSmear)
    {I J : Phys → Phys} {O V : Set Phys} (hI : ContDiffOn ℝ 1 I O) (hJ : ContDiffOn ℝ 1 J V)
    (hO : IsCompact O) (hV : IsCompact V) :
    ContDiff ℝ 1 (lift S (patchAmplitude S H η I J O V (n:=n))) := by
  rw [patchAmplitude_lift]
  apply (contDiff_const.add ((patchIntegral_smooth hH η hI hO).add (patchIntegral_smooth hH η hJ hV))).sqrt
  intro x
  have h₁ : 0 ≤ ∫ t in O, ‖twoHoleSpectatorField S H η I x t‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have h₂ : 0 ≤ ∫ t in V, ‖twoHoleSpectatorField S H η J x t‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  change (1:ℝ) + (_ + _) ≠ 0
  linarith

/-- The integrated two-patch field amplitude is invariant under spectator permutations. -/
theorem patchAmplitude_perm {H : Cell → ℝ} (hH : IsPeriodicGreen S H) (η : NeutralSmear)
    {I J : Phys → Phys} {O V : Set Phys} (hI : ContDiffOn ℝ 1 I O) (hJ : ContDiffOn ℝ 1 J V)
    (hO : IsCompact O) (hV : IsCompact V) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    rep S _ (patchAmplitude_smooth hH η hI hJ hO hV) (q ∘ π) =
      rep S _ (patchAmplitude_smooth hH η hI hJ hO hV) q := by
  choose x hx using fun i => (greenProjection_openQuotient S).surjective (q i).1
  have perm (A : Phys → Phys) (t : Phys) : twoHoleSpectatorField S H η A (x ∘ π) t = twoHoleSpectatorField S H η A x t := by
    simp only [twoHoleSpectatorField,twoHole_electronField_eq_sum S hH,Function.comp_apply]
    exact congrArg (A t + ·) (Equiv.sum_comp π fun i => twoHoleElectronKernel S H η (t-x i))
  change patchAmplitude S H η I J O V (fun i => (q (π i)).1) = patchAmplitude S H η I J O V (fun i => (q i).1)
  have eq₁ : (fun i => (q (π i)).1) = (fun i => greenProjection S ((x ∘ π) i)) := funext fun i => (hx (π i)).symm
  have eq₂ : (fun i => (q i).1) = (fun i => greenProjection S (x i)) := funext fun i => (hx i).symm
  let A := patchAmplitude S H η I J O V (n:=n)
  let M := twoHoleFieldAmplitude O V (twoHoleSpectatorField S H η I (n:=n)) (twoHoleSpectatorField S H η J)
  have lifted (y : Fin n → Phys) : A (fun i => greenProjection S (y i)) = M y := rfl
  calc A (fun i => (q (π i)).1) = M (x ∘ π) := (congrArg A eq₁).trans (lifted _)
       _ = M x := by simp only [M,twoHoleFieldAmplitude,perm]
       _ = _ := (lifted x).symm.trans (congrArg A eq₂.symm)

end SpectatorSymbol
end ThermalCrystals.Ground
