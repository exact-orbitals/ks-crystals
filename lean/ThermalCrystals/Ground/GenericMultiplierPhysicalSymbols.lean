import ThermalCrystals.Ground.GenericMultiplierPeriodicSymbol
import ThermalCrystals.Ground.TwoHoleAmplitudeUniform

/-! # Scalar components of the actual spectator field and its count majorant -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

namespace SpectatorSymbol
variable {S : Lattice} {n : ℕ}

/-- The signed Cartesian field component of the restored ionic field and exactly
the remaining spectators, for a fixed observation position. -/
def fieldComponent (S : Lattice) (H : Cell → ℝ) (η : NeutralSmear) (I : Phys → Phys)
    (t : Phys) (a : Fin 3) (y : Fin n → Cell) : ℝ :=
  (I t + neutralField S H η (List.ofFn fun i => (-1,y i)) (greenProjection S t)) a

private theorem vectorSmooth {H : Cell → ℝ} (hH : IsPeriodicGreen S H) (η : NeutralSmear) (I : Phys → Phys)
    (t : Phys) : ContDiff ℝ ∞ (fun x : Fin n → Phys => twoHoleFrozenField S H η I x t) := by
  simp only [twoHoleFrozenField,twoHole_electronField_eq_sum S hH]
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  exact (twoHole_smearField_smooth S hH η [(-1,0)]).comp (contDiff_const.sub (contDiff_apply ℝ _ i))

theorem fieldComponent_smooth {H : Cell → ℝ} (hH : IsPeriodicGreen S H) (η : NeutralSmear) (I : Phys → Phys)
    (t : Phys) (a : Fin 3) : ContDiff ℝ 1 (lift S (fieldComponent S H η I t a (n:=n))) :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) a : Phys →L[ℝ] ℝ).contDiff.comp ((vectorSmooth hH η I t).of_le (by simp))

theorem fieldComponent_perm {H : Cell → ℝ} (hH : IsPeriodicGreen S H) (η : NeutralSmear) (I : Phys → Phys)
    (t : Phys) (a : Fin 3) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    rep S _ (fieldComponent_smooth hH η I t a) (q ∘ π) = rep S _ (fieldComponent_smooth hH η I t a) q := by
  choose x hx using fun i => (greenProjection_openQuotient S).surjective (q i).1
  change fieldComponent S H η I t a (fun i => (q (π i)).1) = fieldComponent S H η I t a (fun i => (q i).1)
  simp_rw [←hx]
  apply congrArg (fun v : Phys => (I t+v) a)
  exact (twoHole_electronField_eq_sum S hH η (x ∘ π) t).trans
    ((Equiv.sum_comp π (fun i => twoHoleElectronKernel S H η (t-x i))).trans (twoHole_electronField_eq_sum S hH η x t).symm)

/-- TI's vector operator-norm estimate bounds all actual derivatives of each signed
Cartesian field component on the spectator torus, with an absolute dimensional factor. -/
theorem fieldComponent_first_sq_le {H : Cell → ℝ} (hH : IsPeriodicGreen S H) (η : NeutralSmear) (I : Phys → Phys)
    (t : Phys) (a : Fin 3) (q : SectorConfig n) (x : Fin n → Phys)
    (hx : ∀ k, greenProjection S (x k)=(q k).1) :
    (∑ i, ∑ j, ((first (fieldComponent_smooth hH η I t a)).d i j q)^2) ≤
      3*∑ i, ‖fderiv ℝ (fun y => twoHoleFrozenField S H η I (Function.update x i y) t) (x i)‖^2 := by
  apply (first_sq_le (fieldComponent_smooth hH η I t a) q x hx).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  let F := fun y => twoHoleFrozenField S H η I (Function.update x i y) t
  let P : Phys →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) a
  have hf : ContDiff ℝ ∞ F := (vectorSmooth hH η I t).comp (contDiff_update (𝕜:=ℝ) ∞ x i)
  change ‖fderiv ℝ (P ∘ F) (x i)‖^2 ≤ _
  rw [fderiv_comp _ P.differentiableAt (hf.differentiable (by simp) _),P.fderiv]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  exact (PiLp.norm_apply_le ((fderiv ℝ F (x i)) v) a).trans ((fderiv ℝ F (x i)).le_opNorm v)

theorem countSmooth (S : Lattice) (l : ℕ) (c R : Cell) (n : ℕ) :
    ContDiff ℝ 1 (lift S (twoHoleCountMajorant (n:=n) l c R)) :=
  (twoHoleCountMajorant_smooth S l c R n).of_le (by simp)

/-- The count symbol uses the physical majorant itself in the native sector gate. -/
theorem count_first_sq_le (Λ : Lattice) (l : ℕ) (hl : 1≤l) (c R : Cell) (q : SectorConfig n) :
    (∑ i, ∑ j, ((first (countSmooth (Λ.supercell l hl) l c R n)).d i j q)^2) ≤
      (3*(2*(3*Real.pi*‖toCoordCLM Λ‖)^2))*twoHoleCountMajorant l c R (fun i => (q i).1) := by
  let S := Λ.supercell l hl
  choose x hx using fun i => (greenProjection_openQuotient S).surjective (q i).1
  have g := twoHoleCountMajorant_gradient Λ l hl c R x
  have cap := (first_sq_le (countSmooth S l c R n) q x hx).trans (mul_le_mul_of_nonneg_left g (by norm_num))
  change _ ≤ 3*(_*twoHoleCountMajorant l c R (fun i => greenProjection S (x i))) at cap
  simpa only [hx,mul_assoc] using cap

/-- One threshold and one coefficient bound all Cartesian gate derivatives of the
two actual field symbols and of the common count, simultaneously over configurations,
observation points, spin assignments, cell sizes and all periodic Green representatives. -/
theorem physical_gradients (Λ : Lattice) (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile)
    (r₁ r₂ : ℝ) : ∃ D ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1≤l) {H : Cell → ℝ}
    (hH : IsPeriodicGreen (Λ.supercell l hl) H) (c R : Phys) {O V : Set Phys},
    IsCompact O → IsCompact V → O ⊆ closedBall c r₁ → V ⊆ closedBall R r₂ →
    ∀ {I J : Phys → Phys}, ContDiffOn ℝ 1 I O → ContDiffOn ℝ 1 J V →
    ∀ {n : ℕ} (q : SectorConfig n),
    let S := Λ.supercell l hl
    let count := twoHoleCountMajorant l (greenProjection S c) (greenProjection S R) (fun i => (q i).1)
    (∀ t ∈ O, ∀ k : Fin 3, (∑ i, ∑ j, ((first (fieldComponent_smooth hH η I t k)).d i j q)^2) ≤ D*count) ∧
    (∀ t ∈ V, ∀ k : Fin 3, (∑ i, ∑ j, ((first (fieldComponent_smooth hH η J t k)).d i j q)^2) ≤ D*count) ∧
    ((∑ i, ∑ j, ((first (countSmooth S l (greenProjection S c) (greenProjection S R) n)).d i j q)^2) ≤ D*count) := by
  obtain ⟨C,hC,L,h⟩ := twoHole_physical_field_gradients Λ η hη r₁ r₂
  let B := 3*(2*(3*Real.pi*‖toCoordCLM Λ‖)^2)
  refine ⟨max (3*C) B,(show 0≤3*C by positivity).trans (le_max_left ..),L,?_⟩
  intro l hlL hl H hH c R O V co cv io iv I J hI hJ n q S count
  choose x hx using fun i => (greenProjection_openQuotient S).surjective (q i).1
  obtain ⟨h₁,h₂,_⟩ := h l hlL hl hH c R co cv io iv hI hJ x
  have countEq : twoHoleCountMajorant l (greenProjection S c) (greenProjection S R) (fun i => greenProjection S (x i)) = count :=
    congrArg (twoHoleCountMajorant l (greenProjection S c) (greenProjection S R)) (funext hx)
  have pos : 0 ≤ count := zero_le_one.trans (one_le_twoHoleCountMajorant ..)
  have grow := mul_le_mul_of_nonneg_right (le_max_left (3*C) B) pos
  have chart (A : Phys → Phys) (t : Phys) (k : Fin 3)
      (v : (∑ i, ‖fderiv ℝ (fun y => twoHoleFrozenField S H η A (Function.update x i y) t) (x i)‖^2) ≤ C*count) :=
    ((fieldComponent_first_sq_le hH η A t k q x hx).trans (mul_le_mul_of_nonneg_left v (by norm_num))).trans
      (by simpa only [mul_assoc] using grow)
  refine ⟨fun t ht k => chart I t k ?_,fun t ht k => chart J t k ?_,?_⟩
  · exact (h₁ t ht).trans_eq (congrArg (C*·) countEq)
  · exact (h₂ t ht).trans_eq (congrArg (C*·) countEq)
  · exact (count_first_sq_le Λ l hl _ _ q).trans (mul_le_mul_of_nonneg_right (le_max_right ..) pos)

end SpectatorSymbol
end ThermalCrystals.Ground
