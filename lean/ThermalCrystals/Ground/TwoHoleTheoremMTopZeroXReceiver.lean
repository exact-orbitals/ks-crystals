import ThermalCrystals.Ground.LiftGraphCut
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXPhysical
import ThermalCrystals.Ground.LiftTransverseMask
import ThermalCrystals.Ground.PhysicalVaryingTagCut

/-! # The localized receiver equation on the X energy graph -/

/-! Linear transport for receiver tests, independent of all physical carriers. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {m : ℕ} {X S Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Probing a pointwise linear row equality does not choose or unfold a carrier. -/
theorem receiver_probe_linear_row (A : X →L[ℝ] Y) (B : S →L[ℝ] Y) (C : X →L[ℝ] Y)
    (u : Column m X) (s : Column m S) (w : Column m X)
    {φ : Space m → ℝ} (b : MemLp φ 2 volume)
    (row : ∀ᵐ y ∂(volume : Measure (Space m)), A (u y) = B (s y) + C (w y)) :
    A (probe b u) = B (probe b s) + C (probe b w) := by
  let U : Column m Y := A.compLpL 2 volume u
  let V : Column m Y := B.compLpL 2 volume s
  let W : Column m Y := C.compLpL 2 volume w
  have eq : U = V + W := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL u, B.coeFn_compLpL s, C.coeFn_compLpL w,
      Lp.coeFn_add V W, row] with y eu ev ew eadd h
    change U y = A (u y) at eu
    change V y = B (s y) at ev
    change W y = C (w y) at ew
    exact eu.trans (h.trans ((congrArg₂ (fun x z : Y => x + z) ev.symm ew.symm).trans eadd.symm))
  exact (probe_fiber A b u).symm.trans ((congrArg (probe b) eq).trans
    ((map_add (probe b) V W).trans
      (congrArg₂ (fun x z : Y => x + z) (probe_fiber B b s) (probe_fiber C b w))))

variable {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]

/-- Algebra of one coefficient row, with no graph projection instances. -/
theorem receiver_cut_scalar_row (P : X →L[ℝ] V) (T : V →L[ℝ] V)
    (D : V →L[ℝ] V) (c : X →L[ℝ] X) (L : X →L[ℝ] X)
    {x v : X}
    {j : ℝ}
    (row : inner ℝ (L (c x)) v = inner ℝ (D (P (c x))) (P v) + j)
    (cut : P (c x) = T (P x)) (comm : D (T (P x)) = T (D (P x))) :
    inner ℝ (L (c x)) v = inner ℝ (T (D (P x))) (P v) + j :=
  row.trans (congrArg (fun z => inner ℝ z (P v) + j) ((congrArg D cut).trans comm))

end ThermalCrystals.Ground.LiftRegularity
end

noncomputable section
open MeasureTheory Set ContinuousLinearMap Filter
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

variable {n m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private abbrev receiverGraphInner (I : F →L[ℝ] H) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)

attribute [local instance] receiverGraphInner

/-- The spectator part of the effective field is the integrated action
on the solution, while the X kinetic part uses the integrated solution
itself. Both use the same fixed spatial cutoff. -/
theorem topZero_x_field_probe (I : F →L[ℝ] H) (inj : Function.Injective I)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (χ : Cutoff n) (U : Column m (energyGraph n I))
    {φ : Space m → ℝ} (b : MemLp φ 2 volume) (θ : energyGraph n I) :
    let P := energyTransverse (n := n) I
    let M := receiverSeedXField P B
    let C := tagCutEnergyMap I inj χ
    inner ℝ (probe b (secondTagFormAction M (C.compLpL 2 volume U))) θ =
      inner ℝ (cutColumn χ (probe b (topZero_x_form_action I B U))) (P θ) +
      (1 / 2 : ℝ) * ∑ i, inner ℝ (energyGradient I i (cutEnergy I χ (probe b U)))
        (energyGradient I i θ) := by
  intro P M C
  let D : Column m (Column n F) := topZero_x_form_action I B U
  let q : Column m (energyGraph n I) := secondTagFormAction M (C.compLpL 2 volume U)
  let a : energyGraph n I →L[ℝ] ℝ := innerSLFlip ℝ θ
  let s : Column n F →L[ℝ] ℝ := innerSLFlip ℝ (P θ)
  let S : Column n F →L[ℝ] ℝ := s.comp (tagCutMap χ)
  let T : energyGraph n I →L[ℝ] ℝ := (1 / 2 : ℝ) •
    ∑ i, (innerSLFlip ℝ (energyGradient I i θ)).comp ((energyGradient I i).comp C)
  have tr (v : energyGraph n I) : T v = (1 / 2 : ℝ) * ∑ i,
      inner ℝ (energyGradient I i (cutEnergy I χ v)) (energyGradient I i θ) := by
    simp only [T,C,smul_apply,sum_apply,comp_apply,tagCutEnergyMap_apply,
      innerSLFlip_apply_apply,smul_eq_mul]
  have sr (v : Column n F) : S v = inner ℝ (cutColumn χ v) (P θ) := by
    simp only [S,s,comp_apply,tagCutMap_apply,innerSLFlip_apply_apply] <;> rfl
  have point : ∀ᵐ y ∂(volume : Measure (Space m)), a (q y) = S (D y) + T (U y) := by
    filter_upwards [secondTagFormAction_ae M (C.compLpL 2 volume U), C.coeFn_compLpL U,
      receiver_seed_x_field_pair (m := n) (n := m) I B, topZero_x_form_action_ae I B U]
      with y eq ec ep ed
    change q y = M y ((C.compLpL 2 volume U) y) at eq
    have vq : q y = M y (C (U y)) := eq.trans (congrArg (M y) ec)
    have ve : (B y).compLpL 2 volume (P (U y)) = D y := ed.symm
    have cv : P (C (U y)) = cutColumn χ (P (U y)) := cutEnergy_transverse I χ (U y)
    let j : ℝ := (1 / 2 : ℝ) * ∑ i, inner ℝ (energyGradient I i (C (U y)))
      (energyGradient I i θ)
    have native : inner ℝ (M y (C (U y))) θ =
        inner ℝ ((B y).compLpL 2 volume (P (C (U y)))) (P θ) + j := ep (C (U y)) θ
    have b : inner ℝ (M y (C (U y))) θ =
        inner ℝ (cutColumn χ ((B y).compLpL 2 volume (P (U y)))) (P θ) + j :=
      receiver_cut_scalar_row P (tagCutMap χ) ((B y).compLpL 2 volume) C (M y) native
        cv (cutColumn_compLp (B y) χ (P (U y)))
    have jt : j = T (U y) := by
      simpa only [j, C, tagCutEnergyMap_apply] using (tr (U y)).symm
    have p₀ := congrArg a vq
    have p₁ : a (M y (C (U y))) = inner ℝ (M y (C (U y))) θ := rfl
    have bx : inner ℝ (cutColumn χ ((B y).compLpL 2 volume (P (U y)))) (P θ) = S (D y) :=
      (congrArg (fun v : Column n F => inner ℝ (cutColumn χ v) (P θ)) ve).trans (sr (D y)).symm
    exact p₀.trans (p₁.trans (b.trans (congrArg₂ (fun x z : ℝ => x + z) bx jt)))
  have value : a (probe b q) = S (probe b D) + T (probe b U) :=
    receiver_probe_linear_row a S T q D U b point
  have left : a (probe b q) = inner ℝ (probe b q) θ := rfl
  exact left.symm.trans (value.trans
    (congrArg₂ (fun x z : ℝ => x + z) (sr (probe b D)) (tr (probe b U))))

private theorem receiver_probe_cut (χ : Cutoff n)
    {φ : Space m → ℝ} (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (dy : Fin m → Column m (Column n H)) (v : Column n H) :
    inner ℝ (cutColumn χ (topZero_receiver_contraction hφ cφ dy)) v =
      (1 / 2 : ℝ) * ∑ j, inner ℝ (∫ y, twoHoleTheoremM_part j φ y •
        ((tagCutMap χ).compLpL 2 volume (dy j)) y) v := by
  rw [← tagCutMap_apply]
  simp only [topZero_receiver_contraction, map_smul, map_sum, real_inner_smul_left, sum_inner]
  refine congrArg (fun z : ℝ => (1 / 2 : ℝ) * z) (Finset.sum_congr rfl ?_)
  intro j _
  have hd : MemLp (twoHoleTheoremM_part j φ) 2 volume :=
    (twoHoleTheoremM_part_smooth j hφ).continuous.memLp_of_hasCompactSupport (cφ.fderiv_apply ℝ _)
  exact congrArg (fun z => inner ℝ z v)
    ((probe_fiber (tagCutMap χ) hd (dy j)).symm.trans (probe_apply hd _))

private theorem receiver_rhs_probe (I : F →L[ℝ] H) (χ : Cutoff n)
    (K : H →L[ℝ] H) (U : Column m (energyGraph n I)) (G : Column m (Column n H))
    {φ : Space m → ℝ} (b : MemLp φ 2 volume) :
    let cut : Column n H →L[ℝ] Column n H := tagCutMap χ
    let err : energyGraph n I →L[ℝ] Column n H :=
      (K.compLpL 2 (volume : Measure (Space n))).comp (topZeroChartErrorMap I χ)
    (∫ y, φ y • (cut.compLpL 2 volume G - err.compLpL 2 volume U :
      Column m (Column n H)) y) =
      cutColumn χ (probe b G) - K.compLpL 2 volume (chartError I χ (probe b U)) := by
  intro cut err
  let V : Column m (Column n H) := cut.compLpL 2 volume G - err.compLpL 2 volume U
  have e0 : probe b V = probe b (cut.compLpL 2 volume G) -
      probe b (err.compLpL 2 volume U) :=
    map_sub (probe b) (cut.compLpL 2 volume G) (err.compLpL 2 volume U)
  have e1 : probe b (cut.compLpL 2 volume G) = cut (probe b G) := probe_fiber cut b G
  have e2 : probe b (err.compLpL 2 volume U) = err (probe b U) := probe_fiber err b U
  have e3 : cut (probe b G) - err (probe b U) =
      cutColumn χ (probe b G) - K.compLpL 2 volume (chartError I χ (probe b U)) :=
    congrArg₂ (fun x y : Column n H => x - y) (tagCutMap_apply χ _) 
      (congrArg (K.compLpL 2 (volume : Measure (Space n))) (topZeroChartErrorMap_apply I χ _))
  exact (probe_apply b V).symm.trans (e0.trans
    ((congrArg₂ (fun x y : Column n H => x - y) e1 e2).trans e3))

/-- A single X localization supplies the receiver tensor on arbitrary
graph directions. The right side is the cutoff ordinary source minus
one application of the ambient gate to the chart error. -/
theorem topZero_receiver_tensor_of_x_contract
    (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A = K.comp I)
    (sym : K.toLinearMap.IsSymmetric) (Ω : Set (Space n)) (hΩ : IsOpen Ω)
    (χ : Cutoff n) (sub : tsupport (⇑χ) ⊆ Ω)
    (V : Set (Space m)) (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (W : energyGraph m (energyValue (n := n) I)) (G : Column m (Column n H)) :
    let J : energyGraph n I →L[ℝ] Column n H := energyValue (n := n) I
    let M := receiverSeedXField (energyTransverse (n := n) I) B
    let U : Column m (energyGraph n I) := energyTransverse (n := m) J W
    let dy : Fin m → Column m (Column n H) := fun j => energyGradient (n := m) J j W
    let C := tagCutEnergyMap I inj χ
    let cut := tagCutMap (H := H) χ
    let cmp : J.comp C = cut.comp J := ContinuousLinearMap.ext (fun w => cutEnergy_value I χ w)
    let err := (K.compLpL 2 (volume : Measure (Space n))).comp (topZeroChartErrorMap I χ)
    (∀ (φ : Space m → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ V →
      let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
      TopZeroXContract I A Ω (probe b U) (probe b (topZero_x_form_action I B U))
        (topZero_receiver_contraction hs hc dy) (probe b G)) →
    ReceiverTopOnceTensor J M (energyMaskMap I inj A K compat) V
      (transverseMask J C cut cmp W) (cut.compLpL 2 volume G - err.compLpL 2 volume U) := by
  intro J M U dy C cut cmp err law
  unfold ReceiverTopOnceTensor
  intro φ hs hc inside t θ
  let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  let w : energyGraph n I := probe b U
  let D : Column n F := probe b (topZero_x_form_action I B U)
  let Z : Column n H := topZero_receiver_contraction hs hc dy
  let P : Column n H := probe b G
  let gate := transverseMask (n := n) I A K compat
  have eqlaw : TopZeroXContract I A Ω w D Z P := law φ hs hc inside
  have h := topZero_x_contract_cut I inj A K compat sym Ω hΩ w D Z P eqlaw χ sub t
  let CW := transverseMask J C cut cmp W
  have tr : energyTransverse J CW = C.compLpL 2 volume U :=
    transverseMask_transverse J C cut cmp W
  have gy (j : Fin m) : energyGradient J j CW = cut.compLpL 2 volume (dy j) :=
    transverseMask_gradient J C cut cmp W j
  have tθ : θ = gate (gate t) := rfl
  have t₁ : J (energyMaskMap I inj A K compat t) = energyValue I (gate t) := rfl
  have rhs := receiver_rhs_probe I χ K U G b
  change (∫ y, φ y • (cut.compLpL 2 volume G - err.compLpL 2 volume U :
      Column m (Column n H)) y) = cutColumn χ P -
      K.compLpL 2 volume (chartError I χ w) at rhs
  let Qφ (q : Column m (energyGraph n I)) : ℝ :=
    inner ℝ (∫ y, φ y • q y) θ
  let Fφ := secondTagFormAction M (C.compLpL 2 volume U)
  have fRead : Qφ (secondTagFormAction M (energyTransverse J CW)) = Qφ Fφ :=
    congrArg Qφ (congrArg (secondTagFormAction M) tr)
  let fx : ℝ := inner ℝ (cutColumn χ D) (energyTransverse I θ)
  let kx : ℝ := (1 / 2 : ℝ) * ∑ i, inner ℝ
    (energyGradient I i (cutEnergy I χ w)) (energyGradient I i θ)
  have fProbe : Qφ Fφ = inner ℝ (probe b Fφ) θ :=
    congrArg (fun v : energyGraph n I => inner ℝ v θ) (probe_apply b Fφ).symm
  have fModel : inner ℝ (probe b Fφ) θ = fx + kx :=
    topZero_x_field_probe I inj B χ U b θ
  let Yφ (j : Fin m) (q : Column m (Column n H)) : ℝ :=
    inner ℝ (∫ y, twoHoleTheoremM_part j φ y • q y) (J θ)
  let yy : ℝ := (1 / 2 : ℝ) * ∑ j, Yφ j (energyGradient J j CW)
  let yz : ℝ := inner ℝ (cutColumn χ Z) (J θ)
  have yRead : yy = (1 / 2 : ℝ) * ∑ j, Yφ j (cut.compLpL 2 volume (dy j)) :=
    congrArg (fun s : ℝ => (1 / 2 : ℝ) * s)
      (Finset.sum_congr rfl (fun j _ => congrArg (Yφ j) (gy j)))
  have yModel : (1 / 2 : ℝ) * (∑ j, Yφ j (cut.compLpL 2 volume (dy j))) = yz :=
    (receiver_probe_cut χ hs hc dy (J θ)).symm
  let source : Column n H := cutColumn χ P - K.compLpL 2 volume (chartError I χ w)
  let box := cut.compLpL 2 volume G - err.compLpL 2 volume U
  let v := J (energyMaskMap I inj A K compat t)
  let tval := energyValue I (gate t)
  have rRead : inner ℝ (∫ y, φ y • box y) v = inner ℝ source tval :=
    congrArg₂ (fun a b : Column n H => inner ℝ a b) rhs t₁
  have hScalar : fx + kx + yz = inner ℝ source tval := by
    have h' :
        inner ℝ (cutColumn χ D) (energyTransverse I (gate (gate t))) +
          (1 / 2 : ℝ) * (∑ i, inner ℝ (energyGradient I i (cutEnergy I χ w))
            (energyGradient I i (gate (gate t)))) +
          inner ℝ (cutColumn χ Z) (energyValue I (gate (gate t))) =
        inner ℝ source tval := h
    exact h'
  have lRead :
      Qφ (secondTagFormAction M (energyTransverse J CW)) + yy = fx + kx + yz :=
    congrArg₂ (fun a b : ℝ => a + b) (fRead.trans (fProbe.trans fModel)) (yRead.trans yModel)
  exact lRead.trans (hScalar.trans rRead.symm)

end ThermalCrystals.Ground.LiftRegularity
