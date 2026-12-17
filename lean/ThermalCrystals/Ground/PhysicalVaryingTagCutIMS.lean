import ThermalCrystals.Ground.PhysicalVaryingTagCut

/-! # The spatial and spectator IMS losses on the varying transverse fibre -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open GroundCell
variable {m : ℕ} {F H V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
local notation "ν" => (volume : Measure (Space m))

/-- Spatial cutoff times a fixed fibre map, on the actual L² columns. -/
def tagMaskedColumn (χ : Cutoff m) (K : H →L[ℝ] V) : Column m H →L[ℝ] Column m V :=
  (tagCutMap χ).comp (K.compLpL 2 volume)

omit [CompleteSpace H] in
theorem tagMaskedColumn_ae (χ : Cutoff m) (K : H →L[ℝ] V) (u : Column m H) :
    ⇑(tagMaskedColumn χ K u) =ᵐ[volume] fun y => χ y • K (u y) := by
  refine (cutColumn_ae χ (K.compLpL 2 volume u)).trans ?_
  filter_upwards [K.coeFn_compLpL u] with y h
  rw [h]

private theorem tagMaskedColumn_comm (χ η : Cutoff m) (K : H →L[ℝ] H) (u : Column m H) :
    tagMaskedColumn χ K (tagMaskedColumn η K u)=tagMaskedColumn η K (tagMaskedColumn χ K u) := by
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae χ K (tagMaskedColumn η K u),tagMaskedColumn_ae η K (tagMaskedColumn χ K u),
    tagMaskedColumn_ae χ K u,tagMaskedColumn_ae η K u] with y a b c e
  rw [a,b,c,e,map_smul,map_smul,smul_comm]

/-- The physical IMS error consists of the cutoff times the true spectator
error and three cutoff derivatives times the masked ambient value. -/
abbrev TagCutLossSpace (m : ℕ) (V H : Type*) [NormedAddCommGroup V] [NormedAddCommGroup H] :=
  WithLp 2 (Column m V × PiLp 2 (fun _ : Fin m => Column m H))

def tagCutLoss (χ : Cutoff m) (K : H →L[ℝ] H) (E : H →L[ℝ] V) : Column m H →L[ℝ] TagCutLossSpace m V H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((tagMaskedColumn χ E).prod (Real.sqrt (1/2) •
      ((PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j => tagMaskedColumn (cutDeriv j χ) K))))

theorem tagCutLoss_sq (χ : Cutoff m) (K : H →L[ℝ] H) (E : H →L[ℝ] V) (f : Column m H) :
    ‖tagCutLoss χ K E f‖^2 = ‖tagMaskedColumn χ E f‖^2+
      (1/2:ℝ)*∑ j, ‖tagMaskedColumn (cutDeriv j χ) K f‖^2 := by
  let g : PiLp 2 (fun _ : Fin m => Column m H) := WithLp.toLp 2 (fun j => tagMaskedColumn (cutDeriv j χ) K f)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖tagMaskedColumn χ E f‖^2+‖Real.sqrt (1/2) • g‖^2=_
  rw [norm_smul,mul_pow,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num),PiLp.norm_sq_eq_of_L2]

omit [CompleteSpace H] in
private theorem derivative_pair (M D : Column m H →L[ℝ] Column m H) (f g : Column m H)
    (sym : M.toLinearMap.IsSymmetric) (comm : D (M f)=M (D f)) :
    inner ℝ (D f+M g) (D f+M g)=inner ℝ g (D (M f)+M (D f+M g))+‖D f‖^2 := by
  simp only [comm,map_add,inner_add_left,inner_add_right,real_inner_self_eq_norm_sq]
  have mixed : inner ℝ (D f) (M g)=inner ℝ g (M (D f)) :=
    (real_inner_comm _ _).trans (sym _ _)
  have self := sym g (M g)
  change inner ℝ (M g) (M g)=inner ℝ g (M (M g)) at self
  rw [←self,real_inner_self_eq_norm_sq,mixed]
  rw [show inner ℝ (M g) (D f)=inner ℝ g (M (D f)) from sym _ _]
  ring

omit [CompleteSpace H] in
private theorem form_cut (I : F →L[ℝ] H) (χ : Cutoff m) (A : F →L[ℝ] F) (E : H →L[ℝ] V)
    (B : Lp (F →L[ℝ] F) ⊤ ν) (ims : ∀ᵐ y ∂ν, ∀ z : F,
      inner ℝ (B y (A z)) (A z) ≤ inner ℝ (B y z) (A (A z))+‖E (I z)‖^2) (u : Column m F) :
    let M := tagMaskedColumn χ A
    inner ℝ (secondTagFormAction B (M u)) (M u) ≤ inner ℝ (secondTagFormAction B u) (M (M u))+
      ‖tagMaskedColumn χ E (I.compLpL 2 volume u)‖^2 := by
  intro M
  let e := tagMaskedColumn χ E (I.compLpL 2 volume u)
  rw [←real_inner_self_eq_norm_sq (x:=e)]
  simp only [L2.inner_def]
  have i₀ := L2.integrable_inner (𝕜:=ℝ) (secondTagFormAction B (M u)) (M u)
  have i₁ := L2.integrable_inner (𝕜:=ℝ) (secondTagFormAction B u) (M (M u))
  have i₂ := L2.integrable_inner (𝕜:=ℝ) e e
  rw [←integral_add i₁ i₂]
  apply integral_mono_ae i₀ (i₁.add i₂)
  filter_upwards [ims,secondTagFormAction_ae B (M u), secondTagFormAction_ae B u,
    tagMaskedColumn_ae χ A u,tagMaskedColumn_ae χ A (M u),tagMaskedColumn_ae χ E (I.compLpL 2 volume u),
    I.coeFn_compLpL u] with y hy b₁ b₀ a₁ a₂ h v
  change M u y=_ at a₁
  change M (M u) y=_ at a₂
  change e y=_ at h
  simp only [Pi.add_apply,b₁,b₀,a₂,a₁,h,v,map_smul,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_left (hy (u y)) (sq_nonneg (χ y))]

private theorem pair_cut (I : F →L[ℝ] H) (χ : Cutoff m) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] V)
    (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric) (B : Lp (F →L[ℝ] F) ⊤ ν)
    (ims : ∀ᵐ y ∂ν, ∀ z : F, inner ℝ (B y (A z)) (A z) ≤ inner ℝ (B y z) (A (A z))+‖E (I z)‖^2)
    (f : energyGraph m I) :
    let R := fun z => cutEnergy I χ (transverseMask I A K compat z)
    secondTagVaryingPair I B (R f) (R f) ≤ secondTagVaryingPair I B f (R (R f))+
      ‖tagCutLoss χ K E (energyValue I f)‖^2 := by
  intro R
  let k := tagMaskedColumn χ K
  let a := tagMaskedColumn χ A
  let e := fun j => tagMaskedColumn (cutDeriv j χ) K
  have fr (z : energyGraph m I) : energyTransverse I (R z)=a (energyTransverse I z) :=
    (cutEnergy_transverse I χ _).trans (congrArg (cutColumn χ) (transverseMask_transverse I A K compat z))
  have kr (z : energyGraph m I) : energyValue I (R z)=k (energyValue I z) :=
    (cutEnergy_value I χ _).trans (congrArg (cutColumn χ) (transverseMask_value I A K compat z))
  have dr (z : energyGraph m I) (j : Fin m) : energyGradient I j (R z)=e j (energyValue I z)+k (energyGradient I j z) := by
    dsimp only [R]
    rw [cutEnergy_gradient,transverseMask_value,transverseMask_gradient]
    rfl
  have der (j : Fin m) : inner ℝ (energyGradient I j (R f)) (energyGradient I j (R f))=
      inner ℝ (energyGradient I j f) (energyGradient I j (R (R f)))+‖e j (energyValue I f)‖^2 := by
    simp only [dr,kr]
    apply derivative_pair _ _ _ _ (tagCut_mask_symmetric χ K sym)
    exact tagMaskedColumn_comm _ _ K _
  rw [tagCutLoss_sq]
  simp only [secondTagVaryingPair,fr,der,Finset.sum_add_distrib]
  have bound := form_cut I χ A E B ims (energyTransverse I f)
  change inner ℝ (secondTagFormAction B (a _)) (a _) ≤ inner ℝ (secondTagFormAction B _) (a (a _))+
    ‖tagMaskedColumn χ E (energyValue I f)‖^2 at bound
  change _ ≤ _+(‖tagMaskedColumn χ E (energyValue I f)‖^2+(1/2:ℝ)*∑ j,‖e j (energyValue I f)‖^2)
  let a₀ := inner ℝ (secondTagFormAction B (a (energyTransverse I f))) (a (energyTransverse I f))
  let a₁ := inner ℝ (secondTagFormAction B (energyTransverse I f)) (a (a (energyTransverse I f)))
  let t := ∑ j, inner ℝ (energyGradient I j f) (energyGradient I j (R (R f)))
  let c := ∑ j, ‖e j (energyValue I f)‖^2
  let h := ‖tagMaskedColumn χ E (energyValue I f)‖^2
  change a₀+(1/2:ℝ)*(t+c) ≤ (a₁+(1/2:ℝ)*t)+(h+(1/2:ℝ)*c)
  change a₀≤a₁+h at bound
  linarith only [bound]

private theorem transport_cut_ims {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : X → X → ℝ}
    (T : SecondTagFormDomain X q) (M : T.Carrier → T.Carrier) (R : X → X) (e : X → ℝ)
    (map : ∀ v, T.toGraph (M v)=R (T.toGraph v)) (bound : ∀ z, q (R z) (R z) ≤ q z (R (R z))+e z)
    (v : T.Carrier) : ‖M v‖^2 ≤ inner ℝ v (M (M v))+e (T.toGraph v) := by
  rw [←real_inner_self_eq_norm_sq (x:=M v),T.represents,T.represents,map (M v),map v]
  exact bound (T.toGraph v)

/-- The full varying form pays both physical losses without a derivative of
the y-dependent form and with the half from the transverse kinetic energy. -/
theorem varyingTagCut_ims (I : F →L[ℝ] H) (inj : Function.Injective I) (χ : Cutoff m)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] V) (compat : I.comp A=K.comp I)
    (sym : K.toLinearMap.IsSymmetric) (B : Lp (F →L[ℝ] F) ⊤ ν)
    (T : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B))
    (ims : ∀ᵐ y ∂ν, ∀ z : F,
      inner ℝ (B y (A z)) (A z) ≤ inner ℝ (B y z) (A (A z))+‖E (I z)‖^2) (v : T.Carrier) :
    let M := varyingTagCut I inj χ A K compat T
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    ‖M v‖^2 ≤ inner ℝ v (M (M v))+‖tagCutLoss χ K E (J v)‖^2 := by
  intro M J
  let R (z : energyGraph m I) := cutEnergy I χ (transverseMask I A K compat z)
  exact transport_cut_ims T M R (fun z => ‖tagCutLoss χ K E (energyValue I z)‖^2)
    (varyingTagCut_graph I inj χ A K compat T) (pair_cut I χ A K E compat sym B ims) v

end ThermalCrystals.Ground.LiftRegularity
