import ThermalCrystals.Ground.TwoHoleAmplitudeEwald
import ThermalCrystals.Ground.GenericMultiplierPhysicalSymbols
import ThermalCrystals.Ground.TwoHoleRadialMean
import ThermalCrystals.Ground.TwoHolePotentialIncrement

/-! # A smooth spectator representative of the physical one-tag Taylor coefficients -/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary SpectatorSymbol GateKinetic
open private singleton_smearPotential from ThermalCrystals.Ground.TwoHoleAmplitudeEwald
open private greenProjection_add greenProjection_zero greenProjection_openQuotient
  from ThermalCrystals.GreenLocalRepresentative

private theorem partialTaylor_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × Phys → ℝ} (hF : ContDiff ℝ ∞ F) (d : ℕ) (v : Fin d → Phys) :
    ContDiff ℝ ∞ (fun q : E => iteratedFDeriv ℝ d (fun x => F (q,x)) 0 v) := by
  let P : Phys →L[ℝ] E × Phys := ContinuousLinearMap.inr ℝ E Phys
  let D := fun q : E => iteratedFDeriv ℝ d F (q,0) (fun i => P (v i))
  have smooth : ContDiff ℝ ∞ D := (ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => P (v i))).contDiff.comp
    ((hF.iteratedFDeriv_right (m:=∞) (by simp)).comp (contDiff_id.prodMk contDiff_const))
  convert smooth using 1
  funext q
  let A := fun z : E × Phys => F ((q,0)+z)
  have eq : (fun x => F (q,x)) = A ∘ P := by funext x; simp [A,P]
  have asmooth : ContDiff ℝ ∞ A := hF.comp (contDiff_const.add contDiff_id)
  rw [eq,P.iteratedFDeriv_comp_right asmooth 0 (by simp : (d:ℕ∞ω)≤∞)]
  simp [D,A,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_comp_add_left]

section
variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1≤l)
local notation "S" => Λ.supercell l hl

/-- The electron and ionic potentials are smeared by the same profile. The own-site bare
convolution restores the finite regular part. Subtracting this potential at zero gives
the actual point-Coulomb increment throughout the clear chart. -/
def normingRegularTag (G : Cell → ℝ) (η : NeutralSmear) (X : Cell) {n : ℕ}
    (q : Fin n → Cell) (x : Phys) : ℝ :=
  let P := smearPotential S G η.profile
  twoHoleTaggedPotential M l hl P (fun i => (q i,0)) (X+greenProjection S x) +
    twoHoleSiteCharge M l hl X*(greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] η.profile) x

/-- The anisotropic Taylor coefficient has its ordinary factorial normalization. -/
def normingTaylorSymbol (G : Cell → ℝ) (η : NeutralSmear) (X : Cell) (d : ℕ)
    (v : Fin d → Phys) {n : ℕ} (q : Fin n → Cell) : ℝ :=
  iteratedFDeriv ℝ d (normingRegularTag M l hl G η X q) 0 v / d.factorial

private theorem smear_lift_smooth {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear) :
    ContDiff ℝ ∞ ((Λ.supercell l hl).lift (smearPotential S G η.profile)) := by
  have eq : (Λ.supercell l hl).lift (smearPotential S G η.profile) = smearChart S G η [(1,0)] 0 := by
    funext z
    change smearPotential _ G η.profile (greenProjection _ z) = smearedPotential _ G η [(1,0)] (toCell (0+toCoord _ z))
    rw [zero_add,singleton_smearPotential]
    rfl
  rw [eq]
  exact smearChart_contDiff S hG η _ _

theorem normingTaylorSymbol_smooth {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (d : ℕ) (v : Fin d → Phys) (n : ℕ) :
    ContDiff ℝ 1 (lift S (normingTaylorSymbol M l hl G η (greenProjection S c) d v (n:=n))) := by
  let X := greenProjection S c
  let F := fun p : (Fin n → Phys) × Phys =>
    normingRegularTag M l hl G η X (fun i => greenProjection S (p.1 i)) p.2
  have sm := smear_lift_smooth l hl hG η
  have hF : ContDiff ℝ ∞ F := by
    let := M.fintypeSite
    have electron (i : Fin n) : ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys =>
        smearPotential S G η.profile (greenProjection S (p.1 i)-(X+greenProjection S p.2))) := by
      have E (p : (Fin n → Phys) × Phys) : greenProjection S (p.1 i)-(X+greenProjection S p.2) =
          greenProjection S (p.1 i-(c+p.2)) := by rw [greenProjection_sub,greenProjection_add]
      simp_rw [E]
      exact sm.comp (((contDiff_apply ℝ _ i).comp contDiff_fst).sub (contDiff_const.add contDiff_snd))
    have ion (j : Fin 3 → Fin l) (t : M.Site) : ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys =>
        M.charge t*smearPotential S G η.profile ((X+greenProjection S p.2)-nucleusCell M l hl j t)) := by
      obtain ⟨z,hz⟩ := (greenProjection_openQuotient S).surjective (nucleusCell M l hl j t)
      have E (p : (Fin n → Phys) × Phys) : (X+greenProjection S p.2)-nucleusCell M l hl j t =
          greenProjection S ((c+p.2)-z) := by rw [greenProjection_sub,greenProjection_add,hz]
      simp_rw [E]
      exact contDiff_const.mul (sm.comp ((contDiff_const.add contDiff_snd).sub contDiff_const))
    exact ((ContDiff.sum fun i _ => electron i).sub (ContDiff.sum fun j _ => ContDiff.sum fun t _ => ion j t)).add
      (contDiff_const.mul ((bare_smear_smooth hη).comp contDiff_snd))
  exact ((partialTaylor_smooth hF d v).div_const _).of_le (by simp)

/-- Permuting the remaining spectators leaves every signed coefficient unchanged. -/
theorem normingTaylorSymbol_perm (G : Cell → ℝ) (η : NeutralSmear) (X : Cell) (d : ℕ)
    (v : Fin d → Phys) {n : ℕ} (π : Equiv.Perm (Fin n)) (q : Fin n → Cell) :
    normingTaylorSymbol M l hl G η X d v (q ∘ π)=normingTaylorSymbol M l hl G η X d v q := by
  have eq : normingRegularTag M l hl G η X (q ∘ π)=normingRegularTag M l hl G η X q := by
    funext x
    simp only [normingRegularTag,twoHoleTaggedPotential,Function.comp_apply]
    rw [Equiv.sum_comp π (fun i => smearPotential S G η.profile (q i-(X+greenProjection S x)))]
  simp only [normingTaylorSymbol,eq]

/-- The single regular potential is smooth in the physical observation coordinate
also away from the clear region used to identify it with the point potential. -/
theorem normingRegularTag_smooth {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (X : Cell) {n : ℕ} (q : SectorConfig n) :
    ContDiff ℝ ∞ (normingRegularTag M l hl G η X (fun i => (q i).1)) := by
  let := M.fintypeSite
  obtain ⟨c, hc⟩ := (greenProjection_openQuotient S).surjective X
  choose z hz using fun i => (greenProjection_openQuotient S).surjective (q i).1
  have es (i : Fin n) : ContDiff ℝ ∞ (fun x => smearPotential S G η.profile ((q i).1-(X+greenProjection S x))) := by
    have eq (x : Phys) : (q i).1-(X+greenProjection S x) = greenProjection S (z i-(c+x)) := by
      rw [greenProjection_sub,greenProjection_add,hc,hz]
    simp_rw [eq]
    exact (smear_lift_smooth l hl hG η).comp (contDiff_const.sub (contDiff_const.add contDiff_id))
  have ns (j : Fin 3 → Fin l) (t : M.Site) : ContDiff ℝ ∞ (fun x => M.charge t*
      smearPotential S G η.profile ((X+greenProjection S x)-nucleusCell M l hl j t)) := by
    obtain ⟨y,hy⟩ := (greenProjection_openQuotient S).surjective (nucleusCell M l hl j t)
    have eq (x : Phys) : (X+greenProjection S x)-nucleusCell M l hl j t = greenProjection S ((c+x)-y) := by
      rw [greenProjection_sub,greenProjection_add,hc,hy]
    simp_rw [eq]
    exact contDiff_const.mul ((smear_lift_smooth l hl hG η).comp ((contDiff_const.add contDiff_id).sub contDiff_const))
  exact ((ContDiff.sum fun i _ => es i).sub (ContDiff.sum fun j _ => ContDiff.sum fun t _ => ns j t)).add
    (contDiff_const.mul (bare_smear_smooth hη))

/-- On a strict physical collar the complete regularized Taylor tensor equals the
point-Coulomb coefficient, including the nuclear pole correction. -/
theorem normingTaylorSymbol_eq_point {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (g : GreenLocalRepresentative S G) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {n : ℕ} (hN : M.q*l^3=n+2) (X : Cell) (q : SectorConfig n)
    (hρ : ρ<greenInjectivityRadius S)
    (he : ∀ᶠ x : Phys in 𝓝 0, ∀ i, TorusDistGe S ρ ((q i).1-(X+greenProjection S x)))
    (hn : ∀ᶠ x : Phys in 𝓝 0, ∀ j t, nucleusCell M l hl j t ≠ X →
      TorusDistGe S ρ ((X+greenProjection S x)-nucleusCell M l hl j t))
    {d : ℕ} (hd : 0<d) (v : Fin d → Phys) :
    normingTaylorSymbol M l hl G η X d v (fun i => (q i).1) =
      iteratedFDeriv ℝ d (fun x => twoHoleOneTagIncrement M l hl g X x q) 0 v / d.factorial := by
  let := M.fintypeSite
  let P := normingRegularTag M l hl G η X (fun i => (q i).1)
  let W := twoHoleTaggedPotential M l hl g.value q
  let Z := twoHoleSiteCharge M l hl X
  let c := W X + Z*twoHolePoleCorrection g 0-2*(pointShortMass η.profile/(S).vol)
  have funEq : (fun x => twoHoleOneTagIncrement M l hl g X x q) =ᶠ[𝓝 0] fun x => P x-c := by
    filter_upwards [he,hn,isOpen_ball.mem_nhds (mem_ball_self (hη.radius_pos.trans hρ))] with x e nu hx
    have id := exact_tag_increment M l hl hG g hη hρ X x hx q e nu
    have two : ((n : ℝ) - ((M.q*l^3 : ℕ) : ℝ)) = -2 := by rw [hN]; push_cast; ring
    dsimp only at id
    rw [two, neg_mul, ← sub_eq_add_neg] at id
    simp only [twoHoleSmearTagIncrement,Finset.sum_sub_distrib,mul_sub] at id
    dsimp only [twoHoleOneTagIncrement,P,normingRegularTag,W,c,Z,twoHoleTaggedPotential]
    linarith only [id]
  have smooth : ContDiff ℝ ∞ P := normingRegularTag_smooth M l hl hG η hη X q
  change iteratedFDeriv ℝ d P 0 v / _=_
  rw [(funEq.iteratedFDeriv ℝ d).eq_of_nhds, fun_iteratedFDeriv_sub_apply (smooth.contDiffAt.of_le (by simp)) contDiffAt_const,
    iteratedFDeriv_const_of_ne hd.ne']
  simp

end
end ThermalCrystals.Ground
