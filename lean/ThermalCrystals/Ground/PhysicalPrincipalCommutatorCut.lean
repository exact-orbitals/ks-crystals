import ThermalCrystals.Ground.PhysicalPrincipalGround
import ThermalCrystals.Ground.PhysicalPrincipalProjectedRows
import ThermalCrystals.Ground.LiftInteriorSquaredMask
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS
import ThermalCrystals.Ground.GenericAngularSpectatorSourceSupport
import ThermalCrystals.Ground.GenericAngularGaugedPlateau

/-! # Removal of the physical spectator commutator on the inner two-hole mask -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain PhysicalBoundary
local notation "ν" => (volume : Measure Phys)
open private expCut_mem from ThermalCrystals.Ground.PhysicalLiftedCuspGraph
attribute [local instance] InnerProductSpace.complexToReal
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace GroundCell

/-- The narrower spectator mask vanishes everywhere the wider mask varies. -/
theorem twoColumn_commutator_inner_mask {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
    (Γ : GroundCell M l hl) (hn : 2≤M.q*l^3) {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {hN : M.q*l^3=M.q*l^3-2+2}
    {Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (hδ : 0<δ) (cut : FieldTagCutoffs (Λ.supercell l hl)) (U : Lp Q.Carrier 2 (volume : Measure (Phys×Phys))) (z : Phys×Phys) :
    let S := Λ.supercell l hl
    let n := M.q*l^3-2
    let X := greenProjection S c
    let Y := greenProjection S R
    twoHoleSmoothMask S n X Y (2*δ) ((Γ.physicalFrozenModeData hn F G cut U).commutator z)=0 := by
  intro S n X Y
  change twoHoleSmoothMask S n X Y (2*δ) (_ • spectatorCommutator _ _) = 0
  rw [ContinuousLinearMap.map_smul_of_tower]
  have h := spectatorCommutator_annihilated (twoHoleSmoothDerivatives S n X Y δ)
    (twoHoleSmoothFirstDerivatives S n X Y (2*δ)) (smoothMask_inner_plateau n X Y hδ)
    (Γ.twoColumnSpectatorJet hn (X+greenProjection S z.1,Y+greenProjection S z.2))
  rw [twoHoleColumnMult_smoothRep] at h
  rw [h,smul_zero]
end GroundCell

section
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The two nested L² representatives inherit a pointwise mask annihilation. -/
theorem nested_commutator_tag_cut (χ : Cutoff 3) (K : E →L[ℝ] E)
    (u : Column 3 (Column 3 E)) {f : Phys×Phys → E} (rep : NestedRep u f)
    (zero : ∀ z, K (f z)=0) : (tagMaskedColumn χ K).compLpL 2 ν u=0 := by
  apply Lp.ext
  filter_upwards [(tagMaskedColumn χ K).coeFn_compLpL u,rep,Lp.coeFn_zero (Column 3 E) 2 ν] with x row h zz
  rw [row,zz,Pi.zero_apply]
  apply Lp.ext
  filter_upwards [tagMaskedColumn_ae χ K (u x),h,Lp.coeFn_zero E 2 ν] with y row h zz
  rw [row,zz,h,zero,smul_zero,Pi.zero_apply]

/-- A bounded fibre mask that annihilates a field also annihilates each lifted harmonic. -/
theorem normalized_commutator_cut (L : F →L[ℝ] E) (d : ℕ) (t : Fin (2*d+1))
    (u : Column 3 F) (zero : L.compLpL 2 ν u=0) :
    ∀ᵐ x ∂volume, L (jetColumn (normalizedRealMode d t u) x)=0 := by
  let m : SphIdx := ⟨d,t⟩
  have zeroSphere := ae_sphere_of_ae (Lp.coeFn_zero E 2 ν)
  have rc : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), realModeCoefficient m (L.compLpL 2 ν u) r = 0 := by
    rw [zero]
    filter_upwards [zeroSphere] with r h
    apply integral_eq_zero_of_ae
    filter_upwards [h] with y eq
    simp only [eq,Pi.zero_apply,smul_zero]
  have A := ae_lifted_radius d rc
  have B := ae_lifted_radius d (realModeCoefficient_map L m u)
  have jet := jetColumn_ae (realMode_form_mass d t u).1
  filter_upwards [A,B,jet] with x z h j
  change jetColumn (normalizedRealMode d t u) x=normalizedRealMode d t u x at j
  rw [j]
  simp only [normalizedRealMode,map_smul]
  change _ • L (realModeCoefficient m u ‖x‖)=0
  rw [←h,z,smul_zero]

omit [CompleteSpace E] in
/-- The localized scalar cusp factor preserves the kernel of a fibre mask. -/
theorem gauged_commutator_cut {n : ℕ} (L : F →L[ℝ] E) (κ : ℝ) (χ : Cutoff n) (u : Column n F)
    (zero : ∀ᵐ x ∂volume, L (u x)=0) :
    L.compLpL 2 volume (cuspSourceColumn κ χ u)=0 := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (cuspSourceColumn κ χ u),(expCut_mem κ χ u).coeFn_toLp,
    cutColumn_ae χ u,zero,Lp.coeFn_zero E 2 (volume : Measure (Space n))] with x e f c z zz
  change cuspSourceColumn κ χ u x=_ at f
  rw [e,zz,f,c,map_smul,map_smul,z,smul_zero,smul_zero,Pi.zero_apply]
end


/-- A bounded transverse cutoff annihilates this gauged harmonic source in L². -/
def AnnihilatesGaugedMode {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : F →L[ℝ] E)
    (d : ℕ) (t : Fin (2*d+1)) (κ : ℝ) (χ : Cutoff (2*d+3)) (u : Column 3 F) : Prop :=
  L.compLpL 2 (volume : Measure (PartialWaveSpace d)) (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t u)))=0

namespace GroundCell

end GroundCell

section Equation
variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A spectator commutator killed by the physical mask drops out of the two-tag
weak equation tested on its square. Its Cartesian derivatives are never taken. -/
theorem squared_principal_without_commutator (J Y : F →L[ℝ] H) (A : F →L[ℝ] F)
    (K : H →L[ℝ] H) (cmp : J.comp A=K.comp J) (sym : K.toLinearMap.IsSymmetric)
    (κ : ℝ) (w v : energyGraph n J) (k : Column n H) (s : Column n F)
    (zero : K.compLpL 2 volume k=0) :
    let θ := transverseMask J A K cmp (transverseMask J A K cmp v)
    EnergyEquationAt J w θ (originalDriftForcing J κ (⇑k) w+Y.compLpL 2 volume (energyTransverse J w)) s →
    EnergyEquationAt J w θ (originalDriftForcing J κ (fun _ => 0) w+Y.compLpL 2 volume (energyTransverse J w)) s := by
  intro θ eqn
  have cutPair : inner ℝ k (energyValue J θ)=0 := by
    dsimp only [θ]
    rw [transverseMask_value,fiber_adjoint_pair,sym.clm_adjoint_eq,zero,inner_zero_left]
  have coe (h : Column n H) : jetColumn (⇑h)=h := by simp [jetColumn,Lp.memLp]
  have jz : jetColumn (fun _ : Space n => (0:H)) = 0 := by
    apply Lp.ext
    exact (jetColumn_ae (MemLp.zero (ε:=H) (μ:=volume) (p:=2))).trans (Lp.coeFn_zero H 2 volume).symm
  simpa only [EnergyEquationAt,originalDriftForcing,coe,jz,inner_add_left,inner_zero_left,zero_add,cutPair] using eqn
end Equation

namespace LiftRegularity
section
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A mode satisfying the physical principal equation with a supported,
annihilating spectator mask supplies the zero-data equation on squared tests. -/
theorem PrincipalGaugedProjectedMode.squared_without_commutator
    (J Y : F →L[ℝ] H) (D : F → Prop) (d : ℕ) (Z b : ℝ) (χ : Cutoff (2*d+3))
    (comm reg : Column (2*d+3) H) (s : Column (2*d+3) F)
    (form : PartialWaveSpace d → F) (value : PartialWaveSpace d → H)
    (law : PrincipalGaugedProjectedMode J Y D d Z b χ comm reg s form value)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (cmp : J.comp A=K.comp J) (sym : K.toLinearMap.IsSymmetric)
    (range : ∀ f, D (A (A f))) (zero : K.compLpL 2 volume (cuspSourceColumn (Z/((d:ℝ)+1)) χ comm)=0) :
    let κ := Z/((d:ℝ)+1)
    ∃ v : energyGraph (2*d+3) J,
      (∀ᵐ x ∂volume, x∈ball 0 b → energyTransverse J v x=cuspGauge κ x • form x) ∧
      (∀ᵐ x ∂volume, x∈ball 0 b → energyValue J v x=cuspGauge κ x • value x) ∧
      ∀ z : energyGraph (2*d+3) J, InteriorEnergyTest J (ball 0 b) z →
        let θ := transverseMask J A K cmp (transverseMask J A K cmp z)
        EnergyEquationAt J v θ (originalDriftForcing J κ (fun _ => 0) v + Y.compLpL 2 volume (energyTransverse J v))
          (cuspSourceColumn κ χ s) := by
  intro κ
  obtain ⟨v,vt,vv,_,eq⟩ := law
  refine ⟨v,vt,vv,fun z inside => ?_⟩
  exact squared_principal_without_commutator J Y A K cmp sym κ v z _ _ zero
    (squared_mask_equation_of_admissible J A K cmp D range v _ _ _ eq z inside)
end
end LiftRegularity

end ThermalCrystals.Ground
