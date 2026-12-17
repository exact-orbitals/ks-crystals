import ThermalCrystals.SharedCountPlacementTrial
import ThermalCrystals.SharedCountSignedReadouts

/-! # Original-sector physical Gibbs comparison at the retained count radius -/
noncomputable section
open MeasureTheory Set Metric Finset
open scoped ENNReal
namespace ThermalCrystals.BlobBudget
open PhysicalBoundary RadialCountGate GateKinetic

/-- The radius, physical graph multiplier, original canonical mass and full
prepared operator are common to the signed Coulomb readouts, exterior kernels,
canonical spectrum, and free-energy comparison. The exact particle-count
cut removes only a uniformly controlled sparse success mass. -/
theorem physical_count_chamber_trial (Λ : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
      (B : GibbsCell M β l hl) (z : Phys) {r a lo : ℝ} (hr : 0<r) (ha : 0<a),
      2*r < lo → lo+3*r ≤ a → 2*a < greenInjectivityRadius (Λ.supercell l hl) →
      ∀ (K α b W : ℝ), 4 ≤ K → 0 < b → 1 ≤ W →
      let S := Λ.supercell l hl
      let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
      let χ := physicalCountProfile S z hr
      let ξ := physicalCountProfile S z ha
      let H := {x : SectorConfig (M.q*l^3) | K ≤ taggedCount (radialCoreBall S z r) x ∧
        taggedCount (radialCoreBall S z (2*a)) x ≤ b}
      ∃ t ∈ Icc lo (lo+r), ∃ ht : 2*r < t, ∃ L : Cell → Phys, Measurable L ∧
        (∀ q ∈ closedBall z (2*a), L (greenProjection S q)=q) ∧
        ∃ (banks : PhysicalCountChartTrials B L z t W r ℓ C) (f : Rep (M.q*l^3))
          (J : Derivatives S f) (hf : ∀ x, |f x| ≤ 1),
        let ρ := physicalCollarProfile S z ℓ hr ht
        let g := gate (N:=M.q*l^3) K α b χ ξ ρ
        let D := derivatives (N:=M.q*l^3) K α b χ ξ ρ
        let p := ((B.radialGateLaw f) univ).toReal
        let w := fun x : SectorConfig (M.q*l^3) => lowerCountGate K α (profileCount χ.val x)*upperCountGate b (profileCount ξ.val x)
        (∀ x, f x = if 2 ≤ taggedCount (radialCoreBall S z t) x then g x else 0) ∧
        (∀ x, f x≠0 → ∀ {n : ℕ} (ι : Fin n ↪ Fin (M.q*l^3)),
          (∀ i, (x (ι i)).1∈radialCoreBall S z t) →
            (n:ℝ)<2*b ∧ (n:ℝ)≤r/ℓ ∧ (fun i => x (ι i)) ∈ directInsideLists S L z t W r ℓ n) ∧
        (∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), f (x ∘ σ)=f x) ∧
        (∀ i j x, |J.d i j x| ≤ |D.d i j x|) ∧
        B.configurationLaw.real H ≤ ∫ x, (w x)^2 ∂B.configurationLaw ∧
        (3/4)*(∫ x, (w x)^2 ∂B.configurationLaw) ≤ p+Real.exp (-(1/2:ℝ)*K^(1+α)) ∧
        ∀ {u : Phys → ℝ} (hu : UnitBlob u) {U : ℝ} (ub : ∀ x, |u x| ≤ U),
          (∀ {n m : ℕ} (e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)),
            (banks e hu ub).IntegratedExterior ∧ (banks e hu ub).Interactions) ∧
          ((B.radialGateLaw f) univ ≠ 0 →
            let T := ∑' I : CrowdedPlacement (M.q*l^3) 2, (((windowMultiplicity (placementChart I))⁻¹:ℝ):ℂ) •
              (banks (placementChart I) hu ub).operator f hf
            B.SectorOperatorTrace T p ∧ B.WindowComparison f J hf p T) := by
  obtain ⟨C,hC,prepare⟩ := physical_gate_prepared_radius_weighted Λ
  refine ⟨C,hC,?_⟩
  intro M β l hl B z r a lo hr ha low pad fit K α b W hK hb hW S ℓ χ ξ H
  obtain ⟨t,inI,ht,L,mL,left,fullWeight,retained,lists,banks⟩ := prepare B z hr ha low pad fit K α b W (by linarith) hb hW
  have width := physical_collar_width hr hb
  have lh : 0<ℓ := width.1
  have scale : ℓ≤r := width.2.1
  let ρ := physicalCollarProfile S z ℓ hr ht
  let g := gate (N:=M.q*l^3) K α b χ ξ ρ
  obtain ⟨f,J,val,symm,hf,der,loss⟩ := physical_pair_chamber_gate (α:=α) (b:=b)
    B z hr ht lh scale (by linarith : 2*r<greenInjectivityRadius S) hK L
    (fun q hq => left q (closedBall_subset_closedBall (by linarith [inI.2]) hq)) ξ ρ
    (fun x success => (lists x success).1)
  have old (x) (hit : f x≠0) : g x≠0 := by
    intro hz
    have hv : f x=if 2≤taggedCount (radialCoreBall S z t) x then g x else 0 := val x
    exact hit (by rw [hv,hz,ite_self])
  refine ⟨t,inI,ht,L,mL,left,banks,f,J,hf,val,?_,symm,der,fullWeight,?_,?_⟩
  · intro x hit n ι inside
    exact (lists x (old x hit)).2 ι inside
  · have mass : (∫ x, (f x)^2 ∂B.configurationLaw) = ((B.radialGateLaw f) univ).toReal := by
      rw [GibbsCell.radialGateLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        (f.continuous.measurable.pow_const 2).aestronglyMeasurable
    rw [←mass]
    exact retained.trans loss
  intro u hu U ub
  refine ⟨?_,?_⟩
  · intro n m e
    let E := directInsideLists S L z t W r ℓ (n+2)
    let y := fun (v : E) (i : Fin (n+2)) => L (v.val i).1
    let aᵢ := fun (v : E) i => clippedRadius z t W r (y v i)
    have pos (v : E) i : 0 < aᵢ v i := (half_pos lh).trans_le (v.property.2.1 i)
    have small (v : E) i : aᵢ v i ≤ greenInjectivityRadius S := by
      have bound : aᵢ v i ≤ (t-‖y v i-z‖)/2 := min_le_left _ _
      linarith [inI.2,norm_nonneg (y v i-z)]
    have supp (v : E) i : tsupport (blobRoot u (aᵢ v i) (y v i)) ⊆ closedBall z t :=
      (clippedRoot_support hu (pos v i)).trans (closedBall_subset_closedBall (sub_le_self _ (pos v i).le))
    have mo := measurableSet_radialCoreBall S z t
    have me := measurableSet_directInsideLists S L mL z t W r ℓ (n+2)
    let tr := banks e hu ub
    exact ⟨tr.integratedExterior (tr.exterior hu mo pos small supp) mo me,tr.interactions hu B.green_eq pos small⟩
  · intro hp
    apply banks.assemble mL hu ub f J hf symm hp
    intro x hit
    have enough : 2 ≤ taggedCount (radialCoreBall S z t) x := by
      by_contra no
      exact hit (by rw [val x,if_neg no])
    exact ⟨enough,fun e inside => ((lists x (old x hit)).2 e inside).2.2⟩

end ThermalCrystals.BlobBudget
