module

public import ThermalCrystals.CountIntegratedTrial
public import ThermalCrystals.CountExteriorKernel
public import ThermalCrystals.LocalSlaterPotential

/-! # Properties of the trial of one chart

The trial of one chart leaves the reduced density matrix of the outside electrons unchanged on the
accepted inside lists, for every wave function and after summation over the Gibbs levels. The
expected interaction energy of the new inside electrons is at most the classical energy of the
smeared charges, up to an error of order `n / l`. -/

@[expose] public noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory Set Finset Filter
open scoped ENNReal ComplexConjugate
namespace ThermalCrystals.Crowding
open Interacting CanonicalOccupations

theorem positive_allocation {n : ℕ} (t : Fin n → ℕ) (p : WindowOutcome n → ℝ)
    (nn : ∀ j, 0 ≤ p j) (sum : HasSum p 1) (active : ∑ I, p ⟨t,I⟩ = 1)
    (j : WindowOutcome n) (hp : 0<p j) : j.1=t := by
  classical
  let incl : Finset (WindowRowIndex t) ↪ WindowOutcome n :=
    ⟨fun I => ⟨t,I⟩,fun I J eq => by cases eq; rfl⟩
  let s := univ.map incl
  have total : ∑ k ∈ s, p k=1 := by rw [Finset.sum_map]; exact active
  by_contra ne
  have out : j∉s := by
    intro h
    obtain ⟨I,_,eq⟩ := mem_map.mp h
    exact ne (congrArg Sigma.fst eq).symm
  have ub := sum.summable.sum_le_tsum (insert j s) (fun i _ => nn i)
  rw [sum_insert out,total,sum.tsum_eq] at ub
  linarith

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}

/-- For almost every inside list, the products of the exterior columns of the trial vectors,
summed over the outcomes, are those of the old wave function times the indicator of the accepted
lists. -/
def GibbsIntegratedWindowTrial.Exterior {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C) : Prop :=
  let S := Λ.supercell l hl
  let p := Classical.choose h
  let F := Classical.choose (Classical.choose_spec h)
  ∀ (v : SpaceSpinL2 S (M.q*l^3)), v ∈ FermionSpace S (M.q*l^3) →
    let μ := fermionConfigMeasure S (n+2)
    let ν := fermionConfigMeasure S m
    let col := fun (j : WindowOutcome (n+2)) => chartTrialVector S e (greenProjection S '' O) v
      (p j) (fun z => maskRows j.2 (fun i => F j.1 i z))
    ∀ᵐ z ∂μ, ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, HasSum
      (fun j => ∫ x, conj (col j z (x,b)) * col j z (x,c) ∂μ)
      (((E.indicator (fun _ => (1:ℝ)) z:ℝ):ℂ)*(conj (chamberColumn S e (greenProjection S '' O) v z b)*
        chamberColumn S e (greenProjection S '' O) v z c))

theorem GibbsIntegratedWindowTrial.exterior {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C) (hu : UnitBump u)
    (gateMeas : MeasurableSet (greenProjection (Λ.supercell l hl) '' O))
    (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (bumpRoot u (a z i) (y z i)) ⊆ O) : h.Exterior := by
  classical
  unfold Exterior
  intro S p F v hv
  obtain ⟨mp,mF,range,prob,law,_⟩ := Classical.choose_spec (Classical.choose_spec h)
  let alloc := fun z => bumpModeCount (max 1 (64*U^2)) (fun i => (a z i)^(-(6/5):ℝ))
  let f := fun (j : WindowOutcome (n+2)) b => maskRows j.2 (fun i => F j.1 i b)
  have controls (j : WindowOutcome (n+2)) (b : SectorConfig (n+2)) (hp : 0 < p j b) :
      (∀ i i', (∫ θ, f j b i θ*f j b i' θ ∂cellMeasure S)=if i=i' then 1 else 0) ∧
      ∀ i θ, θ ∉ greenProjection S '' O → f j b i θ=0 := by
    have inside : b∈E := by
      by_contra no
      have ub := (prob b).summable.le_tsum j (fun i _ => (range i b).1)
      rw [(prob b).tsum_eq,indicator_of_notMem no] at ub
      exact (not_le_of_gt hp) ub
    let z : E := ⟨b,inside⟩
    obtain ⟨_,P,eqn,_,orth,_⟩ := (law z).1
    have act : ∑ I, p ⟨alloc z,I⟩ b=1 := by
      calc
        _ = ∑ I, P.prob I := Finset.sum_congr rfl fun I _ => (eqn I).symm
        _ = 1 := by simpa [CanonicalOccupations.moment] using P.mass
    have one : HasSum (fun i => p i b) 1 := by simpa only [indicator_of_mem inside] using prob b
    obtain ⟨t,I⟩ := j
    have eq := positive_allocation (alloc z) (fun i => p i b) (fun i => (range i b).1) one act ⟨t,I⟩ hp
    change t=alloc z at eq
    subst t
    have positive : 0<P.prob I := by rwa [eqn]
    obtain ⟨card,oi⟩ := orth I positive
    let enum := (Fintype.equivFinOfCardEq (show Fintype.card (↥I)=n+2 from (Fintype.card_coe I).trans card)).symm
    have read (i) : f ⟨alloc z,I⟩ b i=F (alloc z) (enum i).val b := by
      simp only [f,maskRows,dite_eq_left card]; rfl
    refine ⟨?_,?_⟩
    · intro i i'
      simp_rw [read]
      simpa using oi (enum i) (enum i')
    · intro i θ out
      rw [read]
      exact (law z).1.outside_cutoff hu (a z) (apos z) (fit z) (y z) O (support z) hp (enum i).property out
  exact chartTrialVector_sum S e _ gateMeas v hv E p f (fun j b => (range j b).1) prob
    (fun j b hp => (controls j b hp).1) (fun j b hp => (controls j b hp).2)

section Chart
variable {B : GibbsCell M β l hl} {G : Cell → ℝ}
variable {n m : ℕ} {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys}
  {E : Set (SectorConfig (n+2))} {u : Phys → ℝ} {U C : ℝ}
  {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}

/-- The reduced density matrix of the outside electrons after the replacement, summed over the
Gibbs levels, is that of the truncated eigenfunctions restricted to the accepted inside lists. Both
series converge absolutely. -/
def GibbsIntegratedWindowTrial.IntegratedExterior (h : GibbsIntegratedWindowTrial B G e O E u U a y C) : Prop :=
  let S := Λ.supercell l hl
  let gate := greenProjection S '' O
  let p := Classical.choose h
  let F := Classical.choose (Classical.choose_spec h)
  let f := fun (j : WindowOutcome (n+2)) z => maskRows j.2 (fun i => F j.1 i z)
  ∀ (g : SmoothMultiplier.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1),
    (∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x) → (B.truncatedLaw g) univ ≠ 0 →
    let v := B.radialTruncatedEigenfunction g g.continuous.measurable hg
    let μ := fermionConfigMeasure S (n+2)
    let ν := fermionConfigMeasure S m
    ∀ᵐ b ∂ν, ∀ᵐ c ∂ν,
      let newTerm := fun j => (canonicalGibbs B.levels j:ℂ) * windowExteriorKernel S e gate (v j) p f b c
      let oldTerm := fun j => (canonicalGibbs B.levels j:ℂ) * ∫ z in E,
        conj (chamberColumn S e gate (v j) z b)*chamberColumn S e gate (v j) z c ∂μ
      Summable (fun j => ‖oldTerm j‖) ∧ Summable (fun j => ‖newTerm j‖) ∧ HasSum newTerm (∑' j, oldTerm j)

theorem GibbsIntegratedWindowTrial.integratedExterior (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (fibers : h.Exterior)
    (mO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O)) (mE : MeasurableSet E) :
    h.IntegratedExterior := by
  classical
  unfold IntegratedExterior
  intro S gate p F f g hg symm hp v μ ν
  obtain ⟨mp,mF,_,_,_,_⟩ := Classical.choose_spec (Classical.choose_spec h)
  have mf (j : WindowOutcome (n+2)) (i : Fin (n+2)) :
      Measurable (fun z : SectorConfig (n+2) × Cell => f j z.1 i z.2) := by
    by_cases card : j.2.card=n+2
    · let enum := (Fintype.equivFinOfCardEq (show Fintype.card (↥j.2)=n+2 from (Fintype.card_coe _).trans card)).symm
      have eqn (z) : f j z i=F j.1 (enum i).val z := by simp only [f,maskRows,dite_eq_left card]; rfl
      simp_rw [eqn]
      exact mF j.1 (enum i).val
    · simpa only [f,maskRows,dite_eq_right card,ContinuousMap.zero_apply] using (measurable_const (a:=(0:ℝ)))
  have level j : ∀ᵐ b ∂ν, ∀ᵐ c ∂ν, windowExteriorKernel S e gate (v j) p f b c =
      ∫ z in E, conj (chamberColumn S e gate (v j) z b)*chamberColumn S e gate (v j) z c ∂μ := by
    have mem := B.radialTruncatedEigenfunction_member g g.continuous.measurable hg symm j
    have fermion : v j ∈ FermionSpace S (M.q*l^3) := by
      cases h : B.trace with
      | full => rw [h] at mem; exact mem
      | fixed k => rw [h] at mem; exact ((mem_spinSector _ _).mp mem).1
    exact windowExteriorKernel_eq S e gate mO (v j) E mE p mp f mf (fibers (v j) fermion)
  have absOld := B.accepted_chamber_kernel_summable e gate mO E g g.continuous.measurable hg hp
  filter_upwards [ae_all_iff.mpr level,absOld] with b rows outer
  filter_upwards [ae_all_iff.mpr rows,outer] with c eqs absSum
  intro newTerm oldTerm
  have eqn : newTerm=oldTerm := funext fun j => congrArg ((canonicalGibbs B.levels j:ℂ)*·) (eqs j)
  rw [eqn]
  exact ⟨absSum,absSum,(Summable.of_norm absSum).hasSum⟩
end Chart

/-- **The interaction bound.** For fixed outside electrons, the expected energy of the new inside
electrons (their repulsion and the potential of the outside electrons and the nuclei) is at most
the classical energy of the smeared charges plus `(C/l)(n+2)/2`. -/
def GibbsIntegratedWindowTrial.Interactions {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C) : Prop :=
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  let μ := cellMeasure S
  let p := Classical.choose h
  let F := Classical.choose (Classical.choose_spec h)
  ∀ (z : E) (b : SectorConfig m),
    let t := bumpModeCount (max 1 (64*U^2)) (fun i => (a z i)^(-(6/5):ℝ))
    let rows := fun i => (F t i z.val : Cell → ℝ)
    let q := fun I => p ⟨t,I⟩ z.val
    let ρ := fun θ => ∑ i, periodizedSmear S (fun x => (bumpRoot u (a z i) (y z i) x)^2) θ
    let two := fun Z : Cell × Cell => moment q (fun I => occupiedPair μ rows n I Z.1 Z.2)
    let one := fun θ => moment q (fun I => occupiedDensity μ rows (n+1) I θ)
    (∫ Z : Cell × Cell, G (Z.1-Z.2)*two Z ∂μ.prod μ)/2 +
      (∫ θ, localSlaterPotential M hl G b θ*one θ ∂μ) ≤
      (∫ Z : Cell × Cell, G (Z.1-Z.2)*(ρ Z.1*ρ Z.2) ∂μ.prod μ)/2 +
      (∑ k, ∫ θ, G ((b k).1-θ)*ρ θ ∂μ) -
      (∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        ∫ θ, G (θ-toCell (toCoord S (M.nuclearPosition l j s)))*ρ θ ∂μ) + (C/(l:ℝ))*(n+2:ℝ)/2

theorem GibbsIntegratedWindowTrial.interactions {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
    {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C) (hu : UnitBump u)
    (green : IsPeriodicGreen (Λ.supercell l hl) G)
    (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl)) :
    h.Interactions := by
  have law := (Classical.choose_spec (Classical.choose_spec h)).2.2.2.2.1
  unfold GibbsIntegratedWindowTrial.Interactions
  intro _ _ _ _ z b
  apply (law z).signed.chamber_potential M hl green b
  exact (tagged_bump_density_data hu _ _ (apos z) (fit z) _).1

end ThermalCrystals.Crowding
