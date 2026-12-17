import ThermalCrystals.PhysicalSpectatorRemovalLocal
import ThermalCrystals.SharedWardDirectionalGraph
import ThermalCrystals.Ground.TwoTagCount
import ThermalCrystals.SharedWardPairLocalBridge

/-! # Relabelling physical first and diagonal second tagged derivatives -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator SharedWard
variable {S : Lattice} {N : ℕ}

private theorem second_as_first (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (i : Fin N) (a : Fin 3) :
    WardPilot.second S u i a=WardPilot.first S (WardPilot.first S u i a) i a := by
  apply sector_ext_coeff
  intro spin freq
  rw [GateKinetic.second_coefficient S u hu,first_coefficient S _ (first_memH1 S u hu i a),first_coefficient S u hu.memH1]
  exact mul_assoc ..

private theorem permute_first (σ : Equiv.Perm (Fin N)) (f : Fin N → SpaceSpinL2 S N) (hg : ∀ i, sectorMemH1 S (f i))
    (s : ℂ) (hf : ∀ i, fermionPerm S σ (f i)=s • f (σ i)) (a : Fin 3) (i : Fin N) :
    fermionPerm S σ (WardPilot.first S (f i) i a)=s • WardPilot.first S (f (σ i)) (σ i) a := by
  change fermionPerm S σ (hardySectorGradient S (f i) i a)=s • hardySectorGradient S (f (σ i)) (σ i) a
  rw [←hardySectorGradient_perm σ _ (hg i),hf i,hardySectorGradient_smul s (hg (σ i))]

private theorem perm_norm (σ : Equiv.Perm (Fin N)) {u v : SpaceSpinL2 S N}
    (h : fermionPerm S σ u=((Equiv.Perm.sign σ : ℤ) : ℂ) • v) :
    ∀ᵐ q ∂fermionConfigMeasure S N, ‖u (q ∘ σ)‖=‖v q‖ := by
  filter_upwards [fermionPerm_apply_ae σ u,Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) v] with q pq sq
  rw [h] at pq
  rw [←pq,sq,Pi.smul_apply,smul_eq_mul,norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq | eq <;> simp [eq]

/-- Moving a tagged index through a permutation preserves its entire local
directional H² density even though its derivative belongs to a different slot. -/
theorem taggedH2_relabel {u : SpaceSpinL2 S N} (hu : sectorMemH2 S u) (alt : u∈FermionSpace S N)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ∀ᵐ q ∂fermionConfigMeasure S N, tagH2Density S u i (q ∘ σ)=tagH2Density S u (σ i) q := by
  let s : ℂ := (Equiv.Perm.sign σ : ℤ)
  have signed : fermionPerm S σ u=s • u := (mem_fermionSpace u).mp alt σ
  have first (a : Fin 3) := permute_first σ (fun _ => u) (fun _ => hu.memH1) s (fun _ => signed) a
  have second (a : Fin 3) : fermionPerm S σ (WardPilot.second S u i a)=s • WardPilot.second S u (σ i) a := by
    rw [second_as_first u hu,second_as_first u hu]
    exact permute_first σ (fun t => WardPilot.first S u t a) (fun t => first_memH1 S u hu t a) s (first a) a i
  filter_upwards [perm_norm σ signed,ae_all_iff.mpr (fun a => perm_norm σ (first a i)),
    ae_all_iff.mpr (fun a => perm_norm σ (second a))] with q base grad hess
  simp only [tagH2Density,base,grad,hess]

/-- The physical value of the single ordered two-tag window, multiplied by the
ordered-pair cardinality, is the exact sum over all distinct labelled pairs. -/
theorem pair_window_taggedH2_eq {u : SpaceSpinL2 S N} (hu : sectorMemH2 S u) (alt : u∈FermionSpace S N)
    {A B : Set Cell} (mA : MeasurableSet A) (mB : MeasurableSet B) (i₀ i₁ : Fin N) (hne : i₀≠i₁) :
    let I := fun (i j : Fin N) => ∫⁻ q : SectorConfig N, (A.indicator 1 (q i).1 * B.indicator 1 (q j).1 : ℝ≥0∞) *
      ENNReal.ofReal (tagH2Density S u i q) ∂fermionConfigMeasure S N
    (N:ℝ≥0∞) * ((N-1:ℕ):ℝ≥0∞)*I i₀ i₁=∑ i, ∑ j ∈ Finset.univ.erase i, I i j := by
  classical
  intro I
  have all (i j : Fin N) (ij : i≠j) : I i₀ i₁=I i j := by
    obtain ⟨σ,hi,hj⟩ := exists_perm_pair hne ij
    let F := fun q : SectorConfig N => (A.indicator 1 (q i₀).1 * B.indicator 1 (q i₁).1 : ℝ≥0∞)*ENNReal.ofReal (tagH2Density S u i₀ q)
    have meas : Measurable F := (((measurable_one.indicator mA).comp (by fun_prop)).mul ((measurable_one.indicator mB).comp (by fun_prop))).mul (tagH2Density_measurable S u i₀).ennreal_ofReal
    change ∫⁻ q, F q ∂fermionConfigMeasure S N=_
    rw [←(perm_preserving S σ).lintegral_comp meas]
    apply lintegral_congr_ae
    filter_upwards [taggedH2_relabel hu alt σ i₀] with q eq
    dsimp only [F, Function.comp_apply]
    simpa only [hi,hj,eq]
  calc _=∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, I i₀ i₁ := by
        simp only [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
    _=_ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => all i j (Finset.ne_of_mem_erase hj).symm
end ThermalCrystals.Ground
