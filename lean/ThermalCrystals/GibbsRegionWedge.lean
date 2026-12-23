module

public import ThermalCrystals.GibbsLocalRegionSpin

/-! Antisymmetric extension of an amplitude supported where exactly the labels in `I` lie in the
set `U`. The signed sum over permutations is divided by the number of permutations that preserve
`I`, so it equals the given amplitude on its support. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Interacting
variable {N : ℕ}

/-- The configurations in which exactly the electrons with labels in `I` lie in `U`. -/
def labelRegion (I : Finset (Fin N)) (U : Set Cell) : Set (SectorConfig N) :=
  {x | ∀ k, (x k).1 ∈ U ↔ k ∈ I}

/-- The permutations that map `I` to itself. -/
def chamberStabilizer (I : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ => ∀ k, σ k ∈ I ↔ k ∈ I

private lemma signC_mul (σ τ : Equiv.Perm (Fin N)) : permSign (σ*τ) = permSign σ * permSign τ := by
  simp [permSign]

/-- The signed sum of `u` over all permutations, divided by the number of permutations that
preserve `I`. -/
def chamberWedge (S : Lattice) (I : Finset (Fin N)) (u : SpaceSpinL2 S N) : SpaceSpinL2 S N :=
  (((chamberStabilizer I).card:ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin N), permSign σ • fermionPerm S σ u

private lemma stab_pos (I : Finset (Fin N)) : 0 < (chamberStabilizer I).card := by
  apply Finset.card_pos.mpr
  exact ⟨1,by simp [chamberStabilizer]⟩

/-- The extension is antisymmetric. -/
theorem chamberWedge_fermionic (S : Lattice) (I : Finset (Fin N)) (u : SpaceSpinL2 S N) :
    chamberWedge S I u ∈ FermionSpace S N := by
  classical
  apply (mem_fermionSpace _).2
  intro τ
  let t := fun σ : Equiv.Perm (Fin N) => permSign σ • fermionPerm S σ u
  have reorder : ∑ σ, t (τ*σ) = ∑ σ, t σ := Equiv.sum_comp (Equiv.mulLeft τ) t
  have move : fermionPerm S τ (∑ σ, t σ) = permSign τ • ∑ σ, t σ := by
    conv_rhs => rw [← reorder,Finset.smul_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [t,map_smul,← fermionPerm_mul,signC_mul,smul_smul,← mul_assoc,permSign_mul_self,one_mul]
  change fermionPerm S τ (_ • ∑ σ, t σ) = permSign τ • (_ • ∑ σ, t σ)
  rw [map_smul,move,smul_comm]

theorem chamberWedge_apply_ae (S : Lattice) (I : Finset (Fin N)) (u : SpaceSpinL2 S N) :
    ⇑(chamberWedge S I u) =ᵐ[fermionConfigMeasure S N] fun x =>
      ((chamberStabilizer I).card:ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N), permSign σ * u (x ∘ σ) := by
  let term := fun σ : Equiv.Perm (Fin N) => permSign σ • fermionPerm S σ u
  let a : ℂ := ((chamberStabilizer I).card:ℂ)⁻¹
  have single (σ) : ⇑(term σ) =ᵐ[fermionConfigMeasure S N] fun x => permSign σ * u (x ∘ σ) := by
    filter_upwards [Lp.coeFn_smul (permSign σ) (fermionPerm S σ u),fermionPerm_apply_ae σ u] with x hx hy
    change term σ x = permSign σ * (fermionPerm S σ u) x at hx
    rw [hx,hy]
  filter_upwards [Lp.coeFn_smul a (∑ σ, term σ),Lp.coeFn_finsetSum Finset.univ term,
    ae_all_iff.2 single] with x hx hs ha
  change chamberWedge S I u x = a * (∑ σ, term σ) x at hx
  rw [hx,hs,Finset.sum_apply]
  simp only [ha]
  rfl

/-- If `u` is supported in the region and antisymmetric within each group of labels, its
extension equals `u` on the region. -/
theorem chamberWedge_restrict (S : Lattice) (I : Finset (Fin N)) (U : Set Cell)
    (u : SpaceSpinL2 S N)
    (hsupp : ∀ᵐ x ∂fermionConfigMeasure S N, x ∉ labelRegion I U → u x = 0)
    (halt : ∀ σ ∈ chamberStabilizer I, fermionPerm S σ u = permSign σ • u) :
    ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ labelRegion I U → chamberWedge S I u x = u x := by
  classical
  let H := chamberStabilizer I
  have terms (σ : Equiv.Perm (Fin N)) : ∀ᵐ x ∂fermionConfigMeasure S N, x ∈ labelRegion I U →
      permSign σ * u (x ∘ σ) = if σ ∈ H then u x else 0 := by
    by_cases hs : σ ∈ H
    · have h := halt σ hs
      filter_upwards [fermionPerm_apply_ae σ u,Lp.coeFn_smul (permSign σ) u] with x hx hu
      intro _
      change (permSign σ • u) x = permSign σ * u x at hu
      rw [ite_eq_left hs,← hx,h,hu,← mul_assoc,permSign_mul_self,one_mul]
    · filter_upwards [(perm_preserving S σ).quasiMeasurePreserving.ae hsupp] with x hx
      intro hpos
      have miss : x ∘ σ ∉ labelRegion I U := by
        intro hbad
        apply hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun k => (hpos (σ k)).symm.trans (hbad k)⟩
      rw [ite_eq_right hs,hx miss,mul_zero]
  filter_upwards [chamberWedge_apply_ae S I u,ae_all_iff.2 terms] with x hw ht
  intro hx
  rw [hw]
  simp only [fun σ => ht σ hx]
  have card : (H.card:ℂ) ≠ 0 := by exact_mod_cast (stab_pos I).ne'
  change (H.card:ℂ)⁻¹ * (∑ σ, if σ ∈ H then u x else 0) = u x
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ card,one_mul]

/-- The extension keeps the number of electrons with spin up. -/
theorem chamberWedge_spinSector (S : Lattice) (I : Finset (Fin N)) (u : SpaceSpinL2 S N) (k : ℕ)
    (spin : ∀ᵐ x ∂fermionConfigMeasure S N, upSpinCount x ≠ k → u x = 0) :
    chamberWedge S I u ∈ SpinSector S N k := by
  refine (mem_spinSector _ _).2 ⟨chamberWedge_fermionic _ _ _,?_⟩
  have hcount (x : SectorConfig N) (σ : Equiv.Perm (Fin N)) : upSpinCount (x ∘ σ) = upSpinCount x := by
    simp only [upSpinCount,Finset.card_filter,Function.comp_apply]
    exact Equiv.sum_comp σ (fun i => if (x i).2 = 0 then (1:ℕ) else 0)
  have term (σ : Equiv.Perm (Fin N)) : ∀ᵐ x ∂fermionConfigMeasure S N, upSpinCount x ≠ k → u (x ∘ σ) = 0 := by
    filter_upwards [(perm_preserving S σ).quasiMeasurePreserving.ae spin] with x hx
    exact fun h => hx (by rwa [hcount])
  filter_upwards [chamberWedge_apply_ae S I u,ae_all_iff.2 term] with x hx ht
  intro hk
  simp only [hx,fun σ => ht σ hk,mul_zero,Finset.sum_const_zero]

/-- The squared norm of the extension is that of `u` times the number of ways to choose which
labels lie in `U`. -/
theorem chamberWedge_mass (S : Lattice) (I : Finset (Fin N)) (U : Set Cell)
    (u : SpaceSpinL2 S N)
    (hsupp : ∀ᵐ x ∂fermionConfigMeasure S N, x ∉ labelRegion I U → u x = 0)
    (halt : ∀ σ ∈ chamberStabilizer I, fermionPerm S σ u = permSign σ • u) :
    ‖chamberWedge S I u‖^2 =
      ((Fintype.card (Equiv.Perm (Fin N)):ℝ) / (chamberStabilizer I).card) * ‖u‖^2 := by
  classical
  let W := chamberWedge S I u
  have overlap : inner ℂ W u = inner ℂ u u := by
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hsupp,chamberWedge_restrict S I U u hsupp halt] with x hx hr
    by_cases h : x ∈ labelRegion I U
    · rw [show W x = u x from hr h]
    · simp [hx h]
  have alt := (mem_fermionSpace W).1 (chamberWedge_fermionic S I u)
  have same (σ : Equiv.Perm (Fin N)) : inner ℂ W (permSign σ • fermionPerm S σ u) = inner ℂ W u := by
    have h := fermionPerm_unitary σ W u
    rw [alt,inner_smul_left] at h
    rw [inner_smul_right]
    simpa only [permSign,map_intCast] using h
  have hnorm : inner ℂ W W =
      (((chamberStabilizer I).card:ℂ)⁻¹ * (Fintype.card (Equiv.Perm (Fin N)):ℂ)) * inner ℂ u u := by
    change inner ℂ W (_ • ∑ σ, permSign σ • fermionPerm S σ u) = _
    rw [inner_smul_right,inner_sum]
    simp only [same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,overlap,mul_assoc]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hnorm
  change (‖W‖:ℂ)^2 = (((chamberStabilizer I).card:ℂ)⁻¹ * (Fintype.card (Equiv.Perm (Fin N)):ℂ)) * (‖u‖:ℂ)^2 at hnorm
  have eqn : ((‖W‖^2:ℝ):ℂ) = ((((Fintype.card (Equiv.Perm (Fin N)):ℝ)/(chamberStabilizer I).card)*‖u‖^2:ℝ):ℂ) := by
    push_cast
    rw [hnorm]
    ring
  exact Complex.ofReal_injective eqn

end ThermalCrystals.Interacting
