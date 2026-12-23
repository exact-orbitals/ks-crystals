module

public import ThermalCrystals.Ground.TwoTagChartMask
public import ThermalCrystals.Ground.TwoHoleColumnIMS

/-! # A closed Hilbert graph for the spectator gradients of the two-hole exterior -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

variable {S : Lattice} {n : ℕ}

theorem twoHoleSlice_congr {v : ColumnSpace' S n} {f : TwoColumnIndex n → ℂ}
    (h : ⇑v =ᵐ[twoTagColumnMeasure S n] f) (k : ℕ) (a b : Fin 2) :
    ⇑(twoHoleSlice v k a b) =ᵐ[fermionConfigMeasure S n] fun q => f (k,a,b,q) := by
  have hk := forall_of_count_ae (Measure.ae_ae_of_ae_prod h) k
  have ha := forall_of_count_ae (Measure.ae_ae_of_ae_prod hk) a
  exact (twoHoleSlice_ae v k a b).trans (forall_of_count_ae (Measure.ae_ae_of_ae_prod ha) b)

/-- Reading one level and the two tagged spins is contractive in column L². -/
def twoHoleSliceCLM (S : Lattice) (n k : ℕ) (a b : Fin 2) : ColumnSpace' S n →L[ℂ] SpaceSpinL2 S n :=
  LinearMap.mkContinuous
    { toFun := fun v => twoHoleSlice v k a b
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [twoHoleSlice_congr (Lp.coeFn_add u v) k a b,twoHoleSlice_ae u k a b,twoHoleSlice_ae v k a b,
          Lp.coeFn_add (twoHoleSlice u k a b) (twoHoleSlice v k a b)] with x h e₁ e₂ e₃
        simpa only [e₃,Pi.add_apply,e₁,e₂] using h
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [twoHoleSlice_congr (Lp.coeFn_smul c u) k a b,twoHoleSlice_ae u k a b,
          Lp.coeFn_smul c (twoHoleSlice u k a b)] with x h e₁ e₂
        change ⇑(twoHoleSlice (c • u) k a b) x = ⇑(c • twoHoleSlice u k a b) x
        simpa only [e₂,Pi.smul_apply,e₁] using h }
    1 fun v => by
      have h := hasSum_norm_sq_twoHoleSlice v
      have h₁ (k : ℕ) (a : Fin 2) := Finset.single_le_sum
        (f := fun b => ‖twoHoleSlice v k a b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h₂ := Finset.single_le_sum (f := fun a => ∑ b, ‖twoHoleSlice v k a b‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      have h₃ := h.summable.le_tsum k (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [h.tsum_eq] at h₃
      change ‖twoHoleSlice v k a b‖ ≤ 1*‖v‖
      simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (((h₁ k a).trans h₂).trans h₃)

/-- A finite Hilbert product stores the column and its `3n` spectator derivatives. -/
abbrev ExteriorTagJet (S : Lattice) (n : ℕ) := PiLp 2 (fun _ : Option (Fin n × Fin 3) => ColumnSpace' S n)

/-- Projection onto the selected exterior jet row. -/
abbrev jetEntry (S : Lattice) (n : ℕ) (o : Option (Fin n × Fin 3)) :
    ExteriorTagJet S n →L[ℂ] ColumnSpace' S n := PiLp.proj _ _ o

/-- A fixed spin and ensemble slice of an exterior jet row. -/
def jetSlice (S : Lattice) (n : ℕ) (o : Option (Fin n × Fin 3)) (k : ℕ) (a b : Fin 2) :=
  (twoHoleSliceCLM S n k a b).comp (jetEntry S n o)

/-- The Fourier coefficient in one chosen exterior jet slice. -/
def jetSliceCoeff (S : Lattice) (n : ℕ) (o : Option (Fin n × Fin 3)) (k : ℕ) (a b : Fin 2)
    (s : SectorSpin n) (m : SectorFreq n) := (innerSL ℂ (sectorMode S s m)).comp (jetSlice S n o k a b)

/-- The simultaneous closed Fourier gradient, antisymmetric, and exterior support conditions.
The sharp mask is used only to describe the support subspace. -/
def twoHoleExteriorGraph (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) : Submodule ℂ (ExteriorTagJet S n) :=
  (⨅ (k : ℕ) (a : Fin 2) (b : Fin 2), (FermionSpace S n).comap (jetSlice S n none k a b).toLinearMap) ⊓
  (⨅ (i : Fin n) (j : Fin 3) (k : ℕ) (a : Fin 2) (b : Fin 2) (s : SectorSpin n) (m : SectorFreq n),
    (jetSliceCoeff S n (some (i,j)) k a b s m - sectorGradFactor S i j m • jetSliceCoeff S n none k a b s m).ker) ⊓
  ((twoHoleMask S n c R δ - ContinuousLinearMap.id ℂ _).comp (jetEntry S n none)).ker

instance twoHoleExteriorGraph_complete (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    CompleteSpace (twoHoleExteriorGraph S n c R δ) := by
  have closed : IsClosed (twoHoleExteriorGraph S n c R δ : Set (ExteriorTagJet S n)) := by
    simp only [twoHoleExteriorGraph,Submodule.coe_inf,Submodule.coe_iInf]
    apply IsClosed.inter _ (ContinuousLinearMap.isClosed_ker _)
    apply IsClosed.inter
    · exact isClosed_iInter fun k => isClosed_iInter fun a => isClosed_iInter fun b =>
        (fermionSpace_isClosed S n).preimage (jetSlice S n none k a b).continuous
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          ContinuousLinearMap.isClosed_ker _
  exact closed.completeSpace_coe

/-- Membership in the closed graph gives the Fourier derivative equation on every
ensemble level and each of the two held spins. -/
theorem mem_twoHoleExteriorGraph_iff (c R : Cell) (δ : ℝ) (w : ExteriorTagJet S n) :
    w ∈ twoHoleExteriorGraph S n c R δ ↔
      ((∀ k a b, twoHoleSlice (w none) k a b ∈ FermionSpace S n) ∧
      (∀ i j k a b s m, sectorCoeff S (twoHoleSlice (w (some (i,j))) k a b) s m =
        sectorGradFactor S i j m * sectorCoeff S (twoHoleSlice (w none) k a b) s m)) ∧
      twoHoleMask S n c R δ (w none) = w none := by
  simp only [twoHoleExteriorGraph,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap,
    LinearMap.mem_ker,ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,sub_apply,smul_apply,smul_eq_mul,sub_eq_zero]
  rfl

/-- The Hilbert graph embeds continuously in the original column space. -/
def twoHoleExteriorEmbed (S : Lattice) (n : ℕ) (c R : Cell) (δ : ℝ) :
    twoHoleExteriorGraph S n c R δ →L[ℂ] ColumnSpace' S n :=
  (jetEntry S n none).comp (twoHoleExteriorGraph S n c R δ).subtypeL

end ThermalCrystals.Ground
