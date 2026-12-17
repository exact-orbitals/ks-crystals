import ThermalCrystals.Ground.TwoHoleColumnIMS
import ThermalCrystals.Ground.TwoHoleFormDerivatives

/-! # Linear structure of the two-tag exterior form domain -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private kinetic_pair_summable from ThermalCrystals.Ground.TwoHoleColumnIMS

variable {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ}

private theorem twoHoleSlice_congr {v : ColumnSpace' S n} {F : ColumnIndex' n → ℂ}
    (hf : ⇑v =ᵐ[columnMeasure' S n] F) (k : ℕ) (s t : Fin 2) :
    ⇑(twoHoleSlice v k s t) =ᵐ[fermionConfigMeasure S n] fun q => F (k,s,t,q) := by
  have hk := forall_of_count_ae (Measure.ae_ae_of_ae_prod hf) k
  have hs := forall_of_count_ae (Measure.ae_ae_of_ae_prod hk) s
  exact (twoHoleSlice_ae v k s t).trans (forall_of_count_ae (Measure.ae_ae_of_ae_prod hs) t)

theorem twoHoleSlice_add (v w : ColumnSpace' S n) (k : ℕ) (s t : Fin 2) :
    twoHoleSlice (v+w) k s t = twoHoleSlice v k s t + twoHoleSlice w k s t := by
  apply Lp.ext
  filter_upwards [twoHoleSlice_congr (Lp.coeFn_add v w) k s t, twoHoleSlice_ae v k s t,
    twoHoleSlice_ae w k s t, Lp.coeFn_add (twoHoleSlice v k s t) (twoHoleSlice w k s t)] with q h u z e
  simpa only [e,Pi.add_apply,u,z] using h

theorem twoHoleSlice_smul (a : ℂ) (v : ColumnSpace' S n) (k : ℕ) (s t : Fin 2) :
    twoHoleSlice (a • v) k s t = a • twoHoleSlice v k s t := by
  apply Lp.ext
  filter_upwards [twoHoleSlice_congr (Lp.coeFn_smul a v) k s t, twoHoleSlice_ae v k s t,
    Lp.coeFn_smul a (twoHoleSlice v k s t)] with q h u e
  simpa only [e,Pi.smul_apply,u] using h

private theorem kin_add_left {u v w : SpaceSpinL2 S n} (hu : sectorMemH1 S u) (hv : sectorMemH1 S v) (hw : sectorMemH1 S w) :
    sectorKin S (u+v) w = sectorKin S u w + sectorKin S v w := by
  rw [← sectorKin_conj S w (u+v),sectorKin_add_right S _ _ _ hw hu hv,map_add,sectorKin_conj,sectorKin_conj]

private theorem kin_smul_left (a : ℂ) (u v : SpaceSpinL2 S n) :
    sectorKin S (a • u) v = conj a * sectorKin S u v := by
  rw [← sectorKin_conj S v (a • u),sectorKin_smul_right,map_mul,sectorKin_conj]

theorem TwoHoleFormDomain.add {v w : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v)
    (hw : TwoHoleFormDomain c R δ w) : TwoHoleFormDomain c R δ (v+w) where
  fermion k s t := by rw [twoHoleSlice_add];exact (FermionSpace S n).add_mem (hv.fermion k s t) (hw.fermion k s t)
  memH1 k s t := by rw [twoHoleSlice_add];exact sectorMemH1_add' (hv.memH1 k s t) (hw.memH1 k s t)
  kin_summable := by
    have K (u w' : ColumnSpace' S n) (hu : TwoHoleFormDomain c R δ u) (hw' : TwoHoleFormDomain c R δ w') :
        Summable (fun k => ∑ s : Fin 2, ∑ t : Fin 2, (sectorKin S (twoHoleSlice u k s t) (twoHoleSlice w' k s t)).re) := by
      simpa only [Complex.reCLM_apply,Complex.re_sum] using
        (Complex.reCLM.hasSum (kinetic_pair_summable hu hw').hasSum).summable
    apply (((hv.kin_summable.add (K v w hv hw)).add ((K w v hw hv).add hw.kin_summable))).congr
    intro k
    simp only [twoHoleSlice_add,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [kin_add_left (hv.memH1 k s t) (hw.memH1 k s t) (sectorMemH1_add' (hv.memH1 k s t) (hw.memH1 k s t)),
      sectorKin_add_right S _ _ _ (hv.memH1 k s t) (hv.memH1 k s t) (hw.memH1 k s t),
      sectorKin_add_right S _ _ _ (hw.memH1 k s t) (hv.memH1 k s t) (hw.memH1 k s t)]
    simp only [Complex.add_re]
  exterior := by
    filter_upwards [hv.exterior,hw.exterior,Lp.coeFn_add v w] with p h₁ h₂ e h
    exact e.trans (by simp only [Pi.add_apply,h₁ h,h₂ h,add_zero])

theorem TwoHoleFormDomain.smul {v : ColumnSpace' S n} (hv : TwoHoleFormDomain c R δ v)
    (a : ℂ) : TwoHoleFormDomain c R δ (a • v) where
  fermion k s t := by rw [twoHoleSlice_smul];exact (FermionSpace S n).smul_mem a (hv.fermion k s t)
  memH1 k s t := by rw [twoHoleSlice_smul];exact PhysicalSpectator.sectorMemH1_smul a (hv.memH1 k s t)
  kin_summable := by
    apply (hv.kin_summable.mul_left (‖a‖^2)).congr
    intro k
    simp only [twoHoleSlice_smul,kin_smul_left,sectorKin_smul_right, ← mul_assoc,show a*conj a = (‖a‖^2 : ℂ) by rw [mul_comm,Complex.conj_mul'],
      ← Complex.ofReal_pow,Complex.re_ofReal_mul, Finset.mul_sum]
  exterior := by
    filter_upwards [hv.exterior,Lp.coeFn_smul a v] with p hn e h
    simp [e,hn h]

theorem twoHoleKineticPair_conj (v w : ColumnSpace' S n) :
    conj (twoHoleKineticPair v w) = twoHoleKineticPair w v := by
  simp only [twoHoleKineticPair,RCLike.conj_tsum,map_sum,sectorKin_conj]

theorem twoHoleKineticPair_add_right {u v w : ColumnSpace' S n} (hu : TwoHoleFormDomain c R δ u)
    (hv : TwoHoleFormDomain c R δ v) (hw : TwoHoleFormDomain c R δ w) :
    twoHoleKineticPair u (v+w) = twoHoleKineticPair u v + twoHoleKineticPair u w := by
  unfold twoHoleKineticPair
  simp only [twoHoleSlice_add, fun k s t => sectorKin_add_right S _ _ _ (hu.memH1 k s t) (hv.memH1 k s t) (hw.memH1 k s t),
    Finset.sum_add_distrib]
  exact (kinetic_pair_summable hu hv).tsum_add (kinetic_pair_summable hu hw)

theorem twoHoleKineticPair_smul_right (a : ℂ) (v w : ColumnSpace' S n) :
    twoHoleKineticPair v (a • w) = a*twoHoleKineticPair v w := by
  simp only [twoHoleKineticPair,twoHoleSlice_smul,sectorKin_smul_right, ← Finset.mul_sum,tsum_mul_left]

end ThermalCrystals.Ground
