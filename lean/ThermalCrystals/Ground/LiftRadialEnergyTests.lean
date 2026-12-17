import ThermalCrystals.Ground.LiftPuncturedTests
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Recovering the full compact radial test space in a lifted chart -/

noncomputable section
open MeasureTheory Set Metric Filter Function
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

/-- A smooth compact radial test avoiding the origin has a smooth positive-radius
profile compactly supported inside the same chart radius. -/
theorem positive_radial_profile {n : ℕ} (hn : 0<n) (R : ℝ) (φ : Space n → ℝ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (away : 0∉tsupport φ)
    (inside : tsupport φ⊆ball 0 R) (radial : ∀ x y, ‖x‖=‖y‖ → φ x=φ y) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η⊆Ioo 0 R ∧ ∀ x, η ‖x‖=φ x := by
  let K := (fun x : Space n => ‖x‖) '' tsupport φ
  have co : IsCompact K := hc.image continuous_norm
  have sub : K ⊆ Ioo 0 R := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨norm_pos_iff.mpr (fun eq => away (eq ▸ h)),by simpa using inside h⟩
  obtain ⟨δ,dpos,sep⟩ := co.exists_cthickening_subset_open isOpen_Ioo sub
  obtain ⟨b,sb,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞))
    (isOpen_thickening (δ:=δ) (E:=K)) co.isClosed (self_subset_thickening dpos K)
  have ts : tsupport b⊆Ioo 0 R := by
    rw [tsupport,supp]
    exact (closure_thickening_subset_cthickening δ K).trans sep
  have compact : HasCompactSupport b := isCompact_Icc.of_isClosed_subset (isClosed_tsupport b) (ts.trans Ioo_subset_Icc_self)
  let e : Space n := EuclideanSpace.single ⟨0,hn⟩ (1:ℝ)
  have unit : ‖e‖=1 := by simp [e]
  let η := fun r : ℝ => b r*φ (r • e)
  refine ⟨η,sb.mul (hs.comp (contDiff_id.smul contDiff_const)),compact.mul_right,
    tsupport_mul_subset_left.trans ts,?_⟩
  intro x
  have value := radial (‖x‖ • e) x (by rw [norm_smul,unit,Real.norm_of_nonneg (norm_nonneg _),mul_one])
  change b ‖x‖ * φ (‖x‖ • e)=φ x
  rw [value]
  by_cases h : x∈tsupport φ
  · rw [(one _).mp ⟨x,h,rfl⟩,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport h,mul_zero]

/-- A continuous functional of the L² scalar test and its first-derivative
rows which vanishes on annular radial profiles vanishes on compact radial
tests crossing the lifted nucleus. -/
theorem radial_energy_test_extension {n : ℕ} (hn : 2<n) (R : ℝ)
    (L : Column n ℝ →L[ℝ] ℝ) (D : Fin n → Column n ℝ →L[ℝ] ℝ)
    (annular : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η⊆Ioo 0 R →
      L (jetColumn (fun x => η ‖x‖))+
        ∑ i, D i (jetColumn (fun x => fderiv ℝ (fun z : Space n => η ‖z‖) x (EuclideanSpace.single i 1)))=0)
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (inside : tsupport φ⊆ball 0 R) (rad : ∀ x y, ‖x‖=‖y‖ → φ x=φ y) :
    L (jetColumn φ) + ∑ i, D i (jetColumn (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)))=0 := by
  obtain ⟨s,supp,radial,sv,sg⟩ := punctured_test_approximation hn φ hs hc
  have vanish (m : ℕ) :
      L (jetColumn (⇑(s m)))+ ∑ i, D i (jetColumn (fun x => fderiv ℝ (⇑(s m)) x (EuclideanSpace.single i 1)))=0 := by
    obtain ⟨η,smooth,compact,small,e⟩ := positive_radial_profile (by omega : 0<n) R (⇑(s m)) (s m).contDiff
      (s m).hasCompactSupport (supp m).2 ((supp m).1.trans inside) (fun x y eq => radial m x y eq (rad x y eq))
    have h := annular η smooth compact small
    rwa [show (fun x : Space n => η ‖x‖)=⇑(s m) from funext e] at h
  have lim := (L.continuous.continuousAt.tendsto.comp sv).add
    (tendsto_finsetSum Finset.univ (fun i _ => (D i).continuous.continuousAt.tendsto.comp (sg (EuclideanSpace.single i 1))))
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr (fun m => (vanish m).symm))

end ThermalCrystals.Ground.LiftRegularity
