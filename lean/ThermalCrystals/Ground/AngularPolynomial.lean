module

public import ThermalCrystals.Ground.AngularProjection

/-! # Finite angular degree of a polynomial with spectator-operator coefficient -/

@[expose] public noncomputable section
open MeasureTheory Metric Set MvPolynomial Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.ColumnRegularity

theorem sphL2_mem_harmUpTo {D : ℕ} {P : Poly3} (h : P.totalDegree ≤ D) :
    sphL2 P ∈ harmUpTo D := by
  cases D with
  | zero =>
    have hp : P.IsHomogeneous 0 := by
      rw [← totalDegree_zero_iff_isHomogeneous]
      exact Nat.eq_zero_of_le_zero h
    exact Submodule.mem_map_of_mem (f := sphL2)
      (mem_harmSpace.mpr ⟨hp, polyLap_eq_zero_of_lt_two (by decide : 0 < 2) hp⟩)
  | succ D =>
    rw [(harmUpTo_eq_polyL2 D).1]
    exact Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).mpr h)

/-- A polynomial of total degree at most p times a degree-d spherical harmonic has
zero coefficient in each degree strictly above p+d. Includes degree zero. -/
theorem integral_Yk_polynomial_Yk {p d : ℕ} (P : Poly3) (hP : P.totalDegree ≤ p)
    (e : SphIdx) (i : Fin (2*d+1)) (he : p+d < e.1) :
    (∫ ω : sphere (0 : Phys) 1, Yk e ω * peval P ω * Yk ⟨d,i⟩ ω ∂sphMeasure) = 0 := by
  let q := P * sphHarmPoly d i
  have hq : sphL2 q ∈ harmUpTo (p+d) :=
    sphL2_mem_harmUpTo ((totalDegree_mul _ _).trans (Nat.add_le_add hP
      (isHomogeneous_sphHarmPoly d i).totalDegree_le))
  have hv := (Submodule.isOrtho_iff_inner_eq.mp (harmUpTo_isOrtho (p+d) e.1 he))
    _ hq _ (sphHarmLp_mem e.1 e.2)
  rw [←sphL2_sphHarmPoly, inner_sphL2] at hv
  convert hv using 1
  apply integral_congr_ae
  filter_upwards with ω
  simp only [q, peval_mul, Yk, sphHarm]
  ring

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K]

/-- At every positive radius, applying a bounded spectator operator and multiplying by a
degree-p homogeneous polynomial to the degree-d partial wave has no high coefficient.
The operator can take values in the spectator form dual. -/
theorem polynomial_operator_partialWave {p d : ℕ} (P : Poly3) (hP : P.IsHomogeneous p)
    (A : Q →L[ℂ] K) (u : Phys → Q) (e : SphIdx) (he : p+d < e.1) {r : ℝ} (hr : 0 < r) :
    (∫ ω : sphere (0 : Phys) 1, (Yk e ω * peval P (r • (ω : Phys))) •
      A (partialWave d u (r • (ω : Phys))) ∂sphMeasure) = 0 := by
  let a (i : Fin (2*d+1)) := A (angCoeff ⟨d,i⟩ u r)
  let c (i : Fin (2*d+1)) (ω : sphere (0 : Phys) 1) :=
    Yk e ω * peval P ω * Yk ⟨d,i⟩ ω
  have hz (i : Fin (2*d+1)) : ∫ ω, c i ω ∂sphMeasure = 0 :=
    integral_Yk_polynomial_Yk P hP.totalDegree_le e i he
  have hc (i : Fin (2*d+1)) : Continuous (c i) :=
    (((continuous_Yk e).comp continuous_subtype_val).mul
      ((continuous_peval P).comp continuous_subtype_val)).mul ((continuous_Yk _).comp continuous_subtype_val)
  have hm (i : Fin (2*d+1)) :
      Integrable (fun ω => c i ω • (r^p • a i)) sphMeasure :=
    ((hc i).smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA (s : ℝ) (v : Q) : A (s • v) = s • A v := (A.restrictScalars ℝ).map_smul s v
  calc _ = ∫ ω : sphere (0 : Phys) 1, ∑ i, c i ω • (r^p • a i) ∂sphMeasure := by
         apply integral_congr_ae
         filter_upwards with ω
         rw [partialWave_smul_sphere d u hr ω, map_sum, Finset.smul_sum, peval_smul hP]
         apply Finset.sum_congr rfl
         intro i _
         rw [hA]
         simp only [a, c, smul_smul]
         congr 1
         ring
       _ = 0 := by simp only [integral_finsetSum _ (fun i _ => hm i), integral_smul_const, hz,
                               zero_smul, Finset.sum_const_zero]

/-- A L² section with vanishing projections in degrees at least k is killed by
the high angular projector. -/
theorem angularTail_eq_zero_of_high_modes {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace B] [TopologicalSpace.SeparableSpace B] (k : ℕ) (v : Lp B 2 (volume : Measure Phys))
    (h : ∀ d, k ≤ d → angularProj d v = 0) : angularTail k v = 0 := by
  have hall (d : ℕ) : angularProj d (angularTail k v) = 0 := by
    rw [angularProj_angularTail]
    split_ifs with hd
    · rfl
    · exact h d (Nat.le_of_not_lt hd)
  have ht := tendsto_sum_angularProj (angularTail k v)
  simp only [hall,Finset.sum_const_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The L² high projection annihilates a homogeneous scalar polynomial times a
spectator operator acting on the degree-d projection. The L² condition permits
arbitrarily growing homogeneous polynomials on the full space, such as chart Taylor terms. -/
theorem angularTail_polynomial_angularProj {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace B] [TopologicalSpace.SeparableSpace B] [CompleteSpace Q]
    {p d k : ℕ} (P : Poly3) (hP : P.IsHomogeneous p) (hk : p+d < k)
    (A : Q →L[ℂ] B) (u : Lp Q 2 (volume : Measure Phys))
    (hm : MemLp (fun x : Phys => peval P x • A (angularProj d u x)) 2 (volume : Measure Phys)) :
    angularTail k (hm.toLp _) = 0 := by
  apply angularTail_eq_zero_of_high_modes
  intro e he
  let v := fun x : Phys => peval P x • A (partialWave d u x)
  have hab : hm.toLp _ =ᵐ[(volume : Measure Phys)] v := hm.coeFn_toLp.trans <|
    (coeFn_angularProj d u).mono fun x hx => by dsimp [v]; rw [hx]
  have hh (i : Fin (2*e+1)) {r : ℝ} (hr : 0 < r) : angCoeff ⟨e,i⟩ v r = 0 := by
    have key := polynomial_operator_partialWave P hP A (fun x => u x) ⟨e,i⟩ (hk.trans_le he) hr
    simpa only [angCoeff,v,smul_smul] using key
  apply Lp.ext
  have hz := (coeFn_angularProj e (hm.toLp _)).trans (partialWave_congr_ae e hab)
  refine hz.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero B 2 (volume : Measure Phys)).symm)
  filter_upwards [volume.ae_ne (0 : Phys)] with x hx
  simp only [partialWave, hh _ (norm_pos_iff.mpr hx), smul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- The tail is self-adjoint on the full physical space. -/
theorem inner_angularTail_left {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace B] (k : ℕ) (u v : Lp B 2 (volume : Measure Phys)) :
    ⟪angularTail k u, v⟫_ℂ = ⟪u, angularTail k v⟫_ℂ := by
  simp only [angularTail, sub_apply, one_apply_eq_self,
    sum_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    inner_angularProj_left]

end ThermalCrystals.Ground.ColumnRegularity
