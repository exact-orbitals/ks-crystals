import ThermalCrystals.Ground.CoolingZoneFields
import ThermalCrystals.ContinuumTargetKineticCubic

/-!
# Fixed-target cooling bound from polynomial orbital bounds

Polynomial `L^∞` bounds on
the orbitals and `L⁶` bounds on their covariant gradients, summed over the bands with Fermi
weights, give `e ∈ L^∞` and `τ ∈ L³`, hence the cubic residual and the L² potential bounds.

* `CoolingOrbitalBounds A n`: beyond some inverse temperature, every actual Bloch orbital of
  every exact zero-gauge representation of `n`, at every zone point, has essential supremum
  and covariant-gradient L⁶ norm at most `P (1 + |ε|)^k`, with `P, k` independent of β, of
  the potential, of the zone point and of the band.
* `energyFibre_norm_le`, `kineticFibre_cubic_le`: the per-fibre band sums.
* `fixedTargetCoolingBound_of_orbital_bounds`: `CoolingOrbitalBounds A n` implies
  `FixedTargetCoolingBound A n g` for a continuous target with a positive floor and an L²
  Laplacian `g`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.Ground
open ContinuumTarget ForwardRegularity ThermalCrystals.Quotient

local notation "V" => Lp ℝ 2 μcell

attribute [local instance] Measure.Subtype.measureSpace
private local instance : IsProbabilityMeasure (volume : Measure BZ) :=
  ⟨(Measure.Subtype.volume_univ measurableSet_BZ.nullMeasurableSet).trans volume_BZ⟩
private local instance : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
private local instance : IsProbabilityMeasure μcell := by unfold μcell; infer_instance

/-- Cooling-uniform polynomial bounds on every actual Bloch orbital of every exact zero-gauge
representation of the target `n`: essential supremum and covariant-gradient L⁶ norm. -/
def CoolingOrbitalBounds (A : Lattice) (n : Cell → ℝ) : Prop :=
  ∃ β₀ > (0:ℝ), ∃ P ≥ (0:ℝ), ∃ k : ℕ, ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V)
    (B : BlochFDRep A β 0 v n), ∀ κ ∈ BZ, ∀ i,
    (∀ᵐ x ∂μcell, ‖(B.E κ).φ i x‖ ≤ P * (1 + |(B.E κ).ε i|)^k) ∧
    ∀ a, eLpNorm (covGrad A κ ((B.E κ).eigen i).1.1 a : Cell → ℂ) 6 μcell ≤
      ENNReal.ofReal (P * (1 + |(B.E κ).ε i|)^k)

/-- A continuous representative of an essentially bounded function is bounded everywhere. -/
theorem continuous_norm_le_of_ae {F : C(Cell, ℂ)} {φ : Cell → ℂ} (hF : (F : Cell → ℂ) =ᵐ[μcell] φ)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ᵐ x ∂μcell, ‖φ x‖ ≤ R) : ‖F‖ ≤ R := by
  refine (ContinuousMap.norm_le _ hR).mpr fun x => ?_
  have hall : ∀ᵐ x ∂μcell, ‖F x‖ ≤ R := by
    filter_upwards [hF, h] with y h1 h2
    rw [h1]; exact h2
  by_contra hx
  have hopen : IsOpen {y | R < ‖F y‖} := isOpen_lt continuous_const F.continuous.norm
  have hzero : μcell {y | R < ‖F y‖} = 0 := by
    rw [← ae_iff.mp hall]; congr 1; ext y; simp
  have := (hopen.measure_eq_zero_iff μcell).mp hzero
  exact (Set.eq_empty_iff_forall_notMem.mp this) x (lt_of_not_ge hx)

/-- The sup norm of one energy fibre from polynomial orbital bounds. -/
theorem energyFibre_norm_le {L : Lattice} {β : ℝ} (hβ : 0 < β) {v : Cell → ℝ}
    (hv : MemLp v 2 μcell) (κ : BZ) (E : Eigenbasis L v κ.val) {P : ℝ} (hP : 0 ≤ P) {k : ℕ}
    (hbd : ∀ i, ∀ᵐ x ∂μcell, ‖E.φ i x‖ ≤ P * (1 + |E.ε i|)^k)
    (hs : Summable fun i => fd β 0 (E.ε i) * (1 + |E.ε i|)^(2*k+1)) :
    ‖energyFibre E β 0‖ ≤ P^2 * ∑' i, fd β 0 (E.ε i) * (1 + |E.ε i|)^(2*k+1) := by
  obtain ⟨_,_,ho⟩ := continuousOrbital_ball L (lpNorm_nonneg (f:=v) (p:=2) (μ:=μcell))
  have hsum := (fibreOrbital_sums (μ := 0) hβ hv κ E).2
  rw [← hsum.tsum_eq]
  refine tsum_of_norm_bounded (hs.hasSum.mul_left (P^2)) fun i => ?_
  have hq : 0 ≤ 1 + |E.ε i| := by positivity
  have hc : ‖continuousOrbital E i‖ ≤ P * (1 + |E.ε i|)^k :=
    continuous_norm_le_of_ae (ho hv le_rfl κ E i).1 (by positivity) (hbd i)
  have hsq : ‖orbitalSquare (continuousOrbital E i)‖ ≤ (P * (1 + |E.ε i|)^k)^2 := by
    apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
    intro x
    change ‖‖continuousOrbital E i x‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (((continuousOrbital E i).norm_coe_le_norm x).trans hc) 2
  have hf := (fd_pos β 0 (E.ε i)).le
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  calc |E.ε i| * fd β 0 (E.ε i) * ‖orbitalSquare (continuousOrbital E i)‖
      ≤ (1 + |E.ε i|) * fd β 0 (E.ε i) * (P * (1 + |E.ε i|)^k)^2 := by
        apply mul_le_mul _ hsq (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hf
    _ = P^2 * (fd β 0 (E.ε i) * (1 + |E.ε i|)^(2*k+1)) := by ring

/-- The L³ norm of one kinetic fibre from polynomial L⁶ bounds on the covariant gradients. -/
theorem kineticFibre_cubic_le {L : Lattice} {β : ℝ} (hβ : 0 < β) (v : V) (κ : BZ)
    (E : Eigenbasis L v κ.val) {P : ℝ} (hP : 0 ≤ P) {k : ℕ}
    (hgrad : ∀ i a, eLpNorm (covGrad L κ.val (E.eigen i).1.1 a : Cell → ℂ) 6 μcell ≤
      ENNReal.ofReal (P * (1 + |E.ε i|)^k))
    (hs : Summable fun i => fd β 0 (E.ε i) * (1 + |E.ε i|)^(2*k+1)) :
    eLpNorm (kineticFibre E β 0 : Cell → ℝ) 3 μcell ≤
      ENNReal.ofReal ((1/2:ℝ) * (3 * (P^2 * ∑' i, fd β 0 (E.ε i) * (1 + |E.ε i|)^(2*k+1)))) := by
  let G i a := (covGrad L κ.val (E.eigen i).1.1 a : Cell → ℂ)
  let w i := fd β 0 (E.ε i)
  let q i := (1 + |E.ε i|)^(2*k+1)
  let M := ∑' i, w i * q i
  have hw i : 0 ≤ w i := (fd_pos ..).le
  let A (a : Fin 3) (x : Cell) := ∑' i, w i*‖G i a x‖^2
  have component (a : Fin 3) : MemLp (A a) 3 μcell ∧ lpNorm (A a) 3 μcell ≤ P^2*M := by
    have e i : MemLp (G i a) 6 μcell :=
      (hgrad i a).trans_lt ENNReal.ofReal_lt_top
    have b i : lpNorm (G i a) 6 μcell ^ 2 ≤ P^2 * q i := by
      have h1 : lpNorm (G i a) 6 μcell ≤ P * (1 + |E.ε i|)^k := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_lpNorm (e i)]
        exact hgrad i a
      have h2 := pow_le_pow_left₀ lpNorm_nonneg h1 2
      refine h2.trans ?_
      have ht : 1 ≤ 1 + |E.ε i| := by linarith [abs_nonneg (E.ε i)]
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (sq_nonneg P)
    have maj i : w i*(lpNorm (G i a) 6 μcell)^2 ≤ P^2*(w i*q i) :=
      (mul_le_mul_of_nonneg_left (b i) (hw i)).trans_eq (by ring)
    have s := Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) maj
      (hs.mul_left (P^2))
    obtain ⟨hA,nh⟩ := cubic_kinetic_series hw (fun i => e i) s
    refine ⟨hA,nh.trans ?_⟩
    exact (s.tsum_le_tsum maj (hs.mul_left (P^2))).trans_eq (tsum_mul_left (a:=P^2))
  have hs' : MemLp (∑ a : Fin 3, A a) 3 μcell :=
    memLp_finsetSum' Finset.univ (fun a _ => (component a).1)
  have rep : (kineticFibre E β 0 : Cell → ℝ) =ᵐ[μcell] (1/2:ℝ) • ∑ a : Fin 3, A a := by
    filter_upwards [kineticFibre_ae (μ:=0) hβ E] with x hx
    simpa only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,A,G,w] using hx
  rw [eLpNorm_congr_ae rep,← ofReal_lpNorm (hs'.const_smul _),lpNorm_const_smul,coe_nnNorm,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (lpNorm_sum_le (fun a _ => (component a).1) (by norm_num)).trans
    ((Finset.sum_le_sum fun a _ => (component a).2).trans_eq (by simp [M, w, q]))

/-- **Reduction of the cooling bound to polynomial orbital bounds.** For a continuous target
with a positive floor and an L² Laplacian, cooling-uniform polynomial bounds on the actual
orbitals and their covariant gradients give the β-uniform L² bound on the potentials and
L³ bound on their residuals. -/
theorem fixedTargetCoolingBound_of_orbital_bounds (A : Lattice) {n g : Cell → ℝ}
    (hn : Continuous n) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) (hob : CoolingOrbitalBounds A n) :
    FixedTargetCoolingBound A n g := by
  obtain ⟨β₀,hβ₀,P,hP,k,hbd⟩ := hob
  obtain ⟨x₀,-,hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hn.continuousOn
  let M := n x₀
  have box (x : Cell) : m ≤ n x ∧ n x ≤ M := ⟨floor x, hx₀ (mem_univ x)⟩
  let K := (eLpNorm g 2 μcell).toReal
  have hK : eLpNorm g 2 μcell ≤ ENNReal.ofReal K := by rw [ENNReal.ofReal_toReal hg.ne]
  obtain ⟨C,hC,mom⟩ := cooling_moment_majorant A (M:=M) (K:=K) hβ₀ hm (2*k+1)
  have hvol : 0 < A.vol := vol_pos A
  let T := A.vol⁻¹ * (2 * (P^2 * C))
  refine fixedTargetCoolingBound_of_zone_fields A hn.aestronglyMeasurable hm floor lap hg
    ⟨β₀,hβ₀,T,fun {β} hβ v B => ?_⟩
  have hβ' := hβ₀.trans_le hβ
  obtain ⟨G,hGi,hGC,hG0,hGs⟩ := mom hβ (Lp.memLp v) lap box hK B
  have hGsub : Integrable (fun κ : BZ => G κ.val) (volume : Measure BZ) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_BZ).mp hGi
  have hGint : (∫ κ : BZ, G κ.val) ≤ C := by
    have := integral_subtype_comap (μ := volume) measurableSet_BZ G
    exact (le_of_eq this).trans hGC
  have hPC : 0 ≤ P^2 * C := by positivity
  constructor
  · -- kinetic field
    let F := fun κ : BZ => kineticFibre (B.E κ.val) β 0
    let Kf := fun κ : BZ => (1/2:ℝ) * (3 * (P^2 * G κ.val))
    have hF : Integrable F (volume : Measure BZ) := integrable_kinetic_fibre (μ:=0) hβ' v _
    have hKf : Integrable Kf (volume : Measure BZ) := (hGsub.const_mul (P^2)).const_mul 3
      |>.const_mul (1/2)
    have hb : ∀ᵐ κ ∂(volume : Measure BZ), eLpNorm (F κ : Cell → ℝ) 3 μcell ≤
        ENNReal.ofReal (Kf κ) := by
      refine .of_forall fun κ => ?_
      obtain ⟨hsum,hle⟩ := hGs κ.val κ.property
      refine (kineticFibre_cubic_le hβ' v κ (B.E κ.val) hP (fun i a => (hbd hβ v B κ.val
        κ.property i).2 a) hsum).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [Kf]
      gcongr
    have hw := cubic_bound_integral_weighted hF hKf (.of_forall fun κ => by
      dsimp only [Kf]; have := hG0 κ.val; positivity) hb
    have hint : (∫ κ, Kf κ) ≤ 2 * (P^2 * C) := by
      dsimp only [Kf]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
      have := mul_le_mul_of_nonneg_left hGint (sq_nonneg P)
      nlinarith
    change eLpNorm ((A.vol⁻¹ • ∫ κ, F κ : V) : Cell → ℝ) 3 μcell ≤ _
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul,
      Real.eNorm_of_nonneg (inv_nonneg.mpr hvol.le)]
    calc ENNReal.ofReal A.vol⁻¹ * eLpNorm ((∫ κ, F κ : V) : Cell → ℝ) 3 μcell
        ≤ ENNReal.ofReal A.vol⁻¹ * ENNReal.ofReal (2 * (P^2 * C)) :=
          mul_le_mul' le_rfl (hw.trans (ENNReal.ofReal_le_ofReal hint))
      _ = ENNReal.ofReal T := (ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le)).symm
  · -- energy field
    let F := fun κ : BZ => energyFibre (B.E κ.val) β 0
    have hF : Integrable F (volume : Measure BZ) :=
      (integrable_fibre_fields (μ:=0) hβ' (Lp.memLp v) _).2
    have hnorm : ‖physicalZoneField A F‖ ≤ T := by
      have h1 : ‖∫ κ, F κ‖ ≤ ∫ κ : BZ, P^2 * G κ.val := by
        refine norm_integral_le_of_norm_le (hGsub.const_mul _) (.of_forall fun κ => ?_)
        obtain ⟨hsum,hle⟩ := hGs κ.val κ.property
        exact (energyFibre_norm_le hβ' (Lp.memLp v) κ (B.E κ.val) hP
          (fun i => (hbd hβ v B κ.val κ.property i).1) hsum).trans
          (mul_le_mul_of_nonneg_left hle (sq_nonneg P))
      rw [integral_const_mul] at h1
      have h2 : ‖∫ κ, F κ‖ ≤ 2 * (P^2 * C) := by
        have := mul_le_mul_of_nonneg_left hGint (sq_nonneg P)
        nlinarith [norm_nonneg (∫ κ, F κ)]
      unfold physicalZoneField
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvol.le)]
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hvol.le)
    refine (eLpNorm_le_of_ae_bound (physicalZoneField A F).continuous.aestronglyMeasurable
      (.of_forall fun x => ((physicalZoneField A F).norm_coe_le_norm x).trans hnorm)).trans ?_
    simp

end ThermalCrystals.Ground
