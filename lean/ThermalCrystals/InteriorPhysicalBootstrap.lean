import ThermalCrystals.GridEnergyDensityCubic
import ThermalCrystals.GridSelectedPositivePotential
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Cubic residual control from the physical orbitals of one grid ensemble. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientThermal
open ThermalCrystals.Hydrodynamic
variable {L : Lattice} {v ρ lap : Cell → ℝ} {G : ℕ} {β μ : ℝ}
local notation "J" => Fin 3 → Fin G

private theorem cubic_series (F : ℕ → Cell → ℝ) (hf : ∀ n, MemLp (F n) 3 μcell)
    (hs : Summable fun n => lpNorm (F n) 3 μcell) :
    MemLp (fun x => ∑' n, F n x) 3 μcell ∧
    lpNorm (fun x => ∑' n, F n x) 3 μcell ≤ ∑' n, lpNorm (F n) 3 μcell := by
  let : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let X n := (hf n).toLp (F n)
  have hn n : ‖X n‖ = lpNorm (F n) 3 μcell := Lp.norm_toLp _ _
  have hN : Summable fun n => ‖X n‖ := hs.congr fun n => (hn n).symm
  have he : (fun x => (∑' n, X n) x) =ᵐ[μcell] fun x => ∑' n, F n x := by
    filter_upwards [Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hN),
      ae_all_iff.mpr fun n => (hf n).coeFn_toLp] with x hx hx'
    exact hx.trans (tsum_congr fun n => hx' n)
  refine ⟨(Lp.memLp _).ae_eq he,?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he]
  change ‖∑' n, X n‖ ≤ _
  simpa only [hn] using norm_tsum_le_tsum_norm hN

private theorem cubic_scale (c : ℝ) (hc : 0 ≤ c) (f : Cell → ℝ) :
    lpNorm (c • f) 3 μcell = c * lpNorm f 3 μcell := by
  rw [lpNorm_const_smul]
  change ‖c‖ * _ = _
  rw [Real.norm_of_nonneg hc]

/-- The thermal mean of the squared componentwise physical L⁶ gradients. The
mesh weight is G⁻³ and the kinetic-energy convention contributes the factor 1/2. -/
def gradientSixMoment (R : GridFDRep L β μ v ρ G) : ℝ :=
  (1/2 : ℝ) * ∑ a, moment R (fun j n => lpNorm (orbitalGrad R j n a : Cell → ℂ) 6 μcell ^ 2)

/-- An occupation-weighted L⁶ gradient estimate yields a cubic norm estimate for
the true kinetic density. The orbitals and the derivative moment use the same R. -/
theorem kineticDensity_L3_of_gradientSixMoment (R : GridFDRep L β μ v ρ G)
    (hD : ∀ a j n, MemLp (orbitalGrad R j n a : Cell → ℂ) 6 μcell)
    (hs : ∀ a j, Summable fun n => weight R j n *
      lpNorm (orbitalGrad R j n a : Cell → ℂ) 6 μcell ^ 2) :
    MemLp (kineticDensity R) 3 μcell ∧ lpNorm (kineticDensity R) 3 μcell ≤ gradientSixMoment R := by
  let F a j n (x : Cell) := weight R j n * ‖orbitalGrad R j n a x‖^2
  let U a j (x : Cell) := ∑' n, F a j n x
  let d a j n := lpNorm (orbitalGrad R j n a : Cell → ℂ) 6 μcell ^ 2
  have h6 : (2:ℝ≥0∞)*3 = 6 := by norm_num
  have hw a j n : MemLp (F a j n) 3 μcell := by
    apply MemLp.const_mul
    apply memLp_norm_squared
    rw [h6]; exact hD a j n
  have hw' a j n : lpNorm (F a j n) 3 μcell = weight R j n * d a j n := by
    change lpNorm ((weight R j n) • (fun x => ‖orbitalGrad R j n a x‖^2)) 3 μcell = _
    rw [cubic_scale _ (fd_pos _ _ _).le, ← toReal_eLpNorm,
      eLpNorm_norm_squared (hD a j n).aestronglyMeasurable, h6, ENNReal.toReal_pow]
    rfl
  have hu a j : MemLp (U a j) 3 μcell ∧
      lpNorm (U a j) 3 μcell ≤ ∑' n, weight R j n * d a j n := by
    have hh := cubic_series (F a j) (hw a j) ((hs a j).congr fun n => (hw' a j n).symm)
    simpa only [hw'] using hh
  have he a : kineticComponent R a =
      (1/2 : ℝ) • (((G:ℝ)^3)⁻¹ • ∑ j : J, U a j) := by
    ext x; simp [kineticComponent,moment,U,F,weight,Finset.sum_apply]
  have hc a : MemLp (kineticComponent R a) 3 μcell := by
    rw [he]; exact ((memLp_finsetSum' Finset.univ fun j _ => (hu a j).1).const_smul _).const_smul _
  have hb a : lpNorm (kineticComponent R a) 3 μcell ≤ (1/2 : ℝ)*moment R (d a) := by
    rw [he,cubic_scale _ (by norm_num),cubic_scale _ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (lpNorm_sum_le (fun j _ => (hu a j).1) (by norm_num)).trans
      (Finset.sum_le_sum fun j _ => (hu a j).2)
  have ht : kineticDensity R = ∑ a, kineticComponent R a := by ext x; simp [kineticDensity]
  rw [ht]
  refine ⟨memLp_finsetSum' Finset.univ fun a _ => hc a,?_⟩
  apply (lpNorm_sum_le (fun a _ => hc a) (by norm_num)).trans
  exact (Finset.sum_le_sum fun a _ => hb a).trans_eq (by simp [gradientSixMoment,d,Finset.mul_sum])

private theorem signed_energy_floor (R : GridFDRep L β μ v ρ G) {B : ℝ}
    (hfloor : ∀ j n, -B ≤ energy R j n)
    (hs : ∀ᵐ x ∂μcell, ∀ j : J, Summable fun n =>
      weight R j n * energy R j n * ‖(R.E (gridPoint G j)).φ n x‖^2) :
    ∀ᵐ x ∂μcell, -B*(L.vol*ρ x) ≤ energyDensity R x := by
  filter_upwards [hs,R.density] with x hx hd
  rw [hd]
  unfold energyDensity
  calc
    _ = ((G:ℝ)^3)⁻¹ * ∑ j : J, -B*fibreDensity β μ (R.E (gridPoint G j)) x := by
      rw [← Finset.mul_sum]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      unfold fibreDensity
      rw [← (R.summable j x).tsum_mul_left]
      apply ((R.summable j x).mul_left (-B)).tsum_le_tsum _ (hx j)
      intro n
      have h := mul_le_mul_of_nonneg_right (hfloor j n)
        (mul_nonneg (fd_pos β μ (energy R j n)).le (sq_nonneg ‖(R.E (gridPoint G j)).φ n x‖))
      simpa only [mul_comm,mul_left_comm,mul_assoc,weight,energy] using h

/-- The selected potential's physical residual in L³. Its kinetic contribution
uses the squared L⁶-gradient moment; its signed spectral contribution uses the
third positive occupied moment and a common lower spectral floor. -/
theorem potential_residual_L3_of_gradientSixMoment (R : GridFDRep L β μ v ρ G)
    (hG : 0 < G) {m M B C₃ : ℝ} (hm : 0 < m) (hM : 0 < M) (hB : 0 ≤ B)
    (hf : ∀ᵐ x ∂μcell, m ≤ ρ x) (hub : ∀ᵐ x ∂μcell, ρ x ≤ M)
    (hv : Integrable v μcell) (hlap : IsLaplacian L ρ lap)
    (hfloor : ∀ j n, -B ≤ energy R j n)
    (hs₁ : ∀ j, Summable fun n => weight R j n * |energy R j n|)
    (hs₂ : ∀ j, Summable fun n => weight R j n * (max (energy R j n) 0)^2)
    (hs₃ : ∀ j, Summable fun n => weight R j n * (max (energy R j n) 0)^3)
    (hC : moment R (fun j n => (max (energy R j n) 0)^3) ≤ C₃)
    (hD : ∀ a j n, MemLp (orbitalGrad R j n a : Cell → ℂ) 6 μcell)
    (hsD : ∀ a j, Summable fun n => weight R j n *
      lpNorm (orbitalGrad R j n a : Cell → ℂ) 6 μcell ^ 2) :
    MemLp (fun x => v x - lap x / (4*ρ x)) 3 μcell ∧
    eLpNorm (fun x => v x - lap x / (4*ρ x)) 3 μcell ≤
      ENNReal.ofReal (1/(L.vol*m)) * (ENNReal.ofReal (B*(L.vol*M)) +
      ENNReal.ofReal (((L.vol*M)^2*C₃)^(1/3 : ℝ)) + ENNReal.ofReal (gradientSixMoment R)) := by
  have hV := vol_pos L
  have hS : ∀ᵐ x ∂μcell, ∀ j : J, Summable fun n =>
      weight R j n * energy R j n * ‖(R.E (gridPoint G j)).φ n x‖^2 := by
    apply ae_all_iff.mpr
    intro j
    have hj := (grid_orbital_L1Series R hG hlap.1 hub hv hs₁ j).2.1
    exact (mode_series _ hj.1 hj.2).1.mono fun _ hx => hx.of_norm
  have hplus := energyDensity_pos_le_positiveEnergyDensity R hs₂ hS
  have hminus := signed_energy_floor R hfloor hS
  have hraw := positiveEnergyDensity_Lp_of_third_moment R hM hub hs₃ hC (r := 3) le_rfl
  norm_num only [ENNReal.ofReal_ofNat] at hraw
  let c := B*(L.vol*M)
  have hc : 0 ≤ c := mul_nonneg hB (mul_nonneg hV.le hM.le)
  let F := (fun _ : Cell => c) + positiveEnergyDensity R
  have hF : MemLp F 3 μcell := (memLp_const c).add hraw.1
  have hbound : ∀ᵐ x ∂μcell, ‖energyDensity R x‖ ≤ F x := by
    filter_upwards [hplus,hminus,hub] with x hp hn hu
    have hpos := (le_max_right _ _).trans hp
    have hm' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hV.le) hB
    change ‖energyDensity R x‖ ≤ c + positiveEnergyDensity R x
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · dsimp [c] at *; linarith
    · linarith [(le_max_left _ _).trans hp]
  have hEm := (grid_density_potential_identity R hG hlap.1 hub hv hs₁ hlap).1.aestronglyMeasurable
  have hE := hF.mono' hEm hbound
  have hEn : eLpNorm (energyDensity R) 3 μcell ≤ ENNReal.ofReal c +
      ENNReal.ofReal (((L.vol*M)^2*C₃)^(1/3 : ℝ)) := by
    apply (eLpNorm_mono_ae_real hEm hbound).trans
    apply (eLpNorm_add_le (by norm_num : 1 ≤ (3 : ℝ≥0∞))).trans
    apply add_le_add _ hraw.2
    rw [eLpNorm_const (c := c) (p := 3) (μ := μcell) (by norm_num) (IsProbabilityMeasure.ne_zero μcell)]
    simp [Real.eNorm_eq_ofReal hc]
  have hT := kineticDensity_L3_of_gradientSixMoment R hD hsD
  have hid := grid_potential_residual R hG hm hlap.1 hf hub hv hs₁ hlap
  have hdiv := memLp_div_pos_density (mul_pos hV hm) (hlap.1.aestronglyMeasurable.const_mul L.vol)
    (hf.mono fun _ h => mul_le_mul_of_nonneg_left h hV.le) (hE.sub hT.1)
  refine ⟨hdiv.1.ae_eq hid.symm,?_⟩
  rw [eLpNorm_congr_ae hid]
  apply hdiv.2.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (eLpNorm_sub_le (by norm_num : 1 ≤ (3 : ℝ≥0∞))).trans
  exact add_le_add hEn ((ofReal_lpNorm hT.1).symm.le.trans (ENNReal.ofReal_le_ofReal hT.2))

private theorem grid_series_comparison (P Q : J → ℕ → ℝ) {c : ℝ} (hP : ∀ j n, 0 ≤ P j n)
    (hPQ : ∀ j n, P j n ≤ c * Q j n) (hQ : ∀ j, Summable (Q j)) :
    (∀ j, Summable (P j)) ∧ ((G:ℝ)^3)⁻¹*(∑ j : J, ∑' n, P j n) ≤
      c*(((G:ℝ)^3)⁻¹*(∑ j : J, ∑' n, Q j n)) := by
  have h j := Summable.of_nonneg_of_le (hP j) (hPQ j) ((hQ j).mul_left c)
  refine ⟨h,?_⟩
  calc
    _ ≤ ((G:ℝ)^3)⁻¹ * ∑ j : J, c * ∑' n, Q j n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      exact ((h j).tsum_le_tsum (hPQ j) ((hQ j).mul_left c)).trans_eq (tsum_mul_left ..)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- One cubic residual bound for every centered mesh. The sole orbital input
besides membership in L⁶ is a polynomial bound on the squared L⁶ gradients.
The occupation q-moment controls the spectral and derivative series together. -/
theorem potential_residual_L3_of_polynomial_gradients (L : Lattice) {β q B m M A N : ℝ}
    (hβ : 0 < β) (hq : q < 1) (hB : 0 ≤ B) (hm : 0 < m) (hM : 0 < M) (hA : 0 ≤ A)
    (k : ℕ) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ {v ρ lap : Cell → ℝ} {G : ℕ} (R : GridFDRep L β 0 v ρ G),
      0 < G → (∀ᵐ x ∂μcell, m ≤ ρ x) → (∀ᵐ x ∂μcell, ρ x ≤ M) →
      Integrable v μcell → IsLaplacian L ρ lap → (∀ j n, -B ≤ energy R j n) →
      (∀ j, Summable fun n => (weight R j n)^q) →
      ((G:ℝ)^3)⁻¹*(∑ j : Fin 3 → Fin G, ∑' n, (weight R j n)^q) ≤ N →
      (∀ a j n, MemLp (orbitalGrad R j n a : Cell → ℂ) 6 μcell) →
      (∀ a j n, lpNorm (orbitalGrad R j n a : Cell → ℂ) 6 μcell ^ 2 ≤ A*(1+|energy R j n|)^k) →
      MemLp (fun x => v x - lap x/(4*ρ x)) 3 μcell ∧
      eLpNorm (fun x => v x - lap x/(4*ρ x)) 3 μcell ≤ K := by
  obtain ⟨C₂,_,h₂⟩ := BottomLower.fd_positive_moment_bound hβ hq (r := 2) (by norm_num)
  obtain ⟨C₃,hC₃,h₃⟩ := BottomLower.fd_positive_moment_bound hβ hq (r := (3:ℕ)) (by norm_num)
  obtain ⟨C,_,hk⟩ := shifted_moment_of_grid_occupation hβ hq hB k
  let T := (1/2 : ℝ) * (3 * (A*(C*N)))
  refine ⟨ENNReal.ofReal (1/(L.vol*m)) * (ENNReal.ofReal (B*(L.vol*M)) +
    ENNReal.ofReal (((L.vol*M)^2*(C₃*N))^(1/3 : ℝ)) + ENNReal.ofReal T),by finiteness,?_⟩
  intro v ρ lap G R hG hf hub hv hlap hfloor hqsum havg hD hp
  let Q j n := (weight R j n)^q
  let e j n := energy R j n
  have hpos (j : Fin 3 → Fin G) (n : ℕ) := (fd_pos β 0 (e j n)).le
  have H₂ := grid_series_comparison (fun j n => weight R j n*(max (e j n) 0)^2) Q (c := C₂)
    (fun j n => mul_nonneg (hpos j n) (sq_nonneg _))
    (fun j n => by simpa only [Real.rpow_two] using h₂ (e j n)) hqsum
  have H₃ := grid_series_comparison (fun j n => weight R j n*(max (e j n) 0)^3) Q (c := C₃)
    (fun j n => mul_nonneg (hpos j n) (pow_nonneg (le_max_right _ _) _))
    (fun j n => by simpa only [Real.rpow_natCast] using h₃ (e j n)) hqsum
  have hspec := hk R (u := 0) (by simpa using hB) hfloor hqsum havg
  simp only [sub_zero] at hspec
  let d a j n := lpNorm (orbitalGrad R j n a : Cell → ℂ) 6 μcell ^ 2
  have HD a := grid_series_comparison (fun j n => weight R j n*d a j n)
    (fun j n => weight R j n*(1+|e j n|)^k) (c := A)
    (fun j n => mul_nonneg (hpos j n) (sq_nonneg _))
    (fun j n => (mul_le_mul_of_nonneg_left (hp a j n) (hpos j n)).trans_eq (by ring)) hspec.1
  have Hb a : moment R (d a) ≤ A*(C*N) := (HD a).2.trans (mul_le_mul_of_nonneg_left hspec.2 hA)
  have hkin : gradientSixMoment R ≤ T := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Finset.sum_le_sum fun a _ => Hb a).trans_eq (by simp)
  have HH := potential_residual_L3_of_gradientSixMoment R hG hm hM hB hf hub hv hlap hfloor
    (absolute_first_moment_of_occupation R hβ hq hB hfloor hqsum) H₂.1 H₃.1
    (H₃.2.trans (mul_le_mul_of_nonneg_left havg hC₃)) hD (fun a => (HD a).1)
  refine ⟨HH.1,HH.2.trans ?_⟩
  gcongr

end ThermalCrystals.QuotientThermal
