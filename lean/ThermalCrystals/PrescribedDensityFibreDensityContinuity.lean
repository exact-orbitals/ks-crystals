module

public import ThermalCrystals.PrescribedDensitySpectralSquare
public import ThermalCrystals.PrescribedDensitySpectralMomentEstimate

/-! Continuity of the density and of the energy density of one Bloch fibre in the potential and
the quasimomentum. The potential converges weakly in `L²` with a common bound, and the convergence
of the densities is uniform on the cell. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
open SpectralLimit ForwardRegularity Uniqueness
local notation "H" => Lp ℂ 2 μcell
local notation "Op" => H →L[ℂ] H

private theorem fibre_approx_ball (L : Lattice) {W : ℝ} (hW : 0 ≤ W) (M : ℝ) :
    ∀ ε > 0, ∃ Q : Finset (Fin 3 → ℤ), ∀ {v : Cell → ℝ}, MemLp v 2 μcell →
      lpNorm v 2 μcell ≤ W → ∀ κ : BZ, ∀ E : Eigenbasis L v κ.val,
      ∀ (a : ℕ → ℝ) (A : Op), (∀ i, A (hilbertBasis E i) = (a i:ℂ) • hilbertBasis E i) →
      Summable (fun i => |a i| * (1+|E.ε i|)^2) → (∑' i, |a i| * (1+|E.ε i|)^2) ≤ M →
      ‖weightedFibre E a-compressedDiagonal Q (fun _ => 1) A‖ < ε := by
  obtain ⟨B,hB,hF⟩ := continuousOrbital_ball L hW
  let b := fourierGraphTail L ∅ * B
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) hB.le
  let t Q := fourierGraphTail L Q * B
  have tlim : Tendsto t atTop (𝓝 0) := by simpa only [zero_mul] using (fourierGraphTail_tendsto L).mul_const B
  have lim : Tendsto (fun Q => (t Q*(2*b + t Q))*M) atTop (𝓝 0) := by
    simpa only [add_zero,zero_mul] using (tlim.mul (tlim.const_add (2*b))).mul_const M
  intro ε hε
  obtain ⟨Q,hs⟩ := (lim.eventually_lt_const hε).exists
  refine ⟨Q,?_⟩
  intro v hv hw κ E a A hA hm hM
  have hf := hF hv hw κ E
  have ht : 0 ≤ t Q := mul_nonneg (Real.sqrt_nonneg _) hB.le
  have bd := weightedFibre_compression_error hb ht (show ∀ i, 0 ≤ 1+|E.ε i| from fun i => by positivity)
    (fun i => by simpa [b,mul_assoc] using (hf i).2.1) Q
    (fun i => by simpa [t,mul_assoc] using (hf i).2.2 Q) hm A hA
  exact (bd.trans (mul_le_mul_of_nonneg_left hM (by positivity))).trans_lt hs

private theorem weightedFibre_joint {L : Lattice} {W M : ℝ} (hW : 0 ≤ W)
    {v : Cell → ℝ} {vs : ℕ → Cell → ℝ} {κs : ℕ → BZ} {κ : BZ}
    (E : ∀ n, Eigenbasis L (vs n) (κs n).val) (F : Eigenbasis L v κ.val)
    (hs : ∀ n, eLpNorm (vs n) 2 μcell ≤ ENNReal.ofReal W) (hv : eLpNorm v 2 μcell ≤ ENNReal.ofReal W)
    (a : ℝ → ℝ) (A : ℕ → Op) (B : Op)
    (hA : ∀ n i, A n (hilbertBasis (E n) i) = (a ((E n).ε i):ℂ) • hilbertBasis (E n) i)
    (hB : ∀ i, B (hilbertBasis F i) = (a (F.ε i):ℂ) • hilbertBasis F i)
    (mom : ∀ {u : Cell → ℝ}, MemLp u 2 μcell → lpNorm u 2 μcell ≤ W → ∀ k : BZ,
      ∀ G : Eigenbasis L u k.val, Summable (fun i => |a (G.ε i)| * (1+|G.ε i|)^2) ∧
        (∑' i, |a (G.ε i)| * (1+|G.ε i|)^2) ≤ M)
    (lim : Tendsto A atTop (𝓝 B)) :
    Tendsto (fun n => weightedFibre (E n) (a ∘ (E n).ε)) atTop (𝓝 (weightedFibre F (a ∘ F.ε))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Q,hQ⟩ := fibre_approx_ball L hW M (ε/3) (by positivity)
  have hQlim := ((continuous_compressedDiagonal Q).tendsto ((fun _ => 1),B)).comp
    ((tendsto_const_nhds (x:=(fun _ => 1))).prodMk_nhds lim)
  have mv : MemLp v 2 μcell := hv.trans_lt ENNReal.ofReal_lt_top
  have ms n : MemLp (vs n) 2 μcell := (hs n).trans_lt ENNReal.ofReal_lt_top
  have bv : lpNorm v 2 μcell ≤ W := by rwa [←ofReal_lpNorm mv, ENNReal.ofReal_le_ofReal_iff hW] at hv
  have bs n : lpNorm (vs n) 2 μcell ≤ W := by
    have h := hs n
    rwa [←ofReal_lpNorm (ms n), ENNReal.ofReal_le_ofReal_iff hW] at h
  have hg := mom mv bv κ F
  have endpt := hQ mv bv κ F _ _ hB hg.1 hg.2
  filter_upwards [Metric.tendsto_nhds.mp hQlim (ε/3) (by positivity)] with n hn
  have he := mom (ms n) (bs n) (κs n) (E n)
  have start := hQ (ms n) (bs n) (κs n) (E n) _ _ (hA n) he.1 he.2
  have ht := dist_triangle4 (weightedFibre (E n) (a ∘ (E n).ε)) (compressedDiagonal Q (fun _ => 1) (A n))
    (compressedDiagonal Q (fun _ => 1) B) (weightedFibre F (a ∘ F.ε))
  change dist (compressedDiagonal Q (fun _ => 1) (A n)) (compressedDiagonal Q (fun _ => 1) B) < _ at hn
  rw [dist_comm (compressedDiagonal Q _ B),dist_eq_norm (weightedFibre F _),
    dist_eq_norm (weightedFibre (E n) _) (compressedDiagonal Q _ _)] at ht
  exact ht.trans_lt ((add_lt_add (add_lt_add start hn) endpt).trans_eq (by ring))

/-- Let `vₙ → v` weakly in `L²` with bounded norms and let `κₙ → κ`. Then the density `Σᵢ f(εᵢ)
|φᵢ|²` and the energy density `Σᵢ εᵢ f(εᵢ) |φᵢ|²` of the fibres converge uniformly on the cell,
for any choice of the eigenbases. -/
theorem joint_fibre_fields {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : Cell → ℝ} {vs : ℕ → Cell → ℝ} {κs : ℕ → BZ} {κ : BZ}
    (E : ∀ n, Eigenbasis L (vs n) (κs n).val) (F : Eigenbasis L v κ.val)
    (hs : ∀ n, eLpNorm (vs n) 2 μcell ≤ ENNReal.ofReal W)
    (hv : eLpNorm v 2 μcell ≤ ENNReal.ofReal W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun n => ∫ x, vs n x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) (wk : Tendsto κs atTop (𝓝 κ)) :
    Tendsto (fun n => weightedFibre (E n) (fun i => fd β μ ((E n).ε i))) atTop
      (𝓝 (weightedFibre F (fun i => fd β μ (F.ε i)))) ∧
    Tendsto (fun n => weightedFibre (E n) (fun i => (E n).ε i*fd β μ ((E n).ε i))) atTop
      (𝓝 (weightedFibre F (fun i => F.ε i*fd β μ (F.ε i)))) := by
  have mv : MemLp v 2 μcell := hv.trans_lt ENNReal.ofReal_lt_top
  have ms n : MemLp (vs n) 2 μcell := (hs n).trans_lt ENNReal.ofReal_lt_top
  have sE n : Summable (fun i => fd β μ ((E n).ε i)) := by simpa using fd_polynomial_moment hβ μ (ms n) (κs n).property (E n) 0
  have sF : Summable (fun i => fd β μ (F.ε i)) := by simpa using fd_polynomial_moment hβ μ mv κ.property F 0
  constructor
  · obtain ⟨M,bound⟩ := fd_polynomial_moment_ball L hβ μ hW 2
    refine weightedFibre_joint (M:=M) hW E F hs hv (fd β μ) _ _
      (fun n i => ?_) (fun i => ?_) ?_ (joint_fibre_fd hβ hW E F sE sF hs hv weak wk)
    · rw [hilbertBasis_apply]; exact DensityMatrix.operator_vector _ _
    · rw [hilbertBasis_apply]; exact DensityMatrix.operator_vector _ _
    · intro u hu hb k G
      simp only [abs_of_nonneg (fd_pos ..).le]
      exact ⟨fd_polynomial_moment hβ μ hu k.property G 2,bound u hu hb k G⟩
  · obtain ⟨S,_,h⟩ := joint_spectral_energy L hβ hW μ
    obtain ⟨gE,gF,lim⟩ := h κs κ E F hs hv weak wk
    obtain ⟨M,bound⟩ := fd_polynomial_moment_ball L hβ μ hW 3
    apply weightedFibre_joint (M:=M) hW E F hs hv (fun e => e*fd β μ e) _ _
      (fun n => spectralEnergy_basis hβ μ (E n) S (gE n)) (spectralEnergy_basis hβ μ F S gF) _ lim
    intro u hu hb k G
    have hm := fd_polynomial_moment hβ μ hu k.property G 3
    have dom i : |G.ε i*fd β μ (G.ε i)| * (1+|G.ε i|)^2 ≤ fd β μ (G.ε i)*(1+|G.ε i|)^3 := by
      rw [abs_mul,abs_of_nonneg (fd_pos ..).le,pow_succ _ 2]
      nlinarith only [mul_nonneg (fd_pos β μ (G.ε i)).le (sq_nonneg (1+|G.ε i|))]
    have hsum := Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (sq_nonneg _)) dom hm
    exact ⟨hsum,(hsum.tsum_le_tsum dom hm).trans (bound u hu hb k G)⟩

end ThermalCrystals.PrescribedDensity
