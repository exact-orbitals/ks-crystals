import ThermalCrystals.Uniqueness.FormSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

theorem raw_inner_toLp {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell) :
    inner ℂ (hf.toLp f) (hg.toLp g) = inner2 f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp [RCLike.inner_apply, mul_comm]

theorem canonical_parseval {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {ψ : Cell → ℂ} (hψ : MemLp ψ 2 μcell) :
    HasSum (fun i => ‖inner2 (E.φ i) ψ‖ ^ 2) (inner2 ψ ψ).re := by
  have hh := hasSum_sq_inner (hilbertBasis E) (hψ.toLp ψ)
  have hn : ‖hψ.toLp ψ‖ ^ 2 = (inner2 ψ ψ).re := by
    have he := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hψ.toLp ψ))
    rw [raw_inner_toLp] at he
    norm_cast at he
    exact he.symm
  rw [hn] at hh
  convert hh using 1
  funext i
  rw [hilbertBasis_apply]
  change ‖inner2 (E.φ i) ψ‖ ^ 2 = ‖inner ℂ ((E.memL2 i).toLp (E.φ i)) (hψ.toLp ψ)‖ ^ 2
  rw [raw_inner_toLp]

/-- The signed, chemical-potential-shifted spectral energy is genuinely
summable and bounded by the actual canonical form energy. -/
theorem canonical_shifted_spectral_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (C μ : ℝ)
    (hbound : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re)
    {ψ : Cell → ℂ} (hψ : FormDom v ψ) :
    (Summable fun i => (E.ε i - μ) * ‖inner2 (E.φ i) ψ‖ ^ 2) ∧
      (∑' i, (E.ε i - μ) * ‖inner2 (E.φ i) ψ‖ ^ 2) ≤
        (form L v κ ψ ψ).re - μ * (inner2 ψ ψ).re := by
  obtain ⟨hs,hineq⟩ := canonical_semibounded_spectral_le hv E C hbound hψ
  have hmass := canonical_parseval E hψ.1.1
  have hdiff := hs.sub (hmass.summable.mul_left (C+μ))
  have hfun : (fun i => (E.ε i + C) * ‖inner2 (E.φ i) ψ‖ ^ 2 -
      (C+μ) * ‖inner2 (E.φ i) ψ‖ ^ 2) =
      (fun i => (E.ε i - μ) * ‖inner2 (E.φ i) ψ‖ ^ 2) := by funext i; ring
  refine ⟨hfun ▸ hdiff, ?_⟩
  rw [← hfun, hs.tsum_sub (hmass.summable.mul_left (C+μ)),
    tsum_mul_left, hmass.tsum_eq]
  linarith

theorem overlap_inner2 {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) (i j : ℕ) :
    overlap (hilbertBasis E) (hilbertBasis F) i j = ‖inner2 (E.φ i) (F.φ j)‖ ^ 2 := by
  unfold overlap
  rw [hilbertBasis_apply, hilbertBasis_apply]
  change ‖inner ℂ ((E.memL2 i).toLp (E.φ i)) ((F.memL2 j).toLp (F.φ j))‖ ^ 2 = _
  rw [raw_inner_toLp]

/-- Actual competitor form energy controls the entire absolutely summable
cross-spectral energy. No full spectral expansion of the form is assumed. -/
theorem canonical_cross_energy_summable {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    (C μ : ℝ) (hbound : ∀ f, FormDom v f →
      -C * (inner2 f f).re ≤ (form L v κ f f).re)
    (hF : ∀ j, FormDom v (F.φ j)) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (htrace : Summable a)
    (hQ : Summable fun j => a j * (form L v κ (F.φ j) (F.φ j)).re) :
    Summable fun p : ℕ × ℕ =>
      overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 * ((E.ε p.1 - μ) * a p.2) := by
  let P := overlap (hilbertBasis E) (hilbertBasis F)
  have hP : ∀ i j, 0 ≤ P i j := overlap_nonneg _ _
  have hε (i : ℕ) : 0 ≤ E.ε i + C := by
    have hb := hbound _ (E.eigen i).1
    rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl, mul_one] at hb
    simp only [Complex.one_re, Complex.ofReal_re, mul_one] at hb
    linarith
  have hr (j : ℕ) : (Summable fun i => P i j * (E.ε i + C)) ∧
      (∑' i, P i j * (E.ε i + C)) ≤ (form L v κ (F.φ j) (F.φ j)).re + C := by
    have hh := canonical_semibounded_spectral_le hv E C hbound (hF j)
    simpa only [P, overlap_inner2, mul_comm, F.orthonormal j j,
      ite_true, Complex.one_re, mul_one] using hh
  have hrows (j : ℕ) : Summable fun i => P i j * ((E.ε i + C) * a j) := by
    simpa only [mul_assoc] using (hr j).1.mul_right (a j)
  have hmajor : Summable fun j => a j * ((form L v κ (F.φ j) (F.φ j)).re + C) := by
    convert hQ.add (htrace.mul_right C) using 1
    funext j
    ring
  have hsum : Summable fun j => ∑' i, P i j * ((E.ε i + C) * a j) := by
    apply Summable.of_nonneg_of_le
      (fun j => tsum_nonneg fun i => mul_nonneg (hP i j) (mul_nonneg (hε i) (ha j)))
      (fun j => ?_) hmajor
    calc
      _ = (∑' i, P i j * (E.ε i + C)) * a j := by
        calc
          _ = ∑' i, (P i j * (E.ε i + C)) * a j := tsum_congr fun _ => by ring
          _ = _ := tsum_mul_right
      _ ≤ ((form L v κ (F.φ j) (F.φ j)).re + C) * a j :=
        mul_le_mul_of_nonneg_right (hr j).2 (ha j)
      _ = _ := mul_comm _ _
  have hdouble : Summable fun p : ℕ × ℕ => P p.1 p.2 * ((E.ε p.1 + C) * a p.2) := by
    have hh : Summable (fun p : ℕ × ℕ => P p.2 p.1 * ((E.ε p.2 + C) * a p.1)) :=
      (summable_prod_of_nonneg (fun p => mul_nonneg (hP p.2 p.1)
        (mul_nonneg (hε p.2) (ha p.1)))).mpr ⟨hrows, hsum⟩
    exact hh.prod_symm
  have hcol := (weighted_columns P hP (overlap_column (hilbertBasis E) (hilbertBasis F))
    (htrace.mul_left (C+μ))).1
  convert hdouble.sub hcol using 1
  funext p
  ring

/-- The cross-spectral energy is at most the competitor's actual canonical form
energy, with all product and scalar series absolutely summable. -/
theorem canonical_cross_energy_le {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    (C μ : ℝ) (hbound : ∀ f, FormDom v f →
      -C * (inner2 f f).re ≤ (form L v κ f f).re)
    (hF : ∀ j, FormDom v (F.φ j)) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (htrace : Summable a)
    (hQ : Summable fun j => a j * (form L v κ (F.φ j) (F.φ j)).re) :
    (∑' p : ℕ × ℕ, overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
      ((E.ε p.1 - μ) * a p.2)) ≤
      (∑' j, a j * (form L v κ (F.φ j) (F.φ j)).re) - μ * (∑' j, a j) := by
  let P := overlap (hilbertBasis E) (hilbertBasis F)
  have hE := canonical_cross_energy_summable hv E F C μ hbound hF a ha htrace hQ
  have hr (j : ℕ) : (Summable fun i => P i j * (E.ε i - μ)) ∧
      (∑' i, P i j * (E.ε i - μ)) ≤ (form L v κ (F.φ j) (F.φ j)).re - μ := by
    have hh := canonical_shifted_spectral_le hv E C μ hbound (hF j)
    simpa only [P, overlap_inner2, mul_comm, F.orthonormal j j,
      ite_true, Complex.one_re, mul_one] using hh
  have hrows (j : ℕ) : Summable fun i => P i j * ((E.ε i - μ) * a j) := by
    simpa only [mul_assoc] using (hr j).1.mul_right (a j)
  have hright : Summable fun j => ((form L v κ (F.φ j) (F.φ j)).re - μ) * a j := by
    convert hQ.sub (htrace.mul_left μ) using 1
    funext j
    ring
  have hle (j : ℕ) : (∑' i, P i j * ((E.ε i - μ) * a j)) ≤
      ((form L v κ (F.φ j) (F.φ j)).re - μ) * a j := by
    calc
      _ = (∑' i, P i j * (E.ε i - μ)) * a j := by
        calc
          _ = ∑' i, (P i j * (E.ε i - μ)) * a j := tsum_congr fun _ => by ring
          _ = _ := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr j).2 (ha j)
  have hswap : (∑' p : ℕ × ℕ, P p.1 p.2 * ((E.ε p.1 - μ) * a p.2)) =
      ∑' j, ∑' i, P i j * ((E.ε i - μ) * a j) := by
    calc
      _ = ∑' p : ℕ × ℕ, P p.2 p.1 * ((E.ε p.2 - μ) * a p.1) :=
        (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => P p.2 p.1 * ((E.ε p.2 - μ) * a p.1))
      _ = _ := hE.prod_symm.tsum_prod' hrows
  change (∑' p : ℕ × ℕ, P p.1 p.2 * ((E.ε p.1 - μ) * a p.2)) ≤ _
  rw [hswap]
  calc
    _ ≤ ∑' j, ((form L v κ (F.φ j) (F.φ j)).re - μ) * a j :=
      hE.prod_symm.prod.tsum_le_tsum hle hright
    _ = _ := by
      calc
        _ = ∑' j, (a j * (form L v κ (F.φ j) (F.φ j)).re - μ * a j) :=
          tsum_congr fun _ => by ring
        _ = _ := by rw [hQ.tsum_sub (htrace.mul_left μ), tsum_mul_left]

/-- Canonical-form Gibbs lower bound for a competitor in a common form domain.
This adapter displays the genuine form lower bound, trace, form-energy, entropy
and reference-grand-potential summability hypotheses. -/
theorem canonical_gibbs_form_le {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    {β : ℝ} (hβ : 0 < β) (C μ : ℝ)
    (hbound : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re)
    (hF : ∀ j, FormDom v (F.φ j)) (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc 0 2)
    (htrace : Summable a)
    (hQ : Summable fun j => a j * (form L v κ (F.φ j) (F.φ j)).re)
    (hS : Summable fun j => fdEntropy (a j))
    (hgrand : Summable fun i => (E.ε i - μ) * fd β μ (E.ε i) - fdEntropy (fd β μ (E.ε i)) / β) :
    (∑' i, ((E.ε i - μ) * fd β μ (E.ε i) - fdEntropy (fd β μ (E.ε i)) / β)) ≤
      (∑' j, a j * (form L v κ (F.φ j) (F.φ j)).re) -
        μ * (∑' j, a j) - (∑' j, fdEntropy (a j)) / β := by
  have hE := canonical_cross_energy_summable hv E F C μ hbound hF a (fun j => (ha j).1) htrace hQ
  exact (gibbs_operator_le (hilbertBasis E) (hilbertBasis F) hβ E.ε a ha hgrand hE hS).trans
    (sub_le_sub_right (canonical_cross_energy_le hv E F C μ hbound hF a
      (fun j => (ha j).1) htrace hQ) _)

/-- The canonical-form lower bound is strict for every distinct occupation
operator, under the same explicit analytic hypotheses. -/
theorem canonical_gibbs_form_lt {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (F : Eigenbasis L w κ)
    {β : ℝ} (hβ : 0 < β) (C μ : ℝ)
    (hbound : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re)
    (hF : ∀ j, FormDom v (F.φ j)) (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc 0 2)
    (htrace : Summable a) (hfd : Summable fun i => fd β μ (E.ε i))
    (hQ : Summable fun j => a j * (form L v κ (F.φ j) (F.φ j)).re)
    (hS : Summable fun j => fdEntropy (a j))
    (hgrand : Summable fun i => (E.ε i - μ) * fd β μ (E.ε i) - fdEntropy (fd β μ (E.ε i)) / β)
    (hne : occupationOperator (hilbertBasis E) (fun i => fd β μ (E.ε i)) hfd ≠
      occupationOperator (hilbertBasis F) a htrace) :
    (∑' i, ((E.ε i - μ) * fd β μ (E.ε i) - fdEntropy (fd β μ (E.ε i)) / β)) <
      (∑' j, a j * (form L v κ (F.φ j) (F.φ j)).re) -
        μ * (∑' j, a j) - (∑' j, fdEntropy (a j)) / β := by
  have hE := canonical_cross_energy_summable hv E F C μ hbound hF a (fun j => (ha j).1) htrace hQ
  exact (gibbs_operator_lt (hilbertBasis E) (hilbertBasis F) hβ E.ε a ha htrace hfd
    hgrand hE hS hne).trans_le
    (sub_le_sub_right (canonical_cross_energy_le hv E F C μ hbound hF a
      (fun j => (ha j).1) htrace hQ) _)
end ThermalCrystals.Uniqueness
