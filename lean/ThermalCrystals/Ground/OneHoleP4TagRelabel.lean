import ThermalCrystals.Ground.OneHoleP4CanonicalSignedIMS
import ThermalCrystals.SharedCountCalibratedGradientCount

/-! # Relabeling the canonical fourth-moment multiplier -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic OneHoleOccupiedField SpectatorSymbol Transport
open private countWeight_bounds integrable_norm_sq lp_norm_sq from ThermalCrystals.Ground.SpectatorForm

/-- The native first derivatives of the signed fourth-moment gate
intertwine relabeling of the selected and differentiated slots. -/
theorem evenMomentGate_first_relabel (pwr : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ}
    {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y))
    (hperm : ∀ q : Fin N → Cell, ∀ τ : Equiv.Perm (Fin N), Y (q ∘ τ) = Y q)
    (τ : Equiv.Perm (Fin N)) (i j : Fin N) (d : Fin 3) (σ : ℝ) (q : SectorConfig N) :
    (evenMomentGateFirst pwr hχ hY i σ).d j d (q ∘ τ) =
      (evenMomentGateFirst pwr hχ hY (τ i) σ).d (τ j) d q := by
  let g := evenMomentGate pwr hχ hY i σ
  let g' := evenMomentGate pwr hχ hY (τ i) σ
  let D := evenMomentGateFirst pwr hχ hY i σ
  let D' := evenMomentGateFirst pwr hχ hY (τ i) σ
  have hgate (x : SectorConfig N) : g (x ∘ τ) = g' x :=
    evenMomentSymbol_perm pwr χ Y τ (fun k => (x k).1) (hperm _ τ) i σ
  have h := D.first j d (q ∘ τ) 0
  have h' := D'.first (τ j) d q 0
  change HasDerivAt (fun r => g (sectorDisplace S (sectorAxis j d r) (q ∘ τ)))
    (D.d j d (sectorDisplace S (sectorAxis j d 0) (q ∘ τ))) 0 at h
  change HasDerivAt (fun r => g' (sectorDisplace S (sectorAxis (τ j) d r) q))
    (D'.d (τ j) d (sectorDisplace S (sectorAxis (τ j) d 0) q)) 0 at h'
  simp_rw [sectorDisplace_axis_comp_perm, hgate] at h
  rw [sectorDisplace_axis_zero] at h h'
  exact h.unique h'

/-- Real configuration integrals against one original occupied-level
density are invariant under relabeling. This uses the original
fermionicity, without imposing it on a tag-gated ket. -/
theorem occupiedLevel_weighted_integral_relabel {S : Lattice} {N : ℕ}
    {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N) (τ : Equiv.Perm (Fin N))
    (F : SectorConfig N → ℝ) :
    (∫ q, F (q ∘ τ) * ‖ψ q‖ ^ 2 ∂fermionConfigMeasure S N) =
      ∫ q, F q * ‖ψ q‖ ^ 2 ∂fermionConfigMeasure S N := by
  let μ := fermionConfigMeasure S N
  let e : SectorConfig N ≃ᵐ SectorConfig N :=
    MeasurableEquiv.arrowCongr' τ.symm (MeasurableEquiv.refl _)
  have hP : MeasurePreserving e μ μ :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      τ.symm (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)
  let H := fun q : SectorConfig N => F q * ‖ψ q‖ ^ 2
  change _ = ∫ q, H q ∂μ
  rw [← hP.integral_comp' H]
  apply integral_congr_ae
  have hsign := (mem_fermionSpace ψ).1 hψ τ
  filter_upwards [fermionPerm_apply_ae τ ψ,
    Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) ψ] with q h1 h2
  rw [hsign] at h1
  have he : ‖ψ (q ∘ τ)‖ = ‖ψ q‖ := by
    rw [← h1, h2, Pi.smul_apply, smul_eq_mul, norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  change F (q ∘ τ) * ‖ψ q‖ ^ 2 = F (q ∘ τ) * ‖ψ (q ∘ τ)‖ ^ 2
  rw [he]


/-- Relabel the weighted density of a localized occupied ket by moving
the label on its multiplier, using only the original level's symmetry. -/
theorem occupiedLevel_mult_integral_relabel {S : Lattice} {N : ℕ}
    {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N) (τ : Equiv.Perm (Fin N))
    (g g' : Rep N) (F F' : SectorConfig N → ℝ)
    (hg : ∀ q, g (q ∘ τ) = g' q) (hF : ∀ q, F (q ∘ τ) = F' q) :
    (∫ q, F q * ‖mult S g ψ q‖ ^ 2 ∂fermionConfigMeasure S N) =
      ∫ q, F' q * ‖mult S g' ψ q‖ ^ 2 ∂fermionConfigMeasure S N := by
  have hsq (p : Rep N) :
      (fun q => ‖mult S p ψ q‖ ^ 2) =ᵐ[fermionConfigMeasure S N]
        fun q => (p q)^2 * ‖ψ q‖ ^ 2 := by
    filter_upwards [mult_ae S p ψ] with q hq
    simp only [hq, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hr (p : Rep N) (A : SectorConfig N → ℝ) :
      (∫ q, A q * ‖mult S p ψ q‖ ^ 2 ∂fermionConfigMeasure S N) =
      ∫ q, (A q * (p q)^2) * ‖ψ q‖ ^ 2 ∂fermionConfigMeasure S N := by
    apply integral_congr_ae
    filter_upwards [hsq p] with q hq
    rw [hq, mul_assoc]
  rw [hr, hr]
  have H := (occupiedLevel_weighted_integral_relabel hψ τ (fun q => F q * (g q)^2)).symm
  simp_rw [hF, hg] at H
  exact H

/-- The actual full IMS cost is unchanged when the selected index moves
through a permutation. This does not use an arbitrary-tag graph equation. -/
theorem evenMoment_ims_loss_relabel (pwr : ℕ) {S : Lattice} {N : ℕ} {χ : Cell → ℝ}
    {Y : (Fin N → Cell) → ℝ}
    (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection S x)))
    (hY : ContDiff ℝ 1 (lift S Y))
    (hperm : ∀ q : Fin N → Cell, ∀ τ : Equiv.Perm (Fin N), Y (q ∘ τ) = Y q)
    {ψ : SpaceSpinL2 S N} (hψ : ψ ∈ FermionSpace S N) (τ : Equiv.Perm (Fin N))
    (i : Fin N) (σ : ℝ) :
    (∑ j, ∑ d, ‖mult S ((evenMomentGateFirst pwr hχ hY i σ).d j d) ψ‖ ^ 2) =
      ∑ j, ∑ d, ‖mult S ((evenMomentGateFirst pwr hχ hY (τ i) σ).d j d) ψ‖ ^ 2 := by
  have hnorm (j : Fin N) (d : Fin 3) :
      ‖mult S ((evenMomentGateFirst pwr hχ hY i σ).d j d) ψ‖ ^ 2 =
        ‖mult S ((evenMomentGateFirst pwr hχ hY (τ i) σ).d (τ j) d) ψ‖ ^ 2 := by
    rw [lp_norm_sq (mult S ((evenMomentGateFirst pwr hχ hY i σ).d j d) ψ),
      lp_norm_sq (mult S ((evenMomentGateFirst pwr hχ hY (τ i) σ).d (τ j) d) ψ)]
    simpa only [one_mul] using occupiedLevel_mult_integral_relabel hψ τ _ _
      (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      (evenMomentGate_first_relabel pwr hχ hY hperm τ i j d σ) (fun _ => rfl)
  simp_rw [hnorm]
  exact Equiv.sum_comp τ (fun j : Fin N => ∑ d : Fin 3,
    ‖mult S ((evenMomentGateFirst pwr hχ hY (τ i) σ).d j d) ψ‖ ^ 2)

private theorem canonicalSpectatorCount_le {N n : ℕ} (hN : N = n+1) (U : Set Cell)
    (q : SectorConfig N) :
    taggedCount U (fun i => q (oneTagSpectatorSlot hN i)) ≤ taggedCount U q := by
  rw [taggedCount_eq_sum, taggedCount_eq_sum]
  subst N
  rw [Fin.sum_univ_succ]
  simp only [oneTagSpectatorSlot, Fin.cast_eq_self]
  exact le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Signed receiver bound at any chosen slot, after relabeling the
canonical occupied proof. The local count now includes every particle,
and no field or kinetic row is re-proved at the moved tag. -/
theorem evenMoment_relabelled_signed_receiver_ims (pwr : ℕ) {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {b : ℝ} (hη : GreenSmear b η.profile) (t : ℝ) (ht : 0 < t) :
    ∃ a > (0 : ℝ), ∃ R' : ℝ, ∃ L₀ : ℕ, ∃ K ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (k : ℕ) (_hk : E.weight k ≠ 0)
      (z u : Phys), ‖u‖ ≤ 1 → ∀ (i : Fin (M.q*l^3)) (σ : ℝ)
      (χ : Cell → ℝ) (Y : (Fin (M.q*l^3) → Cell) → ℝ)
      (hχ : ContDiff ℝ 1 (fun x : Phys => χ (greenProjection (Λ.supercell l hl) x)))
      (hY : ContDiff ℝ 1 (lift (Λ.supercell l hl) Y)),
      (∀ q : Fin (M.q*l^3) → Cell, ∀ τ : Equiv.Perm (Fin (M.q*l^3)), Y (q ∘ τ) = Y q) →
      (∀ q : SectorConfig (M.q*l^3),
        ⟪neutralField (Λ.supercell l hl) E.cell.green η (List.ofFn fun j => ((-1 : ℝ), (q j).1))
          (greenProjection (Λ.supercell l hl) z), u⟫_ℝ = σ * Y (fun j => (q j).1)) →
      ChartFits (Λ.supercell l hl) t →
      ∀ ε > (0 : ℝ),
      (∀ θ ∉ radialCoreBall (Λ.supercell l hl) z t, χ θ = 0) →
      (∃ O : Set Phys, IsOpen O ∧
        (∀ y : Phys, t ≤ ‖y-z‖ → ‖y-z‖ ≤ t+ε → y ∈ O) ∧
        (∀ y ∈ O, χ (greenProjection (Λ.supercell l hl) y) = 0)) →
      let S := Λ.supercell l hl;
      let μ := fermionConfigMeasure S (M.q*l^3);
      let w := mult S (evenMomentGate pwr hχ hY i σ) (E.cell.ψ k);
      a * (∫ q, (σ * Y (fun j => (q j).1)) * ‖w q‖ ^ 2 ∂μ) ≤
        (1/2 : ℝ) * ∑ j, ∑ d, ‖mult S ((evenMomentGateFirst pwr hχ hY i σ).d j d) (E.cell.ψ k)‖ ^ 2 +
          C * ‖w‖ ^ 2 + K * (∫ q, (1+taggedCount (radialCoreBall S z R') q) ^ 2 * ‖w q‖ ^ 2 ∂μ) := by
  obtain ⟨a, ha, R', L₀, K, hK, C, hC, H⟩ := evenMoment_canonical_signed_receiver_ims pwr M η hη t ht
  refine ⟨a, ha, R', L₀, K, hK, C, hC, ?_⟩
  intro l hl hL E k hk z u hu i σ χ Y hχ hY hperm hread hfit ε hε hout hshell S μ w
  let hN := particles_succ M hl
  let i₀ := tagSlot hN
  let τ : Equiv.Perm (Fin (M.q*l^3)) := Equiv.swap i₀ i
  have he : τ i₀ = i := Equiv.swap_apply_left _ _
  let ψ := E.cell.ψ k
  let g := evenMomentGate pwr hχ hY i₀ σ
  let g' := evenMomentGate pwr hχ hY i σ
  let w₀ := mult S g ψ
  have hg (q : SectorConfig (M.q*l^3)) : g (q ∘ τ) = g' q := by
    change evenMomentSymbol pwr χ Y i₀ σ ((fun a => (q a).1) ∘ τ) = evenMomentSymbol pwr χ Y i σ (fun a => (q a).1)
    rw [evenMomentSymbol_perm pwr χ Y τ _ (hperm _ τ), he]
  let U := radialCoreBall S z R'
  let F (q : SectorConfig (M.q*l^3)) := σ * Y (fun j => (q j).1)
  let L (q : SectorConfig (M.q*l^3)) := (1 + taggedCount U q)^2
  let L₀' (q : SectorConfig (M.q*l^3)) :=
    (1 + taggedCount U (fun j => q (oneTagSpectatorSlot hN j)))^2
  have hF (q : SectorConfig (M.q*l^3)) : F (q ∘ τ) = F q := by
    change σ * Y ((fun j => (q j).1) ∘ τ) = _
    rw [hperm]
  have hL' (q : SectorConfig (M.q*l^3)) : L (q ∘ τ) = L q := by
    change (1 + taggedCount U (q ∘ τ))^2 = _
    rw [taggedCount_perm]
  have fibre : Integrable (fun q => L q * ‖w₀ q‖ ^ 2) μ := by
    have hm : Measurable L := ((measurable_taggedCount (measurableSet_radialCoreBall S z R')).const_add 1).pow_const 2
    refine (integrable_norm_sq w₀).bdd_mul (c := (1 + (M.q*l^3 : ℕ))^2)
      hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (countWeight_bounds U q).2
  have hlcmp (q : SectorConfig (M.q*l^3)) : L₀' q * ‖w₀ q‖ ^ 2 ≤ L q * ‖w₀ q‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀
    · have hn := GroundCell.taggedCount_nonneg' U (fun j => q (oneTagSpectatorSlot hN j))
      exact add_nonneg zero_le_one hn
    · exact add_le_add le_rfl (canonicalSpectatorCount_le hN U q)
  have fibre₀ : Integrable (fun q => L₀' q * ‖w₀ q‖ ^ 2) μ := by
    have hm : Measurable L₀' := (((measurable_taggedCount (measurableSet_radialCoreBall S z R')).comp
      (measurable_pi_iff.mpr fun j => measurable_pi_apply (oneTagSpectatorSlot hN j))).const_add 1).pow_const 2
    refine fibre.mono' (hm.aestronglyMeasurable.mul (integrable_norm_sq w₀).1) (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hlcmp q
  have hcompare := mul_le_mul_of_nonneg_left (integral_mono fibre₀ fibre hlcmp) hK
  have hψ := E.member_fermion k
  have Hf := occupiedLevel_mult_integral_relabel hψ τ g g' F F hg hF
  have Hl := occupiedLevel_mult_integral_relabel hψ τ g g' L L hg hL'
  have Hm : ‖w₀‖^2 = ‖w‖^2 := by
    rw [lp_norm_sq w₀, lp_norm_sq w]
    simpa only [one_mul] using occupiedLevel_mult_integral_relabel hψ τ g g'
      (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) hg (fun _ => rfl)
  have Hd := evenMoment_ims_loss_relabel pwr hχ hY hperm hψ τ i₀ σ
  rw [he] at Hd
  have H₀ := H l hl hL E k hk z u hu σ χ Y hχ hY hperm hread hfit ε hε hout hshell
  change a * (∫ q, F q * ‖w₀ q‖^2 ∂μ) +
    (1/4 : ℝ) * ∑ j, ‖hardySectorGradient S w₀ i₀ j‖^2 ≤
      (1/2 : ℝ) * ∑ j, ∑ d, ‖mult S ((evenMomentGateFirst pwr hχ hY i₀ σ).d j d) ψ‖^2 +
      C * ‖w₀‖^2 + K * ∫ q, L₀' q * ‖w₀ q‖^2 ∂μ at H₀
  change a * (∫ q, F q * ‖mult S g' ψ q‖^2 ∂μ) ≤
    (1/2 : ℝ) * ∑ j, ∑ d, ‖mult S ((evenMomentGateFirst pwr hχ hY i σ).d j d) ψ‖^2 +
    C * ‖w‖^2 + K * ∫ q, L q * ‖mult S g' ψ q‖^2 ∂μ
  rw [← Hf, ← Hl]
  rw [Hd, Hm] at H₀
  have hkin : 0 ≤ ∑ j, ‖hardySectorGradient S w₀ i₀ j‖^2 := by positivity
  linarith only [H₀, hcompare, hkin]

end ThermalCrystals.Ground
