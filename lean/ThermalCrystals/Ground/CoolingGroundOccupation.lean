import ThermalCrystals.Ground.FibreGroundMatrix

/-!
# Fixed-target cooling: assembling the ground occupation

`groundOccupation_of_limit_field`: a field of fibre density matrices whose Fourier matrices
are the cooling limit field `Γ` almost everywhere, which obeys the ground-state filling rule
in an eigenbasis of the limit fibre Hamiltonian, and whose orbitals, occupations and diagonal
are measurable, is a `GroundOccupation` at chemical level `0` with filling `A.vol * ∫ n` and
density exactly `n`. The trace and kinetic fields come from the integrated bounds on `Γ` by
monotone convergence; the filling and the density identity come from the Fourier compression
error, letting the compression parameter tend to zero and the kinetic cutoff to infinity.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

open OperatorLayerMajorization

local instance coolAssemblyOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance coolAssemblyOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "H" => Lp ℂ 2 μcell
local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

/-- A compression error of the form `t Q + T / (k₀ t)` can be made smaller than any `ε > 0`. -/
theorem exists_small_compression (A : Lattice) {Q T ε : ℝ} (hQ : 0 ≤ Q) (hT : 0 ≤ T)
    (hε : 0 < ε) : ∃ t > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∃ S : Finset Z,
      (∀ κ ∈ BZ, ∀ a ∉ S, k₀ ≤ A.kin κ a) ∧ t * Q + T / (k₀ * t) ≤ ε := by
  set t := ε / (2 * (Q + 1)) with ht
  have htp : 0 < t := by positivity
  set k₀ := 2 * (T + 1) / (t * ε) with hk
  have hkp : 0 < k₀ := by positivity
  obtain ⟨S, hS⟩ := exists_zone_fourier_cutoff A k₀
  refine ⟨t, htp, k₀, hkp, S, hS, ?_⟩
  have h1 : t * Q ≤ ε / 2 := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : T / (k₀ * t) ≤ ε / 2 := by
    rw [hk, div_le_div_iff₀ (by positivity) (by norm_num)]
    field_simp
    nlinarith
  linarith

/-- Assembly of the ground occupation from a measurable field of fibre density matrices
realizing the cooling limit field with the ground-state filling rule. -/
theorem groundOccupation_of_limit_field (A : Lattice) {n w : Cell → ℝ}
    (hn : Integrable n μcell) (hpos : 0 < ∫ x, n x ∂μcell)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure) {T : ℝ}
    (hint : Integrable (fun κ => ∑' a, (Γ a a κ).re) zoneMeasure)
    (htr : ∫ κ, ∑' a, (Γ a a κ).re ∂zoneMeasure ≤ A.vol * ∫ x, n x ∂μcell)
    (hkin : ∀ S : Finset Z, ∫ κ, ∑ a ∈ S, A.kin κ a * (Γ a a κ).re ∂zoneMeasure ≤ T)
    (hdens : ∀ (f : Lp ℂ ∞ μcell) (S : Finset Z) {k₀ : ℝ}, 0 < k₀ →
        (∀ κ ∈ BZ, ∀ a ∉ S, k₀ ≤ A.kin κ a) → ∀ {t : ℝ}, 0 < t →
        ‖(A.vol : ℂ) * (∫ x, f x * (n x : ℂ) ∂μcell) -
          ∫ κ, ∑ a ∈ S, ∑ b ∈ S, inner ℂ (fourierVector a)
            (DensityMatrix.multiplication f (fourierVector b)) * Γ b a κ ∂zoneMeasure‖ ≤
        ‖f‖ * (t * (A.vol * ∫ x, n x ∂μcell) + T / (k₀ * t)))
    (D : K → DensityMatrix)
    (hentry : ∀ᵐ κ ∂zoneMeasure, ∀ a b, fourierEntry (D κ) a b = Γ a b κ)
    (hspec : ∀ᵐ κ ∂zoneMeasure, ∃ E : Eigenbasis A w κ, (D κ).φ = E.φ ∧
      ∀ i, (E.ε i < 0 → (D κ).n i = 2) ∧ (0 < E.ε i → (D κ).n i = 0))
    (mo : ∀ i, AEStronglyMeasurable (fun κ => (D κ).n i) zoneMeasure)
    (mv : ∀ i, AEStronglyMeasurable (fun κ => (D κ).vector i) zoneMeasure)
    (md : AEStronglyMeasurable (fun p : K × Cell => (D p.1).density p.2)
      (zoneMeasure.prod μcell)) :
    ∃ G : GroundOccupation A w 0 (A.vol * ∫ x, n x ∂μcell), G.matrix = D ∧
      G.density =ᵐ[μcell] n := by
  classical
  set Q := A.vol * ∫ x, n x ∂μcell with hQdef
  have hvol := vol_pos A
  have hQ : 0 < Q := mul_pos hvol hpos
  have hT : 0 ≤ T := by simpa using hkin ∅
  -- diagonal, trace and kinetic energy of the field
  have hmode : ∀ᵐ κ ∂zoneMeasure, ∀ a, (D κ).modeOccupation a = (Γ a a κ).re := by
    filter_upwards [hentry] with κ h a
    rw [← fourierEntry_diag, h]
  have hdiag0 : ∀ᵐ κ ∂zoneMeasure, ∀ a, 0 ≤ (Γ a a κ).re := by
    filter_upwards [hmode] with κ h a
    rw [← h]; exact (D κ).modeOccupation_nonneg a
  have htrace : ∀ᵐ κ ∂zoneMeasure, (D κ).trace = ∑' a, (Γ a a κ).re := by
    filter_upwards [hmode] with κ h
    rw [← mode_trace]
    exact tsum_congr h
  have hkc (a : Z) : Continuous fun κ : K => A.kin κ a := by
    unfold Lattice.kin Lattice.momentum
    fun_prop
  have hre (a : Z) : Integrable (fun κ => (Γ a a κ).re) zoneMeasure :=
    ((hΓ a a).integrable one_le_two).re
  have hkinre (a : Z) : Integrable (fun κ => A.kin κ a * (Γ a a κ).re) zoneMeasure := by
    have hk : MemLp (fun κ => A.kin κ a) 2 zoneMeasure := by
      simpa using (memLp_kin A a).re
    exact hk.integrable_mul (hΓ a a).re
  have hkm (a : Z) : AEMeasurable (fun κ => ENNReal.ofReal (A.kin κ a * (Γ a a κ).re))
      zoneMeasure := ENNReal.measurable_ofReal.comp_aemeasurable (hkinre a).aemeasurable
  have hkinENN : ∀ᵐ κ ∂zoneMeasure, (D κ).kineticENN A κ =
      ∑' a, ENNReal.ofReal (A.kin κ a * (Γ a a κ).re) := by
    filter_upwards [hmode] with κ h
    rw [DensityMatrix.kineticENN_eq_modes]
    exact tsum_congr fun a => by rw [h a]
  have hKm : AEMeasurable (fun κ => (D κ).kineticENN A κ) zoneMeasure :=
    (AEMeasurable.tsum hkm).congr (hkinENN.mono fun κ h => h.symm)
  have hKle : ∫⁻ κ, (D κ).kineticENN A κ ∂zoneMeasure ≤ ENNReal.ofReal T := by
    rw [lintegral_congr_ae hkinENN, lintegral_tsum hkm]
    refine CompleteLattice.summable.tsum_le_of_sum_le fun S => ?_
    rw [← lintegral_finsetSum' S fun a _ => hkm a]
    have hnn : 0 ≤ᵐ[zoneMeasure] fun κ => ∑ a ∈ S, A.kin κ a * (Γ a a κ).re :=
      hdiag0.mono fun κ h => Finset.sum_nonneg fun a _ =>
        mul_nonneg (kin_nonneg A κ a) (h a)
    calc ∫⁻ κ, ∑ a ∈ S, ENNReal.ofReal (A.kin κ a * (Γ a a κ).re) ∂zoneMeasure
        = ∫⁻ κ, ENNReal.ofReal (∑ a ∈ S, A.kin κ a * (Γ a a κ).re) ∂zoneMeasure := by
          refine lintegral_congr_ae (hdiag0.mono fun κ h => ?_)
          exact (ENNReal.ofReal_sum_of_nonneg fun a _ =>
            mul_nonneg (kin_nonneg A κ a) (h a)).symm
      _ = ENNReal.ofReal (∫ κ, ∑ a ∈ S, A.kin κ a * (Γ a a κ).re ∂zoneMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun a _ => hkinre a)
            hnn).symm
      _ ≤ ENNReal.ofReal T := ENNReal.ofReal_le_ofReal (hkin S)
  have hKfin : ∀ᵐ κ ∂zoneMeasure, (D κ).kineticENN A κ < ⊤ :=
    ae_lt_top' hKm (hKle.trans_lt ENNReal.ofReal_lt_top).ne
  have hKint : Integrable (fun κ => ((D κ).kineticENN A κ).toReal) zoneMeasure :=
    integrable_toReal_of_lintegral_ne_top hKm (hKle.trans_lt ENNReal.ofReal_lt_top).ne
  have hKbound : ∫ κ, ((D κ).kineticENN A κ).toReal ∂zoneMeasure ≤ T := by
    rw [integral_toReal hKm hKfin]
    exact ENNReal.toReal_le_of_le_ofReal hT hKle
  have htrint : Integrable (fun κ => (D κ).trace) zoneMeasure :=
    hint.congr (htrace.mono fun κ h => h.symm)
  -- the constant test
  let one : Lp ℂ ∞ μcell := (memLp_const (1 : ℂ)).toLp fun _ => (1 : ℂ)
  have hone : (one : Cell → ℂ) =ᵐ[μcell] fun _ => 1 := (memLp_const (1 : ℂ)).coeFn_toLp
  have hM1 : DensityMatrix.multiplication one = ContinuousLinearMap.id ℂ H := by
    ext u : 1
    apply Lp.ext
    filter_upwards [DensityMatrix.multiplication_coe one u, hone] with x hx hx'
    simpa only [ContinuousLinearMap.id_apply, hx', one_mul] using hx
  -- the filling
  have hfill : ∫ κ, (D κ).trace ∂zoneMeasure = Q := by
    rw [integral_congr_ae htrace]
    refine le_antisymm htr (le_of_forall_pos_le_add fun ε hε => ?_)
    set c := ‖one‖
    obtain ⟨t, ht, k₀, hk₀, S, hS, hsmall⟩ := exists_small_compression A hQ.le hT
      (show 0 < ε / (c + 1) by positivity)
    have h := hdens one S hk₀ hS ht
    have hn1 : ∫ x, one x * (n x : ℂ) ∂μcell = ((∫ x, n x ∂μcell : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (hone.mono fun x hx => by simp [hx])
    have hsumS (κ : K) : ∑ a ∈ S, ∑ b ∈ S, inner ℂ (fourierVector a)
        (DensityMatrix.multiplication one (fourierVector b)) * Γ b a κ = ∑ a ∈ S, Γ a a κ := by
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [hM1, ContinuousLinearMap.id_apply, fourierVector_inner, ite_mul, one_mul,
        zero_mul]
      rw [Finset.sum_ite_eq S a]
      simp [ha]
    simp only [hsumS, hn1] at h
    have hiS : Integrable (fun κ => ∑ a ∈ S, Γ a a κ) zoneMeasure :=
      integrable_finsetSum _ fun a _ => (hΓ a a).integrable one_le_two
    have hreS : (∫ κ, ∑ a ∈ S, Γ a a κ ∂zoneMeasure).re =
        ∫ κ, ∑ a ∈ S, (Γ a a κ).re ∂zoneMeasure := by
      simpa [Complex.re_sum] using (integral_re hiS).symm
    have h1 : Q - ∫ κ, ∑ a ∈ S, (Γ a a κ).re ∂zoneMeasure ≤ c * (ε / (c + 1)) := by
      have := (Complex.re_le_norm _).trans h
      rw [Complex.sub_re, hreS] at this
      simp only [← Complex.ofReal_mul, Complex.ofReal_re] at this
      exact this.trans (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))
    have h2 : ∫ κ, ∑ a ∈ S, (Γ a a κ).re ∂zoneMeasure ≤ ∫ κ, ∑' a, (Γ a a κ).re ∂zoneMeasure := by
      refine integral_mono_ae (integrable_finsetSum _ fun a _ => hre a) hint ?_
      filter_upwards [hdiag0, hmode] with κ h0 hm
      exact ((mode_trace_summable (D κ)).congr hm).sum_le_tsum S (fun a _ => h0 a)
    have h3 : c * (ε / (c + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg one]
    linarith
  -- the ground occupation
  let G : GroundOccupation A w 0 Q :=
    { matrix := D
      measurable_occupation := mo
      measurable_vector := mv
      measurable_diagonal := md
      integrable_trace := htrint
      finite_kinetic := hKfin
      integrable_kinetic := hKint
      spectral := hspec
      filling_pos := hQ
      filling := hfill }
  refine ⟨G, rfl, ?_⟩
  have hncv : Integrable n (cellVolume A) := hn.smul_measure ENNReal.ofReal_ne_top
  have hd := G.density_unique hncv fun f => ?_
  · have hae : ae (cellVolume A) = ae μcell := by
      unfold cellVolume
      exact Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hvol).ne' _
    change ∀ᶠ x in ae (cellVolume A), _ at hd
    rwa [hae] at hd
  -- the density pairing
  set M := DensityMatrix.multiplication f
  set c := ‖f‖
  have hX : Integrable (fun κ => (D κ).traceFunctional M) zoneMeasure := by
    have h := (G.pair_integrable M).const_mul 2
    refine h.congr (.of_forall fun κ => ?_)
    change 2 * ((1 / 2) * (D κ).traceFunctional M) = _
    ring
  set X := ∫ κ, (D κ).traceFunctional M ∂zoneMeasure
  set Y := (A.vol : ℂ) * ∫ x, f x * (n x : ℂ) ∂μcell
  have key : ‖X - Y‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨t, ht, k₀, hk₀, S, hS, hsmall⟩ := exists_small_compression A hQ.le hT
      (show 0 < ε / (2 * c + 1) by positivity)
    let comp : K → ℂ := fun κ => ∑ a ∈ S, ∑ b ∈ S,
      inner ℂ (fourierVector a) (M (fourierVector b)) * Γ b a κ
    have hcomp_int : Integrable comp zoneMeasure :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        ((hΓ b a).integrable one_le_two).const_mul _
    have hbound : ∀ᵐ κ ∂zoneMeasure, ‖(D κ).traceFunctional M - comp κ‖ ≤
        c * (t * (D κ).trace + ((D κ).kineticENN A κ).toReal / (k₀ * t)) := by
      filter_upwards [hentry, hKfin, ae_restrict_mem measurableSet_BZ] with κ hc hfin hκ
      have hce : comp κ =
          (D κ).traceFunctional (fourierCompress S ∘L M ∘L fourierCompress S) := by
        rw [traceFunctional_compress]
        simp only [comp, hc]
      rw [hce]
      refine (traceFunctional_compress_error (D κ) S M ht).trans ?_
      have hom := omitted_mass_le_kinetic (D κ) A κ hfin S hk₀ (hS κ hκ)
      change omittedMass (D κ) S ≤ ((D κ).kineticENN A κ).toReal / k₀ at hom
      have hMn : ‖M‖ ≤ c := DensityMatrix.multiplication_norm_le f
      have htr0 : 0 ≤ (D κ).trace := tsum_nonneg (D κ).occ_nonneg
      have hom0 := omittedMass_nonneg (D κ) S
      calc ‖M‖ * (t * (D κ).trace + omittedMass (D κ) S / t)
          ≤ c * (t * (D κ).trace + (((D κ).kineticENN A κ).toReal / k₀) / t) := by
            apply mul_le_mul hMn _ (by positivity) (norm_nonneg _)
            gcongr
        _ = _ := by rw [div_div]
    have hbint : Integrable (fun κ => c * (t * (D κ).trace +
        ((D κ).kineticENN A κ).toReal / (k₀ * t))) zoneMeasure :=
      ((htrint.const_mul t).add (hKint.div_const _)).const_mul c
    have h1 : ‖X - ∫ κ, comp κ ∂zoneMeasure‖ ≤ c * (t * Q + T / (k₀ * t)) := by
      rw [← integral_sub hX hcomp_int]
      refine (norm_integral_le_of_norm_le hbint hbound).trans ?_
      rw [integral_const_mul, integral_add (htrint.const_mul t) (hKint.div_const _),
        integral_const_mul, integral_div, hfill]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      gcongr
    have h2 : ‖(∫ κ, comp κ ∂zoneMeasure) - Y‖ ≤ c * (t * Q + T / (k₀ * t)) := by
      rw [norm_sub_rev]
      exact hdens f S hk₀ hS ht
    have h3 := norm_sub_le_norm_sub_add_norm_sub X (∫ κ, comp κ ∂zoneMeasure) Y
    have h4 : c * (t * Q + T / (k₀ * t)) ≤ c * (ε / (2 * c + 1)) :=
      mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)
    have h5 : 2 * (c * (ε / (2 * c + 1))) ≤ ε := by
      have hc0 : 0 ≤ c := norm_nonneg _
      have : c * (ε / (2 * c + 1)) ≤ ε / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  have hXY : X = Y := sub_eq_zero.mp (norm_eq_zero.mp key)
  calc 2 * (∫ κ, G.pair κ M ∂zoneMeasure) = X := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun κ => ?_)
        change 2 * ((1 / 2) * (D κ).traceFunctional M) = _
        ring
    _ = Y := hXY
    _ = ∫ x, f x * (n x : ℂ) ∂cellVolume A := by
        rw [cellVolume, integral_smul_measure, ENNReal.toReal_ofReal hvol.le, Complex.real_smul]

end ThermalCrystals.Ground
