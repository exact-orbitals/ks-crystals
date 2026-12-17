import ThermalCrystals.InteriorDensityClosure
import ThermalCrystals.InteriorPhysicalBootstrap
import ThermalCrystals.QuotientGridComponents

/-! Global consequences of local bounds on the true gauged quotient derivatives. -/
open MeasureTheory Filter Set Metric Topology TopologicalSpace Complex
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient QuotientThermal QuotientRegularity GridMinimizer

/-- A local a.e. bound on every physical ball of one radius descends to the
normalized cell. The Bloch phase has modulus one. -/
theorem cell_gradient_bound_of_physical_balls (L : Lattice) (κ : Fin 3 → ℝ)
    (D : Lp ℂ 2 μcell) {r A : ℝ} (hr : 0 < r)
    (h : ∀ c : Phys, ∀ᵐ x ∂volume.restrict (ball c r),
      ‖gaugePhase (L.momentum κ 0) x * L.lift (D : Cell → ℂ) x‖ ≤ A) :
    ∀ᵐ z ∂μcell, ‖D z‖ ≤ A := by
  have H : ∀ᵐ x ∂volume, ‖L.lift (D : Cell → ℂ) x‖ ≤ A := by
    have hall n := (ae_restrict_iff' measurableSet_ball).mp (h (denseSeq Phys n))
    filter_upwards [ae_all_iff.mpr hall] with x hx
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq Phys) x r hr
    simpa only [norm_mul,norm_gaugePhase,one_mul] using hx n (by simpa [mem_ball, dist_comm] using hn)
  apply (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos L))).mp
  rw [← map_lift_window L 0]
  apply (ae_map_iff (measurable_liftId L).aemeasurable
    (measurableSet_le (Lp.stronglyMeasurable D).measurable.norm measurable_const)).mpr
  exact ae_restrict_of_ae H

/-- Quotient and derivative bounds on any representative give the corresponding
bound on the physical L⁶ gradient of the very same grid orbital. -/
theorem orbital_gradient_six_of_quotient {L : Lattice} {β μ U d M W P : ℝ} {G : ℕ}
    {v ρ g : Cell → ℝ} (R : GridFDRep L β μ v ρ G) (hG : 0 < G)
    (hM : ∀ᵐ x ∂μcell, ρ x ≤ M) (hd : 0 < d) (hU : 0 ≤ U) (hP : 0 ≤ P) (hW : 0 ≤ W)
    (hbox : ∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U) (hg : MemH1 (fun x => (g x : ℂ)))
    (j : Fin 3 → Fin G) (n : ℕ) (a : Fin 3) {χ : Cell → ℂ}
    (hr : χ =ᵐ[μcell] gridQuotient R g j n) (hχ : MemH1 χ)
    (hb : ∀ᵐ x ∂μcell, ‖χ x‖ ≤ P) (hdχ : ∀ᵐ x ∂μcell, ‖covGrad L (gridPoint G j) hχ a x‖ ≤ P)
    (h6 : MemLp (covGrad L 0 hg a : Cell → ℂ) 6 μcell)
    (h6b : eLpNorm (covGrad L 0 hg a : Cell → ℂ) 6 μcell ≤ ENNReal.ofReal W) :
    MemLp (orbitalGrad R j n a : Cell → ℂ) 6 μcell ∧
      lpNorm (orbitalGrad R j n a : Cell → ℂ) 6 μcell ≤ P*(U+W) := by
  let κ := gridPoint G j
  let E := R.E κ
  have hf := hbox.mono fun _ hx => hx.1
  let hraw := memH1_div_of_floor (E.eigen n).1.1 (grid_orbital_memLp_top R hG hM j n) hg hd hf
  have he : covGrad L κ hraw a = covGrad L κ hχ a := by
    apply covGrad_eq_of_coeff
    intro t
    rw [coeff_covGrad,coeff_congr_ae hr]; rfl
  have hp := covGrad_div_of_floor L κ (E.eigen n).1.1 (grid_orbital_memLp_top R hG hM j n) hg hd hf a
  have hprod : ∀ᵐ x ∂μcell, orbitalGrad R j n a x =
      (g x : ℂ)*covGrad L κ hχ a x + χ x*covGrad L 0 hg a x := by
    filter_upwards [hp,hf,hr] with x hx hfloor hrep
    have hn := ofReal_ne_zero.mpr (hd.trans_le hfloor).ne'
    change covGrad L κ hraw a x = _ at hx
    rw [← he,hx,hrep,gridQuotient]
    change covGrad L κ (E.eigen n).1.1 a x = _
    field_simp [hn]; ring
  let V := fun x => U + ‖covGrad L 0 hg a x‖
  have hV : MemLp V 6 μcell := (memLp_const U).add h6.norm
  have hmaj : ∀ᵐ x ∂μcell, ‖orbitalGrad R j n a x‖ ≤ (P • V) x := by
    filter_upwards [hprod,hbox,hb,hdχ] with x hx hbx hb' hd'
    rw [hx]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd.le.trans hbx.1)]
    change _ ≤ P*(U+‖covGrad L 0 hg a x‖)
    have hl := mul_le_mul hbx.2 hd' (norm_nonneg _) hU
    have hr' := mul_le_mul_of_nonneg_right hb' (norm_nonneg (covGrad L 0 hg a x))
    linarith
  have hmeas := (Lp.memLp (orbitalGrad R j n a)).aestronglyMeasurable
  have hbnd := eLpNorm_mono_ae_real (p := 6) hmeas hmaj
  refine ⟨(hV.const_smul P).mono' hmeas hmaj,?_⟩
  apply (ENNReal.toReal_mono (hV.const_smul P).ne hbnd).trans
  change lpNorm (P • V) 6 μcell ≤ _
  rw [lpNorm_const_smul]
  change ‖P‖ * _ ≤ _
  rw [Real.norm_of_nonneg hP]
  apply mul_le_mul_of_nonneg_left _ hP
  apply (lpNorm_add_le (memLp_const U) (by norm_num : 1 ≤ (6:ℝ≥0∞))).trans
  have hconst : lpNorm (fun _ : Cell => U) 6 μcell = U := by
    rw [←toReal_eLpNorm,eLpNorm_const (c := U) (p := 6) (μ := μcell) (by norm_num) (IsProbabilityMeasure.ne_zero μcell)]
    simp [Real.eNorm_eq_ofReal hU,hU]
  rw [hconst]
  apply add_le_add_right
  simpa only [lpNorm,eLpNorm_norm _ h6.aestronglyMeasurable,ENNReal.toReal_ofReal hW] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h6b

/-- Ballwise polynomial control of the actual gauged derivative. -/
def PhysicalGradientControl (L : Lattice) (κ : Fin 3 → ℝ) {χ : Cell → ℂ} (hχ : MemH1 χ)
    (gap A : ℝ) (k : ℕ) : Prop :=
  ∀ i c, ∀ᵐ x ∂volume.restrict (ball c (energyRadius L gap)),
    ‖gaugePhase (L.momentum κ 0) x * L.lift (covGrad L κ hχ i : Cell → ℂ) x‖ ≤ A*(1+|gap|)^k

/-- Uniform bound on the same potential's cubic residual from the bounded
physical derivatives of its own quotient representatives. All constants
precede the mesh, its eigenbasis, and the choice of representatives. -/
theorem uniform_residual_of_quotient_gradients (L : Lattice) {β b Q A m M K d U : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hm : 0 < m)
    (hM : 0 < M) (hd : 0 < d) (hU : 0 < U) (k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {v ρ lap g : Cell → ℝ} {G : ℕ}
      (R : GridFDRep L β 0 v ρ G) (_hg : MemH1 (fun x => (g x : ℂ))) {e : ℝ},
      0 < G → Integrable v μcell → IsLaplacian L ρ lap →
      (∀ᵐ x ∂μcell, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap 2 μcell ≤ ENNReal.ofReal K →
      (∀ᵐ x ∂μcell, d ≤ g x ∧ g x ≤ U) → |e| ≤ b →
      (∀ j n, -b ≤ energy R j n) → (∀ j, Summable fun n => fd β 0 (energy R j n)^(3/4:ℝ)) →
      occupationPower R (3/4) ≤ Q →
      ∀ χ : (Fin 3 → Fin G) → ℕ → Cell → ℂ, (∀ j n, χ j n =ᵐ[μcell] gridQuotient R g j n) →
      ∀ hχ : ∀ j n, MemH1 (χ j n),
      (∀ j n, ∀ᵐ x ∂μcell, ‖χ j n x‖ ≤ A*(1+|energy R j n-e|)^k) →
      (∀ j n, PhysicalGradientControl L (gridPoint G j) (hχ j n) (energy R j n-e) A k) →
      MemLp (fun x => v x-lap x/(4*ρ x)) 3 μcell ∧
        eLpNorm (fun x => v x-lap x/(4*ρ x)) 3 μcell ≤ C := by
  obtain ⟨W,hW,hground⟩ := uniform_ground_gradient_of_orbital_derivatives L (A := A) (M := M) (K := K)
    hβ (by norm_num : (3/4:ℝ)<1) hb hQ hm hd hU k
  let D := A*(U+W)*(1+b)^k
  obtain ⟨C,hC,H⟩ := potential_residual_L3_of_polynomial_gradients L (N := Q) hβ
    (by norm_num : (3/4:ℝ)<1) hb hm hM (sq_nonneg D) (k*2)
  refine ⟨C,hC,?_⟩
  intro v ρ lap g G R hg e hG hv hlap hρ hK hbox he hfloor hsum hocc χ hrep hχ hsup hlocal
  let P j n := A*(1+|energy R j n-e|)^k
  have hD j n i : ∀ᵐ x ∂μcell, ‖covGrad L (gridPoint G j) (hχ j n) i x‖ ≤ P j n :=
    cell_gradient_bound_of_physical_balls L _ _ (energyRadius_bounds L _).1 (hlocal j n i)
  have hgr := hground R hg hlap hρ hK hbox he hfloor hsum hocc χ hrep hχ hsup hD
  have hD6 a j n := orbital_gradient_six_of_quotient R hG (hρ.mono fun _ h => h.2) hd hU.le
    (show 0 ≤ P j n by dsimp [P]; positivity) hW hbox hg j n a (hrep j n) (hχ j n) (hsup j n)
    (hD j n a) (hgr a).1 (hgr a).2
  apply H R hG (hρ.mono fun _ h => h.1) (hρ.mono fun _ h => h.2) hv hlap hfloor hsum hocc
    (fun a j n => (hD6 a j n).1)
  intro a j n
  let t := energy R j n
  have hshift : 1+|t-e| ≤ (1+b)*(1+|t|) := by
    nlinarith only [abs_sub t e,he,mul_nonneg hb (abs_nonneg t)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|t-e|) hshift k
  have hx : P j n*(U+W) ≤ D*(1+|t|)^k := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA) (add_nonneg hU.le hW)
    dsimp [P,D,t] at *; rw [mul_pow] at hh; linarith only [hh]
  simpa only [mul_pow,pow_mul] using pow_le_pow_left₀ lpNorm_nonneg ((hD6 a j n).2.trans hx) 2

end ThermalCrystals.Interior
