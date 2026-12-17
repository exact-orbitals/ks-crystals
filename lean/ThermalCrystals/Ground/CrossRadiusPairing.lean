import ThermalCrystals.Ground.CrossRadiusOffDiagonal
import ThermalCrystals.Ground.SlotPairingBound

/-!
# Two-ball pairing core

`slotPairing_core` with the tag ball `B_{ρz}` (columns `F(z)`, test `h`) and the receiver ball
`B_{ρx}` (stress `S(x)`, test `φ`) of different radii.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open private slotPairing_norm_integral_le slotPairing_inner_integral_left
  slotPairing_sqrt_mul_sqrt_le from ThermalCrystals.Ground.SlotPairingBound

/-- Two-ball version of `slotPairing_core`. -/
theorem crossRadius_pairing_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρz ρx : ℝ} (F S : Phys → H) (hF : AEStronglyMeasurable F volume)
    (φ h : Phys → ℂ) (hφ : Continuous φ) (hh : Continuous h)
    (hφB : ∀ x ∉ ball (0 : Phys) ρx, φ x = 0) (hhB : ∀ x ∉ ball (0 : Phys) ρz, h x = 0)
    {Cφ Ch : ℝ} (hCφ : ∀ x, ‖φ x‖ ≤ Cφ) (hCh : ∀ x, ‖h x‖ ≤ Ch)
    {Z K Q : ℝ} (hZ : 0 ≤ Z) (hK : 0 ≤ K) (W C : Phys → ℝ) (Wv : Phys → Phys → ℝ)
    (hS : Integrable (fun x => φ x • S x))
    (hn : IntegrableOn (fun x => ‖F x‖ ^ 2) (ball (0 : Phys) ρz))
    (hn2 : IntegrableOn (fun x => ‖F x‖ ^ 2 / ‖x‖ ^ 2) (ball (0 : Phys) ρx))
    (hW : IntegrableOn W (ball (0 : Phys) ρx)) (hW0 : ∀ᵐ x, x ∈ ball (0 : Phys) ρx → 0 ≤ W x)
    (hCz : IntegrableOn C (ball (0 : Phys) ρz)) (hCx : IntegrableOn C (ball (0 : Phys) ρx))
    (hC0 : ∀ x, 0 ≤ C x)
    (hWv : IntegrableOn (fun z => ∫ x in ball (0 : Phys) ρx, Wv z x) (ball (0 : Phys) ρz))
    (hQ : ∫ z in ball (0 : Phys) ρz, ∫ x in ball (0 : Phys) ρx, Wv z x ≤ Q)
    (hgood : ∀ᵐ z, z ∈ ball (0 : Phys) ρz → IntegrableOn (Wv z) (ball (0 : Phys) ρx) ∧
      ∀ᵐ x, x ∈ ball (0 : Phys) ρx → 0 ≤ Wv z x ∧
        ‖⟪F z, S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x⟫_ℂ‖ ≤
          Real.sqrt (Wv z x) * Real.sqrt (W x) + K * Real.sqrt (C z) * Real.sqrt (C x)) :
    ‖⟪∫ x, h x • F x, ∫ x, φ x • S x⟫_ℂ‖ ≤
      Ch * Cφ * ((Q + volume.real (ball (0 : Phys) ρz) * ∫ x in ball (0 : Phys) ρx, W x) / 2 +
        K * ((∫ z in ball (0 : Phys) ρz, Real.sqrt (C z)) *
          ∫ x in ball (0 : Phys) ρx, Real.sqrt (C x))) +
      Ch * Cφ * Z * (Real.sqrt (volume.real (ball (0 : Phys) ρz) *
          ∫ x in ball (0 : Phys) ρz, ‖F x‖ ^ 2) *
        Real.sqrt (volume.real (ball (0 : Phys) ρx) *
          ∫ x in ball (0 : Phys) ρx, ‖F x‖ ^ 2 / ‖x‖ ^ 2)) := by
  set Bz := ball (0 : Phys) ρz with hBz
  set Bx := ball (0 : Phys) ρx with hBx
  set Vz := volume.real Bz with hVz
  set Vx := volume.real Bx with hVx
  have hBzm : MeasurableSet Bz := measurableSet_ball
  have hBxm : MeasurableSet Bx := measurableSet_ball
  have hBzf : volume Bz < ⊤ := measure_ball_lt_top
  have hBxf : volume Bx < ⊤ := measure_ball_lt_top
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  have hCh0 : 0 ≤ Ch := (norm_nonneg _).trans (hCh 0)
  obtain ⟨hsn, hsnle⟩ := slotPairing_integral_sqrt_le hBzm hBzf hn (fun x _ => sq_nonneg _)
  obtain ⟨hsn2, hsn2le⟩ := slotPairing_integral_sqrt_le hBxm hBxf hn2 (fun x _ => by positivity)
  obtain ⟨hsCz, hsCzle⟩ := slotPairing_integral_sqrt_le hBzm hBzf hCz (fun x _ => hC0 x)
  obtain ⟨hsCx, hsCxle⟩ := slotPairing_integral_sqrt_le hBxm hBxf hCx (fun x _ => hC0 x)
  have esn : ∀ x, Real.sqrt (‖F x‖ ^ 2) = ‖F x‖ := fun x => Real.sqrt_sq (norm_nonneg _)
  have esn2 : ∀ x, Real.sqrt (‖F x‖ ^ 2 / ‖x‖ ^ 2) = ‖F x‖ / ‖x‖ := fun x => by
    rw [← div_pow, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  -- the integral of `h F`
  have pA : ∀ x, ‖h x • F x‖ ≤ Bz.indicator (fun x => Ch * Real.sqrt (‖F x‖ ^ 2)) x := by
    intro x
    by_cases hx : x ∈ Bz
    · rw [indicator_of_mem hx, esn, norm_smul]
      exact mul_le_mul_of_nonneg_right (hCh x) (norm_nonneg _)
    · rw [indicator_of_notMem hx, hhB x hx, zero_smul, norm_zero]
  obtain ⟨ihF, hA⟩ := slotPairing_norm_integral_le (f := fun x => h x • F x) hBzm
    (hh.aestronglyMeasurable.smul hF)
    (hsn.const_mul Ch) (ae_of_all _ pA)
  rw [integral_const_mul] at hA
  have hA' : ‖∫ x, h x • F x‖ ≤ Ch * Real.sqrt (Vz * ∫ x in Bz, ‖F x‖ ^ 2) :=
    hA.trans (mul_le_mul_of_nonneg_left hsnle hCh0)
  -- the pole part
  have hPm : AEStronglyMeasurable (fun x => φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x)) volume :=
    hφ.aestronglyMeasurable.smul
      ((Complex.measurable_ofReal.comp
        (measurable_const.div measurable_norm)).aestronglyMeasurable.smul hF)
  have pP : ∀ x, ‖φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x)‖ ≤
      Bx.indicator (fun x => Cφ * Z * Real.sqrt (‖F x‖ ^ 2 / ‖x‖ ^ 2)) x := by
    intro x
    by_cases hx : x ∈ Bx
    · rw [indicator_of_mem hx, esn2, norm_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hZ (norm_nonneg _))]
      calc ‖φ x‖ * (Z / ‖x‖ * ‖F x‖) ≤ Cφ * (Z / ‖x‖ * ‖F x‖) :=
            mul_le_mul_of_nonneg_right (hCφ x) (by positivity)
        _ = Cφ * Z * (‖F x‖ / ‖x‖) := by ring
    · rw [indicator_of_notMem hx, hφB x hx, zero_smul, norm_zero]
  obtain ⟨iP, hP⟩ := slotPairing_norm_integral_le hBxm hPm (hsn2.const_mul (Cφ * Z))
    (ae_of_all _ pP)
  rw [integral_const_mul] at hP
  have hP' : ‖∫ x, φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x)‖ ≤
      Cφ * Z * Real.sqrt (Vx * ∫ x in Bx, ‖F x‖ ^ 2 / ‖x‖ ^ 2) :=
    hP.trans (mul_le_mul_of_nonneg_left hsn2le (by positivity))
  -- the main part
  have iT : Integrable (fun x => φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)) := by
    simp_rw [smul_add]
    exact hS.add iP
  have eV : ∫ x, φ x • S x = (∫ x, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)) -
      ∫ x, φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x) := by
    rw [← integral_sub iT iP]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_add, add_sub_cancel_right]
  set VT := ∫ x, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x) with hVT
  set VP := ∫ x, φ x • (((Z / ‖x‖ : ℝ) : ℂ) • F x) with hVP
  set IsCx := ∫ x in Bx, Real.sqrt (C x) with hIsCx
  set IW := ∫ x in Bx, W x with hIW
  let G : Phys → ℝ := fun z =>
    Cφ * ((∫ x in Bx, Wv z x) / 2 + IW / 2 + K * Real.sqrt (C z) * IsCx)
  have pz : ∀ᵐ z, z ∈ Bz → ‖⟪F z, VT⟫_ℂ‖ ≤ G z := by
    filter_upwards [hgood] with z hz hzB
    obtain ⟨hWvz, hx⟩ := hz hzB
    rw [hVT, ← integral_inner iT (F z)]
    have hg : IntegrableOn (fun x => Cφ * (Wv z x / 2 + W x / 2 +
        K * Real.sqrt (C z) * Real.sqrt (C x))) Bx :=
      (((hWvz.div_const 2).add (hW.div_const 2)).add
        (hsCx.const_mul (K * Real.sqrt (C z)))).const_mul Cφ
    have pt : ∀ᵐ x, ‖⟪F z, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)⟫_ℂ‖ ≤
        Bx.indicator (fun x => Cφ * (Wv z x / 2 + W x / 2 +
          K * Real.sqrt (C z) * Real.sqrt (C x))) x := by
      filter_upwards [hx, hW0] with x hx1 hx2
      by_cases hxB : x ∈ Bx
      · rw [indicator_of_mem hxB, inner_smul_right, norm_mul]
        obtain ⟨h0, h1⟩ := hx1 hxB
        have h2 := slotPairing_sqrt_mul_sqrt_le h0 (hx2 hxB)
        calc ‖φ x‖ * ‖⟪F z, S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x⟫_ℂ‖
            ≤ Cφ * (Real.sqrt (Wv z x) * Real.sqrt (W x) +
                K * Real.sqrt (C z) * Real.sqrt (C x)) :=
              mul_le_mul (hCφ x) h1 (norm_nonneg _) hCφ0
          _ ≤ Cφ * (Wv z x / 2 + W x / 2 + K * Real.sqrt (C z) * Real.sqrt (C x)) := by
              apply mul_le_mul_of_nonneg_left _ hCφ0
              linarith
      · rw [indicator_of_notMem hxB, hφB x hxB, zero_smul, inner_zero_right, norm_zero]
    have hm : AEStronglyMeasurable
        (fun x => ⟪F z, φ x • (S x + ((Z / ‖x‖ : ℝ) : ℂ) • F x)⟫_ℂ) volume :=
      aestronglyMeasurable_const.inner iT.aestronglyMeasurable
    obtain ⟨-, hb⟩ := slotPairing_norm_integral_le hBxm hm hg pt
    refine hb.trans (le_of_eq ?_)
    have i1 : IntegrableOn (fun x => Wv z x / 2) Bx := hWvz.div_const 2
    have i2 : IntegrableOn (fun x => W x / 2) Bx := hW.div_const 2
    have i12 : IntegrableOn (fun x => Wv z x / 2 + W x / 2) Bx := i1.add i2
    have i3 : IntegrableOn (fun x => K * Real.sqrt (C z) * Real.sqrt (C x)) Bx :=
      hsCx.const_mul _
    simp only [G]
    rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2, integral_div, integral_div,
      integral_const_mul]
  have pt2 : ∀ᵐ z, ‖⟪h z • F z, VT⟫_ℂ‖ ≤ Bz.indicator (fun z => Ch * G z) z := by
    filter_upwards [pz] with z hz
    by_cases hzB : z ∈ Bz
    · rw [indicator_of_mem hzB, inner_smul_left, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hCh z) (hz hzB) (norm_nonneg _) hCh0
    · rw [indicator_of_notMem hzB, hhB z hzB, zero_smul, inner_zero_left, norm_zero]
  have j1 : IntegrableOn (fun z => (∫ x in Bx, Wv z x) / 2) Bz := hWv.div_const 2
  have j2 : IntegrableOn (fun _ : Phys => IW / 2) Bz := integrableOn_const hBzf.ne
  have j12 : IntegrableOn (fun z => (∫ x in Bx, Wv z x) / 2 + IW / 2) Bz := j1.add j2
  have j3 : IntegrableOn (fun z => K * Real.sqrt (C z) * IsCx) Bz :=
    (hsCz.const_mul K).mul_const IsCx
  have iG : IntegrableOn G Bz := (j12.add j3).const_mul Cφ
  have hm2 : AEStronglyMeasurable (fun z => ⟪h z • F z, VT⟫_ℂ) volume :=
    ihF.aestronglyMeasurable.inner aestronglyMeasurable_const
  obtain ⟨-, hb2⟩ := slotPairing_norm_integral_le hBzm hm2 (iG.const_mul Ch) pt2
  have eG : ∫ z in Bz, Ch * G z =
      Ch * (Cφ * ((∫ z in Bz, ∫ x in Bx, Wv z x) / 2 + Vz * (IW / 2) +
        K * ((∫ z in Bz, Real.sqrt (C z)) * IsCx))) := by
    simp only [G]
    rw [integral_const_mul, integral_const_mul, integral_add j12 j3, integral_add j1 j2,
      integral_div, setIntegral_const, smul_eq_mul, integral_mul_const, integral_const_mul]
    rw [hVz]; ring
  have hT : ‖⟪∫ x, h x • F x, VT⟫_ℂ‖ ≤
      Ch * Cφ * ((Q + Vz * IW) / 2 +
        K * ((∫ z in Bz, Real.sqrt (C z)) * IsCx)) := by
    rw [slotPairing_inner_integral_left ihF VT]
    refine hb2.trans ?_
    rw [eG, mul_assoc Ch Cφ]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCφ0) hCh0
    linarith [hQ]
  have hV0 : 0 ≤ Vz := measureReal_nonneg
  have hV0x : 0 ≤ Vx := measureReal_nonneg
  calc ‖⟪∫ x, h x • F x, ∫ x, φ x • S x⟫_ℂ‖
      = ‖⟪∫ x, h x • F x, VT⟫_ℂ - ⟪∫ x, h x • F x, VP⟫_ℂ‖ := by rw [eV, inner_sub_right]
    _ ≤ ‖⟪∫ x, h x • F x, VT⟫_ℂ‖ + ‖⟪∫ x, h x • F x, VP⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ Ch * Cφ * ((Q + Vz * IW) / 2 + K * ((∫ z in Bz, Real.sqrt (C z)) * IsCx)) +
        (Ch * Real.sqrt (Vz * ∫ x in Bz, ‖F x‖ ^ 2)) *
          (Cφ * Z * Real.sqrt (Vx * ∫ x in Bx, ‖F x‖ ^ 2 / ‖x‖ ^ 2)) :=
        add_le_add hT ((norm_inner_le_norm _ _).trans
          (mul_le_mul hA' hP' (norm_nonneg _) (by positivity)))
    _ = _ := by ring

end ThermalCrystals.Ground
