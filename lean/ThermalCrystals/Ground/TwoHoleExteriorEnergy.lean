import ThermalCrystals.Ground.TwoHoleTrialEnergy

/-! # Variational lower bound on the physical two-hole spectator slices -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
open private sectorKinENN_ne_top from ThermalCrystals.Ground.SpectatorFormDensity
open private exterior_shift from ThermalCrystals.Ground.TwoHoleEwaldShift

variable {S : Lattice} {n : ℕ}

private theorem vacant_ae_law {C : Set (Cell × Fin 2)} (u : FermionSpace S n) (vac : VacantSpinHole C u) :
    ∀ᵐ q ∂twoHoleKetLaw S u.val, ∀ i, q i ∉ C := by
  apply (ae_withDensity_iff (((Lp.stronglyMeasurable u.val).measurable.norm.pow_const 2).ennreal_ofReal)).mpr
  filter_upwards [vac] with q hq hpos i hi
  exact hpos (by simp [hq ⟨i,hi⟩])

private theorem torusDist_of_notMem_packet {X : Phys} {r : ℝ} {p : Cell × Fin 2}
    (h : p ∉ twoHolePacketSet S X r) : TorusDistGe S r (p.1 - greenProjection S X) := by
  intro v hv
  apply le_of_not_gt
  intro hsmall
  apply h
  refine ⟨X+v, ?_, ?_⟩
  · simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hsmall.le
  · change greenProjection S (X+v) = p.1
    rw [greenProjection_add, hv]
    abel

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "L" => Λ.supercell l hl
local notation "N" => M.q*l^3

private theorem physical_coulomb_abs_bound :
    ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), ∀ (w : SpaceSpinL2 L N), sectorMemH1 L w →
      (∫ q, |coulomb M l hl E.cell.green q| * ‖w q‖^2 ∂fermionConfigMeasure L N) ≤
        a*(sectorKin L w w).re + b*‖w‖^2 := by
  obtain ⟨a,b,ha,hb,H⟩ := E.cell.coulombFormBound
  refine ⟨a,ha.le,b,hb,?_⟩
  intro w hw
  have h := H w
  have nf := sectorKinENN_ne_top hw
  have nz : ∀ q : SectorConfig N, 0 ≤ |coulomb M l hl E.cell.green q| * ‖w q‖^2 :=
    fun q => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (E.integrable_abs_coulomb_of_memH1 hw) (ae_of_all _ nz)] at h
  have af : ENNReal.ofReal a * TraceForm.sectorKinENN L w < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top nf.lt_top
  have s := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨af, ENNReal.ofReal_lt_top⟩).ne h
  rw [ENNReal.toReal_ofReal (integral_nonneg nz), ENNReal.toReal_add af.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (mul_nonneg hb (sq_nonneg _)),
    ← TraceForm.sectorKin_re_eq L w nf] at s
  exact s

/-- The smeared and regular frozen energies differ by one scalar on the exterior. All
spectator-dependent terms in the difference have the same neutral Ewald mean shift. -/
private theorem exists_exterior_offset {n : ℕ} (hN : N=n+2) (g : GreenLocalRepresentative L E.cell.green)
    {r s : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear r ρ) (hσ : GreenSmear s σ)
    (c R : Cell) (x y : Phys) (Z ζ : ℝ) :
    ∃ J : ℝ, ∀ q : SectorConfig n,
      (∀ i, TorusDistGe L r ((q i).1-(c+greenProjection L x))) →
      (∀ i, TorusDistGe L s ((q i).1-(R+greenProjection L y))) →
      E.twoHoleRegularPotential hN g c R Z ζ x y q =
        twoHoleAveragedCoulomb M l hl hN g ρ σ (c+greenProjection L x) (R+greenProjection L y) q + J := by
  let := M.fintypeSite
  let nuc (f : Phys → ℝ) (X : Cell) := ∑ j : Fin 3 → Fin l, ∑ t : M.Site,
    M.charge t * (smearPotential L E.cell.green f (X-nucleusCell M l hl j t) - g.value (X-nucleusCell M l hl j t))
  let X := c+greenProjection L x
  let Y := R+greenProjection L y
  refine ⟨Z*twoHolePoleCorrection g x + ζ*twoHolePoleCorrection g y - E.groundEnergy -
    ((n:ℝ)*(pointShortMass ρ/(L).vol)-nuc ρ X) - ((n:ℝ)*(pointShortMass σ/(L).vol)-nuc σ Y) -
     (smearPotential L E.cell.green (blobPairProfile ρ σ) (Y-X)-g.value (Y-X)), ?_⟩
  intro q he₁ he₂
  have av {b : ℝ} {f : Phys → ℝ} (h : GreenSmear b f) (W : Cell)
      (clear : ∀ i, TorusDistGe L b ((q i).1-W)) :
      twoHoleSmearTagIncrement M l hl g f W q = (n:ℝ)*(pointShortMass f/(L).vol)-nuc f W := by
    simp only [twoHoleSmearTagIncrement, fun i => exterior_shift l hl E.cell.green_eq g h (clear i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nuc]
  rw [twoHoleRegularPotential, twoHoleAveragedCoulomb, av hρ X he₁, av hσ Y he₂]
  rw [show toCell (toCoord L x) = greenProjection L x from rfl, show toCell (toCoord L y) = greenProjection L y from rfl]
  dsimp only [X,Y]
  ring

/-- Slice lower bound for the true regular form on the common exterior; the fixed cost is
the sum of the kinetic costs of the two normalized packets. The nuclear charges at the
two centres, including zero at an interstitial centre, come from the actual motif. -/
theorem twoHole_regular_slice_estimates {n : ℕ} (hN : N=n+2) (g : GreenLocalRepresentative L E.cell.green)
    {c R x y : Phys} {a₁ a₂ r s δ C : ℝ} {v : ColumnSpace' L n}
    (hv : TwoHoleFormDomain (greenProjection L c) (greenProjection L R) (δ/(l:ℝ)) v)
    (hx : ‖x‖ ≤ a₁) (hy : ‖y‖ ≤ a₂)
    (h₁ : ‖toCoordCLM Λ‖*(a₁+r) < 2*δ) (h₂ : ‖toCoordCLM Λ‖*(a₂+s) < 2*δ)
    (hsep : 4*(δ/(l:ℝ)) ≤ dist (greenProjection L c) (greenProjection L R))
    {spin₁ spin₂ : Fin 2} (f : TwoHoleTrialOrbital L (c+x) r spin₁ C) (t : TwoHoleTrialOrbital L (R+y) s spin₂ C)
    (hr : r < greenInjectivityRadius L) (hs : s < greenInjectivityRadius L)
    (hxc : x ∈ ball 0 (greenInjectivityRadius L)) (hyR : y ∈ ball 0 (greenInjectivityRadius L))
    (hn₁ : ∀ j a, nucleusCell M l hl j a ≠ greenProjection L c →
      TorusDistGe L r (greenProjection L (c+x)-nucleusCell M l hl j a))
    (hn₂ : ∀ j a, nucleusCell M l hl j a ≠ greenProjection L R →
      TorusDistGe L s (greenProjection L (R+y)-nucleusCell M l hl j a))
    (hp : TorusDistGe L (r+s) (greenProjection L (R+y)-greenProjection L (c+x))) :
    ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), ∀ (k : ℕ) (α β : Fin 2),
    let u := twoHoleSlice v k α β
    let P := E.twoHoleRegularPotential hN g (greenProjection L c) (greenProjection L R)
      (twoHoleSiteCharge M l hl (greenProjection L c)) (twoHoleSiteCharge M l hl (greenProjection L R)) x y
    Integrable (fun q => P q * ‖u q‖^2) (fermionConfigMeasure L n) ∧
      (∫ q, |P q| * ‖u q‖^2 ∂fermionConfigMeasure L n) ≤ a*(sectorKin L u u).re + b*‖u‖^2 ∧
       -(C/r^2+C/s^2)*‖u‖^2 ≤ (sectorKin L u u).re + ∫ q, P q * ‖u q‖^2 ∂fermionConfigMeasure L n := by
  let X := greenProjection L c
  let Y := greenProjection L R
  let P := E.twoHoleRegularPotential hN g X Y (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y) x y
  let A := twoHoleAveragedCoulomb M l hl hN g f.ρ t.ρ (greenProjection L (c+x)) (greenProjection L (R+y))
  obtain ⟨J,hJ⟩ := E.exists_exterior_offset hN g f.radial.1 t.radial.1 X Y x y
    (twoHoleSiteCharge M l hl X) (twoHoleSiteCharge M l hl Y)
  obtain ⟨a,ha,b,hb,absBound⟩ := E.physical_coulomb_abs_bound
  let d := a*(C/r^2+C/s^2) + b + |J|
  refine ⟨a,ha,max 0 d,le_max_left ..,?_⟩
  intro k α β
  let u : FermionSpace L n := ⟨twoHoleSlice v k α β,hv.fermion k α β⟩
  let μ := twoHoleKetLaw L u.val
  have ex : dist (c+x) c ≤ a₁ := by simpa [dist_eq_norm] using hx
  have ey : dist (R+y) R ≤ a₂ := by simpa [dist_eq_norm] using hy
  obtain ⟨vac,vad⟩ := hv.packetVacancies k α β ex ey h₁ h₂
  have ds := disjoint_twoHolePacketSet ex ey h₁ h₂ hsep
  have normid := hv.norm_sq_radialInsertion k α β ex ey h₁ h₂ hsep f t
  obtain ⟨hw,kin⟩ := hv.kinetic_radialInsertion k α β ex ey h₁ h₂ hsep f t
  let w := createMode f.f (createMode t.f u)
  obtain ⟨iA,eqA,absA⟩ := E.twoHoleTrial_coulomb_expectation hN g f.radial t.radial ds u vac vad f.support t.support hw
  have good : ∀ᵐ q ∂μ, (∀ i, TorusDistGe L r ((q i).1-greenProjection L (c+x))) ∧
      ∀ i, TorusDistGe L s ((q i).1-greenProjection L (R+y)) := by
    filter_upwards [vacant_ae_law u vac, vacant_ae_law u vad] with q hq hq'
    exact ⟨fun i => torusDist_of_notMem_packet (hq i), fun i => torusDist_of_notMem_packet (hq' i)⟩
  have hxπ : greenProjection L (c+x) = X+greenProjection L x := greenProjection_add ..
  have hyπ : greenProjection L (R+y) = Y+greenProjection L y := greenProjection_add ..
  have ePJ : (fun q => A q+J) =ᵐ[μ] P := by
    filter_upwards [good] with q hq
    simpa only [A, hxπ, hyπ] using
      (hJ q (hxπ ▸ hq.1) (hyπ ▸ hq.2)).symm
  have iP : Integrable P μ := (iA.add (integrable_const J)).congr ePJ
  have bd : ∀ᵐ q ∂μ, A q ≤ P q+E.groundEnergy := by
    filter_upwards [good] with q hq
    have b := GroundCell.twoHoleAveragedCoulomb_le M l hl E hN g f.radial.1 t.radial.1 hr hs X Y hxc hyR q
      (hxπ ▸ hq.1) (hyπ ▸ hq.2) (hxπ ▸ hn₁) (hyπ ▸ hn₂) (hxπ ▸ hyπ ▸ hp)
    have nonneg : 0 ≤ (2*Real.pi/(3*(L).vol))*((∫ z, f.ρ z*‖z‖^2)+(∫ z, t.ρ z*‖z‖^2)) := by
      have h₁ := integral_nonneg (μ := (volume : Measure Phys)) (fun z => mul_nonneg (f.radial.1.nonneg z) (sq_nonneg ‖z‖))
      have h₂ := integral_nonneg (μ := (volume : Measure Phys)) (fun z => mul_nonneg (t.radial.1.nonneg z) (sq_nonneg ‖z‖))
      positivity [vol_pos L]
    exact (by simpa only [A, hxπ, hyπ] using b.trans (sub_le_self _ nonneg))
  have intbd := integral_mono_ae iA (iP.add (integrable_const E.groundEnergy)) bd
  change (∫ q, A q ∂μ) ≤ ∫ q, P q+E.groundEnergy ∂μ at intbd
  have hm : μ.real univ = ‖u.val‖^2 := twoHoleKetLaw_real_univ u.val
  rw [integral_add iP (integrable_const _), integral_const, hm, smul_eq_mul] at intbd
  have trial := E.variational_lower_form (twoHoleFullKet hN w.val) (twoHoleFullKet_fermion hN w)
    (twoHoleFullKet_memH1 hN hw)
  rw [twoHoleFullKet_norm, twoHoleFullKet_kinetic, eqA] at trial
  change ‖w.val‖^2 = ‖u.val‖^2 at normid
  rw [normid, kin] at trial
  have cost := mul_le_mul_of_nonneg_right (add_le_add f.kinetic t.kinetic) (sq_nonneg ‖u.val‖)
  refine ⟨(integrable_twoHoleKetLaw_iff u.val P).mp iP, ?_, ?_⟩
  · have absP : ∀ᵐ q ∂μ, |P q| ≤ |A q|+|J| := ePJ.mono fun q he => he ▸ abs_add_le _ _
    have iabs : (∫ q, |P q| ∂μ) ≤ ∫ q, |A q|+|J| ∂μ :=
      integral_mono_ae iP.abs (iA.abs.add (integrable_const _)) absP
    change Integrable A μ at iA
    rw [integral_add iA.abs (integrable_const _), integral_const, hm, smul_eq_mul] at iabs
    have hab := absBound (twoHoleFullKet hN w.val) (twoHoleFullKet_memH1 hN hw)
    change (∫ q, |A q| ∂μ) ≤ ∫ q, |coulomb M l hl E.cell.green q| * ‖twoHoleFullKet hN w.val q‖^2
      ∂fermionConfigMeasure L N at absA
    have hq := absA.trans hab
    rw [twoHoleFullKet_norm, twoHoleFullKet_kinetic, normid, kin] at hq
    change (∫ q, |A q| ∂μ) ≤ a*((sectorKin L u.val u.val).re +
      ((inner ℂ f.f (probeKinOp L f.f f.graph)).re+(inner ℂ t.f (probeKinOp L t.f t.graph)).re)*‖u.val‖^2)
      + b*‖u.val‖^2 at hq
    have hc := mul_le_mul_of_nonneg_left cost ha
    have hd := mul_le_mul_of_nonneg_right (le_max_right 0 d) (sq_nonneg ‖u.val‖)
    change (∫ q, |P q| * ‖u.val q‖^2 ∂fermionConfigMeasure L n) ≤
      a * (sectorKin L u.val u.val).re + max 0 d * ‖u.val‖^2
    rw [← integral_twoHoleKetLaw]
    change (∫ q, |P q| ∂μ) ≤ _
    dsimp only [d] at hd
    linarith only [iabs,hq,hc,hd]
  ·
    change -(C/r^2+C/s^2)*‖u.val‖^2 ≤ (sectorKin L u.val u.val).re + ∫ q, P q * ‖u.val q‖^2 ∂fermionConfigMeasure L n
    rw [← integral_twoHoleKetLaw]
    change -(C/r^2+C/s^2)*‖u.val‖^2 ≤ (sectorKin L u.val u.val).re + ∫ q, P q ∂μ
    change E.groundEnergy * ‖u.val‖^2 ≤ (sectorKin L u.val u.val).re +
      ((inner ℂ f.f (probeKinOp L f.f f.graph)).re + (inner ℂ t.f (probeKinOp L t.f t.graph)).re) *
      ‖u.val‖^2 + ∫ q, A q ∂μ at trial
    linarith only [trial, intbd, cost]

end GroundCell
end ThermalCrystals.Ground
