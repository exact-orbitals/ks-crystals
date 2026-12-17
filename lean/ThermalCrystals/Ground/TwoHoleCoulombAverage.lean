import ThermalCrystals.Ground.TwoHoleOrbitalAverage
import ThermalCrystals.Ground.TwoHoleEwaldShift

/-! # Evaluation of the full frozen Coulomb energy on two independent radial orbitals -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator

variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
local notation "S" => Λ.supercell l hl

private theorem orbital_mass {X : Cell} {r : ℝ} {ρ : Phys → ℝ} {f : OneMode S}
    (hf : IsRadialPacket S X r ρ f) : IsProbabilityMeasure (twoHoleOrbitalLaw S f) := by
  constructor
  rw [twoHoleOrbitalLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
      (ae_of_all _ fun _ => sq_nonneg _), hf.norm_sq_eq_one, ENNReal.ofReal_one]

private theorem mean_single {n : ℕ} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (hG : IsPeriodicGreen S G) {X : Cell} {r : ℝ} {ρ : Phys → ℝ} {f : OneMode S}
    (hf : IsRadialPacket S X r ρ f) (q : Fin n → Cell × Fin 2) :
    Integrable (fun p : Cell × Fin 2 => twoHoleTaggedPotential M l hl g.value q p.1) (twoHoleOrbitalLaw S f) ∧
    (∫ p : Cell × Fin 2, twoHoleTaggedPotential M l hl g.value q p.1 ∂twoHoleOrbitalLaw S f) =
      twoHoleTaggedPotential M l hl g.value q X + twoHoleSmearTagIncrement M l hl g ρ X q := by
  let := M.fintypeSite
  let μ := twoHoleOrbitalLaw S f
  have ig := hG.1.congr g.ae_eq.symm
  let e (i : Fin n) (p : Cell × Fin 2) := g.value ((q i).1 - p.1)
  let nu (j : Fin 3 → Fin l) (a : M.Site) (p : Cell × Fin 2) :=
    M.charge a * g.value (p.1-nucleusCell M l hl j a)
  have ie (i : Fin n) : Integrable (e i) μ :=
    (integrable_twoHoleOrbitalLaw_iff f _).mpr (hf.integrable_electronic_slice ig _)
  have iG (w : Cell) : Integrable (fun p : Cell × Fin 2 => g.value (p.1-w)) μ :=
    (integrable_twoHoleOrbitalLaw_iff f _).mpr (hf.integrable_nuclear_slice ig _)
  have inu (j : Fin 3 → Fin l) (a : M.Site) : Integrable (nu j a) μ := (iG _).const_mul _
  have Ie (i : Fin n) : (∫ p, e i p ∂μ) = smearPotential S G ρ ((q i).1-X) := by
    rw [integral_twoHoleOrbitalLaw, show (∫ p, e i p * ‖f p‖^2 ∂spaceSpinMeasure S) = _
      from hf.integral_electronic ig _, smearPotential_congr_ae S g.ae_eq]
  have In (j : Fin 3 → Fin l) (a : M.Site) : (∫ p, nu j a p ∂μ) =
      M.charge a * smearPotential S G ρ (X-nucleusCell M l hl j a) := by
    unfold nu
    rw [integral_const_mul, integral_twoHoleOrbitalLaw, hf.integral_nuclear ig _, smearPotential_congr_ae S g.ae_eq]
  have ieSum := integrable_finsetSum Finset.univ (fun i _ => ie i)
  have inSum := integrable_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum Finset.univ (fun a _ => inu j a))
  refine ⟨ieSum.sub inSum, ?_⟩
  change (∫ p, (∑ i, e i p) - ∑ j, ∑ a, nu j a p ∂μ) = _
  rw [integral_sub ieSum inSum, integral_finsetSum _ (fun i _ => ie i),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun a _ => inu j a))]
  simp only [integral_finsetSum _ (fun a _ => inu _ a), Ie, In, twoHoleTaggedPotential,
    twoHoleSmearTagIncrement, mul_sub, Finset.sum_sub_distrib]
  ring

open private labelledEnergy twoTagJoin_labelledEnergy from ThermalCrystals.Ground.TwoHoleFrozenCoulomb

private theorem frozen_decompose {n : ℕ} (hN : M.q*l^3=n+2) (G : Cell → ℝ) (X Y : Cell)
    (q : Fin n → Cell × Fin 2) (x y : Cell) :
    let W := twoHoleTaggedPotential M l hl G q
    twoHoleFrozenCoulomb M l hl hN G x y q =
      (twoHoleFrozenCoulomb M l hl hN G X Y q - G (Y-X) - W X - W Y) +
        G (y-x) + W x + W y := by
  let := M.fintypeSite
  let W (z : Cell) := ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (z - nucleusCell M l hl j a)
  change labelledEnergy G W (twoTagJoin hN (((x,0),(y,0)),q)) =
    (labelledEnergy G W (twoTagJoin hN (((X,0),(Y,0)),q)) - _ - _ - _) + _ + _ + _
  rw [twoTagJoin_labelledEnergy, twoTagJoin_labelledEnergy]
  dsimp only [twoHoleTaggedPotential, W]
  ring

/-- At every spectator configuration, integrating out the two actual spinful packets gives the
physical two-smear Coulomb energy. Each integral is absolutely convergent, including when
a spectator lies at an arbitrary distinguished point of the chosen Green representative. -/
theorem twoHoleFrozenCoulomb_orbital_average {n : ℕ} (hN : M.q*l^3=n+2)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (g : GreenLocalRepresentative S G)
    {X Y : Cell} {r s : ℝ} {ρ σ : Phys → ℝ} {f k : OneMode S}
    (hf : IsRadialPacket S X r ρ f) (hk : IsRadialPacket S Y s σ k)
    (q : Fin n → Cell × Fin 2) :
    let μ := (twoHoleOrbitalLaw S f).prod (twoHoleOrbitalLaw S k)
    Integrable (fun p : (Cell × Fin 2) × (Cell × Fin 2) =>
      twoHoleFrozenCoulomb M l hl hN g.value p.1.1 p.2.1 q) μ ∧
    (∫ p : (Cell × Fin 2) × (Cell × Fin 2),
      twoHoleFrozenCoulomb M l hl hN g.value p.1.1 p.2.1 q ∂μ) =
        twoHoleAveragedCoulomb M l hl hN g ρ σ X Y q := by
  let mf := twoHoleOrbitalLaw S f
  let mk := twoHoleOrbitalLaw S k
  let : IsProbabilityMeasure mf := orbital_mass l hl hf
  let : IsProbabilityMeasure mk := orbital_mass l hl hk
  let W := twoHoleTaggedPotential M l hl g.value q
  let T := twoHoleFrozenCoulomb M l hl hN g.value X Y q - g.value (Y-X) - W X - W Y
  have Gm := measurable_of_continuousOn_compl_singleton 0 g.continuous
  obtain ⟨iP, eqP⟩ := hf.integral_orbitalPair hk Gm (hG.1.congr g.ae_eq.symm)
  obtain ⟨iX, eqX⟩ := mean_single M l hl g hG hf q
  obtain ⟨iY, eqY⟩ := mean_single M l hl g hG hk q
  have hold : (fun p : (Cell × Fin 2) × (Cell × Fin 2) =>
      twoHoleFrozenCoulomb M l hl hN g.value p.1.1 p.2.1 q) =
      (fun p => ((T+g.value (p.2.1-p.1.1))+W p.1.1)+W p.2.1) :=
    funext fun p => frozen_decompose M l hl hN g.value X Y q _ _
  change Integrable _ (mf.prod mk) ∧ (∫ p, _ ∂mf.prod mk) = _
  rw [hold]
  have cT : Integrable (fun _ : (Cell × Fin 2) × (Cell × Fin 2) => T) (mf.prod mk) := integrable_const _
  have H : Integrable (fun p : (Cell × Fin 2) × (Cell × Fin 2) => T+g.value (p.2.1-p.1.1))
      (mf.prod mk) := cT.add iP
  have I : Integrable (fun p : (Cell × Fin 2) × (Cell × Fin 2) => T+g.value (p.2.1-p.1.1)+W p.1.1)
      (mf.prod mk) := H.add (iX.comp_fst mk)
  change Integrable (fun p : Cell × Fin 2 => W p.1) mf at iX
  change Integrable (fun p : Cell × Fin 2 => W p.1) mk at iY
  change (∫ p : Cell × Fin 2, W p.1 ∂mf) = _ at eqX
  change (∫ p : Cell × Fin 2, W p.1 ∂mk) = _ at eqY
  change (∫ p : (Cell × Fin 2) × (Cell × Fin 2), g.value (p.2.1-p.1.1) ∂mf.prod mk) = _ at eqP
  refine ⟨I.add (iY.comp_snd mf), ?_⟩
  rw [integral_add I (iY.comp_snd mf), integral_add H (iX.comp_fst mk),
    integral_add cT iP, integral_const, integral_fun_fst (fun p : Cell × Fin 2 => W p.1),
    integral_fun_snd (fun p : Cell × Fin 2 => W p.1), eqP, eqX, eqY,
    smearPotential_congr_ae S g.ae_eq]
  simp only [probReal_univ, one_smul, T, W, twoHoleAveragedCoulomb]
  ring

end ThermalCrystals.Ground
