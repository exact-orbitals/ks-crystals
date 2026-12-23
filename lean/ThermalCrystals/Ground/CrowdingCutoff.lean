module

public import ThermalCrystals.Ground.CountMomentCriterion
public import ThermalCrystals.Ground.CountLocalization
public import ThermalCrystals.CountAcceptedTrial
public import ThermalCrystals.CountSparseMass
public import ThermalCrystals.CountSelectedKinetic

/-!
# The cutoff for crowded configurations of a ground state

The cutoff `f` keeps most of the configurations in which the ball of radius `r` holds at least `K`
electrons and the larger ball at most `b`. It is very small if the ball of radius `2 r` holds at
most `K / 2` electrons, and it vanishes if an electron is close to the surface of a ball of radius
`t`. The radius `t` is chosen for the given law of the positions such that `f` keeps enough mass
(`exists_crowdingCutoff`). The bound on the counts follows if spreading the electrons of the ball of
radius `t` lowers the energy (`GroundEigenfunctionTrials`). -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Finset
open scoped Classical ENNReal
namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff SmoothMultiplier Crowding

/-- A cutoff for crowded configurations: the radius `t` of the ball whose electrons are spread, the
function `f` with its derivatives, and the bounds on the number of electrons in the ball and on
their distances from its surface where `f` is not zero. -/
structure CrowdingCutoff (S : Lattice) (N : ℕ) (z : Phys) (W r K b : ℝ) where
  hr : 0 < r
  hb : 0 < b
  hW : 1 ≤ W
  ha : 0 < (2*W+2)*r+3*r
  fit : 2*((2*W+2)*r+3*r) < greenInjectivityRadius S
  t : ℝ
  tI : t ∈ Icc ((2*W+2)*r) ((2*W+2)*r+r)
  ht : 2*r < t
  L : Cell → Phys
  mL : Measurable L
  left : ∀ v ∈ closedBall z (2*((2*W+2)*r+3*r)), L (greenProjection S v) = v
  f : Rep N
  J : Derivatives S f
  hf : ∀ x, |f x| ≤ 1
  symm : ∀ x (σ : Equiv.Perm (Fin N)), f (x ∘ σ) = f x
  val : ∀ x, f x = if 2 ≤ electronCount (torusBall S z t) x then
    cutoff K (1/4) b (countProfile_cartesian S z hr) (countProfile_cartesian S z ha)
      (collarProfile_cartesian S z (r/(32*(1+b)*(1+∫ s, collarProfile s))) hr ht) x else 0
  lists : ∀ x, f x ≠ 0 → ∀ {n : ℕ} (e : Fin n ↪ Fin N),
    (∀ i, (x (e i)).1 ∈ torusBall S z t) →
      let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
      (n:ℝ) < 2*b ∧ (n:ℝ) ≤ r/ℓ ∧
        (fun i => x (e i)) ∈ directInsideLists S L z t W r ℓ n

/-- The two bounds on the cutoff in a law `ν`: it keeps three quarters of the crowded
configurations, and its squared gradient is bounded by the mass that it keeps and by the probability
that the larger ball is overfull. -/
def CrowdingCutoff.EnergyBound {S : Lattice} {N : ℕ} {z : Phys} {W r K b : ℝ}
    (G : CrowdingCutoff S N z W r K b) (ν : Measure (SectorConfig N)) (Ak Dk : ℝ) : Prop :=
  let a := (2*W+2)*r+3*r
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  let p := ∫ x, (G.f x)^2 ∂ν
  let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
  let H := {x : SectorConfig N | K ≤ electronCount (torusBall S z r) x ∧
    electronCount (torusBall S z (2*a)) x ≤ b}
  let tail := {x : SectorConfig N | b ≤ electronCount (torusBall S z (2*a)) x}
  (3/4)*ν.real H ≤ p+leak ∧
    (∑ i, ∑ j, ∫ x, (G.J.d i j x)^2 ∂ν) ≤
      4*(((K^(1/4:ℝ))^2*(Dk/r^2)*(2*b)+4*Ak*(Dk/ℓ^2))*(p+leak))+3*(Ak*(Dk/r^2)/b)*ν.real tail

/-- The cutoff is at most the one without the condition that the ball holds two electrons. -/
theorem CrowdingCutoff.sq_le_full {S : Lattice} {N : ℕ} {z : Phys} {W r K b : ℝ}
    (G : CrowdingCutoff S N z W r K b) (x : SectorConfig N) :
    (G.f x)^2 ≤ (cutoff K (1/4) b (countProfile_cartesian S z G.hr) (countProfile_cartesian S z G.ha)
      (collarProfile_cartesian S z (r/(32*(1+b)*(1+∫ s, collarProfile s))) G.hr G.ht) x)^2 := by
  rw [G.val x]
  split_ifs <;> simp [sq_nonneg]

/-- The mass of the cutoff where the ball of radius `2 r` holds at most `K / 2` electrons is at most
`exp (-K^(5/4) / 2)`, for every law. -/
theorem CrowdingCutoff.low_count_mass {S : Lattice} {N : ℕ} {z : Phys} {W r K b : ℝ}
    (G : CrowdingCutoff S N z W r K b) (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν]
    (hK : 4 ≤ K) :
    (∫ x in {x : SectorConfig N | electronCount (torusBall S z (2*r)) x ≤ K/2},
      (G.f x)^2 ∂ν) ≤ Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ)) := by
  let ξ := countProfile_cartesian S z G.ha
  let ρ := collarProfile_cartesian S z (r/(32*(1+b)*(1+∫ s, collarProfile s))) G.hr G.ht
  let g := cutoff (N := N) K (1/4) b (countProfile_cartesian S z G.hr) ξ ρ
  have ir := G.hr
  have wt := G.hW
  have fit := G.fit
  have lower := cutoff_low_count_mass S ν z G.hr (by nlinarith [mul_pos ir (show 0 < W by linarith)])
    K (1/4) b hK ξ ρ
  refine le_trans ?_ lower
  apply integral_mono
  · exact ((G.f.continuous.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)).integrableOn
  · exact ((g.continuous.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)).integrableOn
  · exact G.sq_le_full

/-- For every law there is a cutoff with the two bounds. The constants do not depend on the law, the
lattice or the center. -/
theorem exists_crowdingCutoff :
    ∃ Ak ≥ (0:ℝ), ∃ Dk ≥ (0:ℝ), ∀ (S : Lattice) {N : ℕ}
      (ν : Measure (SectorConfig N)) [IsProbabilityMeasure ν] (z : Phys) {W r K b : ℝ},
      1 ≤ W → 0 < r → 4 ≤ K → 0 < b → 2*((2*W+2)*r+3*r) < greenInjectivityRadius S →
      ∃ G : CrowdingCutoff S N z W r K b, G.EnergyBound ν Ak Dk := by
  obtain ⟨Ak, hAk, Dk, hDk, kin⟩ := selected_cutoff_kinetic
  refine ⟨Ak, hAk, Dk, hDk, ?_⟩
  intro S N ν _ z W r K b hW hr hK hb fit
  let lo := (2*W+2)*r
  let a := lo+3*r
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  have low : 2*r < lo := by dsimp only [lo]; nlinarith [mul_pos hr (show 0 < W by linarith)]
  have ha : 0 < a := by dsimp only [a]; linarith
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨event, t, tI, ht, retained⟩ := radius_retention S ν z hr ha low (le_refl a) fit K (1/4) b hK0 hb
  have room : t+2*r ≤ a := by dsimp only [a]; linarith [tI.2]
  obtain ⟨L, mL, left, geom⟩ := cutoff_inside_lists S z hr ha ht room fit K (1/4) b W hb hW
  have width := collar_width_bounds hr hb
  have lh : 0 < ℓ := width.1
  have lr : ℓ ≤ r := width.2.1
  let ξ := countProfile_cartesian S z ha
  let ρ := collarProfile_cartesian S z ℓ hr ht
  let χ := countProfile_cartesian S z hr
  let g := cutoff (N := N) K (1/4) b χ ξ ρ
  obtain ⟨f,J,val,symm,hf,der,loss⟩ := pair_chamber_cutoff (α := 1/4) (b := b)
    S ν z hr ht lh lr (by linarith : 2*r < greenInjectivityRadius S) hK L
    (fun v hv => left v (closedBall_subset_closedBall (by linarith) hv)) ξ ρ
    (fun x success => (geom x success).1)
  let G : CrowdingCutoff S N z W r K b :=
    { hr, hb, hW, ha, fit, t, tI, ht, L, mL, left, f, J, hf, symm, val
      lists := by
        intro x hit n e inside
        have old : g x ≠ 0 := by
          intro h
          apply hit
          change (cutoff K (1/4) b χ ξ ρ x) = 0 at h
          rw [val x, h, ite_self]
        obtain ⟨h₁, h₂, widths, budget⟩ := (geom x old).2 e inside
        exact ⟨h₁, h₂, fun i => (widths i).1, fun i => (widths i).2, budget⟩ }
  have actual := retained.trans loss
  refine ⟨G, ((mul_le_mul_of_nonneg_left event (by norm_num : (0:ℝ) ≤ 3/4)).trans actual), ?_⟩
  exact kin S ν z hr ha ht lh lr (by linarith) (by linarith) fit K (1/4) b _ hK0 hb actual J der

/-- The orbitals for the electrons that are spread, with the radius `t` of the cutoff. -/
theorem crowdingCutoff_chartTrials (Λ : Lattice) :
    ∃ C ≥ (0:ℝ), ∀ {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
      {z : Phys} {W r K b : ℝ} (G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K b),
      CountChartTrials Γ.cell G.L z G.t W r (r/(32*(1+b)*(1+∫ s, collarProfile s))) C := by
  obtain ⟨C, hC, prepare⟩ := gibbs_integrated_window_comparison Λ
  refine ⟨C, hC, ?_⟩
  intro M l hl Γ z W r K b G
  let S := Λ.supercell l hl
  let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
  have lh : 0 < ℓ := (collar_width_bounds G.hr G.hb).1
  have rt := G.hr
  have rt' := G.ht
  have fit := G.fit
  have inI := G.tI
  have smallT : G.t < greenInjectivityRadius S := by change G.t < greenInjectivityRadius (Λ.supercell l hl); linarith [inI.2]
  intro n m e u hu cap ub E y aᵢ
  have mO := (windowCutoff_lift S z (by linarith : 0 ≤ G.t) smallT).1
  have mE := measurableSet_directInsideLists S G.L G.mL z G.t W r ℓ (n+2)
  have my i : Measurable (fun b : E => y b i) := by
    have obs : Measurable (fun b : SectorConfig (n+2) => (b i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    exact (G.mL.comp obs).comp measurable_subtype_coe
  have ma i : Measurable (fun b : E => aᵢ b i) :=
    (continuous_clippedRadius z G.t W r).measurable.comp (my i)
  have pos (b : E) i : 0 < aᵢ b i := (half_pos lh).trans_le (b.property.2.1 i)
  have small (b : E) i : aᵢ b i ≤ greenInjectivityRadius S := by
    have bound : aᵢ b i ≤ (G.t-‖y b i-z‖)/2 := min_le_left _ _
    linarith [pos b i,norm_nonneg (y b i-z)]
  have support (b : E) i : tsupport (bumpRoot u (aᵢ b i) (y b i)) ⊆ closedBall z G.t :=
    (clippedRoot_support hu (pos b i)).trans (closedBall_subset_closedBall (sub_le_self _ (pos b i).le))
  exact prepare Γ.cell Γ.cell.green_eq e (closedBall z G.t) mO E mE hu ub aᵢ y ma my
    pos small support

/-- The cut off eigenfunctions are in `H²`. -/
theorem CrowdingCutoff.truncatedEigenfunction_domain {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) {z : Phys} {W r K b : ℝ}
    (G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K b) (n : ℕ) :
    sectorMemH2 (Λ.supercell l hl) (mult (Λ.supercell l hl) G.f (Γ.cell.ψ n)) :=
  (graph_mult _ G.J _ (Γ.cell.graph n)).choose

/-- Spreading the electrons lowers the energy of every eigenfunction in the mixture: by `c₂ K² / r`,
up to the kinetic energy and the self-energy of the clouds and up to the mass where the ball of
radius `2 r` holds few electrons. -/
def GroundEigenfunctionTrials {Λ : Lattice} (M : NeutralMotif Λ) (W c₂ : ℝ) : Prop :=
  ∀ A > (0:ℝ), ∃ C₁ ≥ (0:ℝ), ∀ r > (0:ℝ), ∃ C₂ ≥ (0:ℝ), ∃ L₀ : ℕ,
    ∀ {l : ℕ} {hl : 1 ≤ l}, L₀ ≤ l → ∀ (Γ : GroundCell M l hl) (z : Phys) (K : ℝ),
      4 ≤ K → ∀ G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K (A*K),
      ∀ n, Γ.weight n ≠ 0 →
        Γ.CountGainInequality G.f n
          ((c₂*K^2/r - (C₁*K^2/r^2 + C₂*K^(3/2:ℝ))) *
            ‖mult (Λ.supercell l hl) G.f (Γ.cell.ψ n)‖^2 -
            (c₂*K^2/r)*Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ)))

/-- If spreading the electrons lowers the energy of every eigenfunction, then the localization
inequality bounds the mass of the cutoff in the ground state. -/
theorem groundCutoffInequalities_of_eigenfunctionTrials {Λ : Lattice} {M : NeutralMotif Λ} {W c₂ : ℝ}
    (hW : 1 ≤ W) (trials : GroundEigenfunctionTrials M W c₂) :
    ∃ Ak ≥ (0:ℝ), ∃ Dk ≥ (0:ℝ), GroundCutoffInequalities M W c₂ Ak Dk := by
  obtain ⟨Ak, hAk, Dk, hDk, chooseGate⟩ := exists_crowdingCutoff
  refine ⟨Ak, hAk, Dk, hDk, ?_⟩
  intro A hA
  obtain ⟨C₁, hC₁, trA⟩ := trials A hA
  refine ⟨C₁, hC₁, ?_⟩
  intro r hr
  obtain ⟨C₂, hC₂, L₀, trR⟩ := trA r hr
  refine ⟨C₂, hC₂, L₀, ?_⟩
  intro l hl big Γ z K hK fit
  obtain ⟨G, retained, kinetic⟩ := chooseGate (Λ.supercell l hl) Γ.configurationLaw z (b := A*K) hW hr hK (by positivity) fit
  refine ⟨G.f, G.J, retained, kinetic, ?_⟩
  let p := ∫ x, (G.f x)^2 ∂Γ.configurationLaw
  let loss := C₁*K^2/r^2 + C₂*K^(3/2:ℝ)
  let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
  let kin := ∑ i, ∑ j, ∫ x, (G.J.d i j x)^2 ∂Γ.configurationLaw
  have tr := Γ.count_gain_sum G.f G.J G.hf (c₂*K^2/r-loss)
    ((c₂*K^2/r)*leak) (trR big Γ z K hK G)
  change (c₂*K^2/r-loss)*p - c₂*K^2/r*leak ≤ 1/2*kin at tr
  change c₂*K^2*(p-leak)/r - p*loss ≤ 0*Real.negMulLog p + kin/2
  calc _ = (c₂*K^2/r-loss)*p - c₂*K^2/r*leak := by ring
       _ ≤ 1/2*kin := tr
       _ = _ := by ring

/-- If spreading the electrons lowers the energy of every eigenfunction, then the counts have a
uniform exponential moment. -/
theorem groundCountExpMoment_of_eigenfunctionTrials {Λ : Lattice} {M : NeutralMotif Λ} {W c₂ : ℝ}
    (hW : 1 ≤ W) (hc₂ : 0 < c₂) (trials : GroundEigenfunctionTrials M W c₂) :
    CountExpMoment (groundStates M) := by
  obtain ⟨_, hAk, _, hDk, tr⟩ := groundCutoffInequalities_of_eigenfunctionTrials hW trials
  exact groundCountExpMoment_of_restricted (by linarith) hc₂ hAk hDk tr

end ThermalCrystals.Ground
